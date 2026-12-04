/*!
 * \file test-portfolio-solver.cpp
 * \brief Tests portfolio solving over the available solvers
 * \author Amalee Wilson
 * \author Áron Ricardo Perez-Lopez
 * \date 2021
 * \copyright See the LICENSE file in the top-level source directory.
 */
#include <gtest/gtest.h>

#include <cstddef>
#include <memory>
#include <string>
#include <unordered_set>
#include <vector>

#include "available_solvers.h"
#include "smt-switch/exceptions.h"
#include "smt-switch/ops.h"
#include "smt-switch/portfolio_solver.h"
#include "smt-switch/result.h"
#include "smt-switch/smt_defs.h"
#include "smt-switch/solver.h"
#include "smt-switch/solver_enums.h"
#include "smt-switch/sort.h"

namespace smt::tests {

namespace {

/** The available backends that have the attributes and can take part in a
 *  portfolio. The generic solver cannot: a portfolio hands each member its
 *  term through a TermTranslator, which refuses the generic solver.
 */
std::vector<solvers::Kind> backends_with(
    const std::unordered_set<SolverAttribute> & attributes)
{
  std::vector<solvers::Kind> backends;
  for (solvers::Kind kind : filter_solver_kinds_with_generic(attributes))
  {
    if (kind != solvers::GENERIC)
    {
      backends.push_back(kind);
    }
  }
  return backends;
}

/** A fresh solver from each backend that has the attributes */
std::vector<SmtSolver> members_with(
    const std::unordered_set<SolverAttribute> & attributes)
{
  std::vector<SmtSolver> members;
  for (solvers::Kind kind : backends_with(attributes))
  {
    members.push_back(create_solver(SolverConfiguration(kind, false)));
  }
  return members;
}

/** Two fresh solvers from each backend that has the attributes, made once in
 *  order and once in reverse, so that several instances of a backend are
 *  alive at once and are not all made back to back
 */
std::vector<SmtSolver> two_members_each_with(
    const std::unordered_set<SolverAttribute> & attributes)
{
  std::vector<solvers::Kind> backends = backends_with(attributes);
  std::vector<SmtSolver> members;
  for (auto it = backends.begin(); it != backends.end(); ++it)
  {
    members.push_back(create_solver(SolverConfiguration(*it, false)));
  }
  for (auto it = backends.rbegin(); it != backends.rend(); ++it)
  {
    members.push_back(create_solver(SolverConfiguration(*it, false)));
  }
  return members;
}

/** A fresh solver from each backend without the attribute */
std::vector<SmtSolver> members_without(SolverAttribute attribute)
{
  std::vector<SmtSolver> members;
  for (solvers::Kind kind : backends_with({}))
  {
    if (!solver_has_attribute(kind, attribute))
    {
      members.push_back(create_solver(SolverConfiguration(kind, false)));
    }
  }
  return members;
}

/** A solver from the first backend that has the attributes, to make a term
 *  in that no member shares
 */
SmtSolver term_maker(const std::unordered_set<SolverAttribute> & attributes)
{
  return create_solver(
      SolverConfiguration(backends_with(attributes).front(), false));
}

// x > 0 over the integers, which not every backend supports.
Term make_int_term()
{
  SmtSolver s = term_maker({ SolverAttribute::THEORY_INT });
  Sort int_sort = s->make_sort(SortKind::INT);
  Term x = s->make_symbol("x", int_sort);
  return s->make_term(Op::Gt, x, s->make_term(0, int_sort));
}

TEST(PortfolioSolver, TwoPortfoliosFindSat)
{
  if (backends_with({ SolverAttribute::THEORY_BV }).empty())
  {
    GTEST_SKIP() << "no backend with bit-vectors";
  }
  SmtSolver s = term_maker({ SolverAttribute::THEORY_BV });
  s->set_opt("produce-models", "true");
  Sort bvsort = s->make_sort(SortKind::BV, 10);

  std::size_t pg = 50;

  std::vector<Term> nts;
  for (std::size_t i = 0; i < pg; ++i)
  {
    Term x = s->make_symbol("x" + std::to_string(i), bvsort);
    nts.push_back(x);
  }

  Term ten24 = s->make_term(256, bvsort);
  std::vector<Term> neqs;
  for (std::size_t i = 0; i < pg; ++i)
  {
    for (std::size_t j = 0; j < pg; ++j)
    {
      if (i != j)
      {
        Term x = s->make_term(Op::Not, s->make_term(Op::Equal, nts[i], nts[j]));
        neqs.push_back(x);
      }
    }
    Term y = s->make_term(Op::BVSle, nts[i], ten24);
    neqs.push_back(y);
  }

  Term test_term = s->make_term(Op::Equal, neqs[0], neqs[0]);
  for (Term t : neqs)
  {
    test_term = s->make_term(Op::And, t, test_term);
  }

  PortfolioSolver p(two_members_each_with({ SolverAttribute::THEORY_BV }),
                    test_term);
  EXPECT_TRUE(p.portfolio_solve().is_sat());

  PortfolioSolver p2(two_members_each_with({ SolverAttribute::THEORY_BV }),
                     test_term);
  EXPECT_TRUE(p2.portfolio_solve().is_sat());
}

// A term so easy that members can answer while the portfolio is still
// starting the others.
TEST(PortfolioSolver, AnswersATrivialTerm)
{
  if (backends_with({}).empty())
  {
    GTEST_SKIP() << "no backend";
  }
  SmtSolver s = term_maker({});
  Term b = s->make_symbol("b", s->make_sort(SortKind::BOOL));
  PortfolioSolver p(members_with({}), b);
  EXPECT_TRUE(p.portfolio_solve().is_sat());
}

TEST(PortfolioSolver, FailingSolverDropsOut)
{
  std::vector<SmtSolver> members = members_without(SolverAttribute::THEORY_INT);
  std::vector<SmtSolver> answering =
      members_with({ SolverAttribute::THEORY_INT });
  if (members.empty() || answering.empty())
  {
    GTEST_SKIP() << "needs backends both with and without integers";
  }
  members.insert(members.end(), answering.begin(), answering.end());
  PortfolioSolver p(members, make_int_term());
  EXPECT_TRUE(p.portfolio_solve().is_sat());
}

TEST(PortfolioSolver, ThrowsWhenNoSolverAnswers)
{
  std::vector<SmtSolver> members = members_without(SolverAttribute::THEORY_INT);
  if (members.empty() || backends_with({ SolverAttribute::THEORY_INT }).empty())
  {
    GTEST_SKIP() << "needs backends both with and without integers";
  }
  PortfolioSolver p(members, make_int_term());
  EXPECT_THROW(p.portfolio_solve(), SolverException);
}

TEST(PortfolioSolver, CanBeUsedAgain)
{
  if (backends_with({ SolverAttribute::THEORY_INT }).empty())
  {
    GTEST_SKIP() << "no backend with integers";
  }
  PortfolioSolver p(members_with({ SolverAttribute::THEORY_INT }),
                    make_int_term());
  EXPECT_TRUE(p.portfolio_solve().is_sat());
  EXPECT_TRUE(p.portfolio_solve().is_sat());
}

}  // namespace

}  // namespace smt::tests
