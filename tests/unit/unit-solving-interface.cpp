/*!
 * \file unit-solving-interface.cpp
 * \brief Unit tests for solving interface
 * \author Makai Mann
 * \author Áron Ricardo Perez-Lopez
 * \date 2020
 * \copyright See the LICENSE file in the top-level source directory.
 */
#include <gtest/gtest.h>

#include <filesystem>
#include <fstream>
#include <list>
#include <memory>
#include <set>
#include <sstream>
#include <string>
#include <type_traits>
#include <unordered_set>
#include <utility>
#include <vector>

#include "available_solvers.h"
#include "smt-switch/exceptions.h"
#include "smt-switch/ops.h"
#include "smt-switch/printing_solver.h"
#include "smt-switch/result.h"
#include "smt-switch/smt_defs.h"
#include "smt-switch/solver.h"
#include "smt-switch/solver_enums.h"
#include "smt-switch/sort.h"
#include "smt-switch/term.h"

namespace smt::tests {

namespace {

// a container outside the standard library, iterated through its own begin
// and end
struct OwnRange
{
  TermVec terms;

  TermVec::const_iterator begin() const noexcept { return terms.begin(); }
  TermVec::const_iterator end() const noexcept { return terms.end(); }
};

// What s writes to filename for an asserted x = y
std::string dump_equality(SmtSolver s, const std::string & filename)
{
  Sort bvsort = s->make_sort(SortKind::BV, 4);
  s->assert_formula(s->make_term(
      Op::Equal, s->make_symbol("x", bvsort), s->make_symbol("y", bvsort)));
  s->dump_smt2(filename);
  std::ifstream in(filename);
  std::stringstream contents;
  contents << in.rdbuf();
  return contents.str();
}

template <class A, class = void>
struct AcceptsAssumptions : std::false_type
{
};

template <class A>
struct AcceptsAssumptions<
    A,
    std::void_t<decltype(std::declval<AbsSmtSolver &>().check_sat_assuming(
        std::declval<const A &>()))>> : std::true_type
{
};

// a Term iterates over its children, which are not meant as assumptions
static_assert(!AcceptsAssumptions<Term>::value,
              "check_sat_assuming rejects a single Term");
static_assert(AcceptsAssumptions<TermVec>::value
                  && AcceptsAssumptions<std::list<Term>>::value
                  && AcceptsAssumptions<UnorderedTermSet>::value
                  && AcceptsAssumptions<std::set<Term>>::value
                  && AcceptsAssumptions<Term[2]>::value
                  && AcceptsAssumptions<OwnRange>::value,
              "check_sat_assuming accepts ranges of Terms");

GTEST_ALLOW_UNINSTANTIATED_PARAMETERIZED_TEST(UnitSolveTests);
class UnitSolveTests : public testing::Test,
                       public testing::WithParamInterface<SolverConfiguration>
{
 protected:
  void SetUp() override
  {
    s = create_solver(GetParam());
    s->set_opt("incremental", "true");
    s->set_opt("produce-models", "true");
    boolsort = s->make_sort(SortKind::BOOL);
    bvsort = s->make_sort(SortKind::BV, 4);
  }
  SmtSolver s;
  Sort boolsort, bvsort;
};

TEST_P(UnitSolveTests, CheckSatAssuming)
{
  Term b1 = s->make_symbol("b1", boolsort);
  Term b2 = s->make_symbol("b2", boolsort);
  Term x = s->make_symbol("x", bvsort);

  Term nb2 = s->make_term(Op::Not, b2);
  Term xeq0 = s->make_term(Op::Equal, x, s->make_term(0, bvsort));
  Term nxeq0 = s->make_term(Op::Not, xeq0);
  s->assert_formula(s->make_term(Op::Implies, b1, xeq0));
  s->assert_formula(s->make_term(Op::Implies, nb2, nxeq0));

  Result r = s->check_sat_assuming(TermVec{ xeq0, nb2 });
  EXPECT_TRUE(r.is_unsat());

  r = s->check_sat_assuming(TermVec{ b1, nb2 });
  EXPECT_TRUE(r.is_unsat());

  r = s->check_sat_assuming(std::list<Term>{ b1, nb2 });
  EXPECT_TRUE(r.is_unsat());

  r = s->check_sat_assuming(UnorderedTermSet{ b1, nb2 });
  EXPECT_TRUE(r.is_unsat());

  r = s->check_sat_assuming(std::set<Term>{ b1, nb2 });
  EXPECT_TRUE(r.is_unsat());

  Term assumption_array[2] = { b1, nb2 };
  r = s->check_sat_assuming(assumption_array);
  EXPECT_TRUE(r.is_unsat());

  r = s->check_sat_assuming(OwnRange{ { b1, nb2 } });
  EXPECT_TRUE(r.is_unsat());
}

TEST_P(UnitSolveTests, NoAssumptions)
{
  Term b = s->make_symbol("b", boolsort);
  s->assert_formula(b);
  EXPECT_TRUE(s->check_sat_assuming(TermVec{}).is_sat());
  s->assert_formula(s->make_term(Op::Not, b));
  EXPECT_TRUE(s->check_sat_assuming(TermVec{}).is_unsat());
}

TEST_P(UnitSolveTests, PlainUnsatCheckHasNoUnsatAssumptions)
{
  s->set_opt("produce-unsat-assumptions", "true");
  s->assert_formula(s->make_term(false));
  ASSERT_TRUE(s->check_sat().is_unsat());
  UnorderedTermSet core;
  s->get_unsat_assumptions(core);
  EXPECT_TRUE(core.empty());
}

TEST_P(UnitSolveTests, SatisfiableAssumption)
{
  Term b = s->make_symbol("b", boolsort);
  Term x = s->make_symbol("x", bvsort);
  s->assert_formula(s->make_term(
      Op::Implies, b, s->make_term(Op::Equal, x, s->make_term(0, bvsort))));
  // the model follows the assumption
  ASSERT_TRUE(s->check_sat_assuming(TermVec{ b }).is_sat());
  EXPECT_EQ(s->get_value(x)->to_int(), 0);
}

TEST_P(UnitSolveTests, ModelFollowsUnconstrainedAssumptions)
{
  Term b1 = s->make_symbol("b1", boolsort);
  Term b2 = s->make_symbol("b2", boolsort);
  Term b3 = s->make_symbol("b3", boolsort);
  Term c = s->make_symbol("c", boolsort);
  s->assert_formula(c);
  // satisfied by c alone, so it leaves b2 unconstrained
  s->assert_formula(s->make_term(Op::Or, b2, c));
  // b1 and b3 occur in no assertion
  ASSERT_TRUE(
      s->check_sat_assuming(TermVec{ b1, b2, s->make_term(Op::Not, b3) })
          .is_sat());
  EXPECT_TRUE(s->get_value(b1)->to_bool());
  EXPECT_TRUE(s->get_value(b2)->to_bool());
  EXPECT_FALSE(s->get_value(b3)->to_bool());
}

TEST_P(UnitSolveTests, NonBooleanAssumptionAssumesNothing)
{
  Term p = s->make_symbol("p", boolsort);
  Term x = s->make_symbol("x", bvsort);
  s->assert_formula(p);

  EXPECT_THROW(s->check_sat_assuming(TermVec{ s->make_term(Op::Not, p), x }),
               IncorrectUsageException);
  // the (not p) before the refused assumption must not have been assumed
  EXPECT_TRUE(s->check_sat().is_sat());
}

TEST_P(UnitSolveTests, RefusesNonBooleanAndNullAssertions)
{
  EXPECT_THROW(s->assert_formula(s->make_symbol("x", bvsort)),
               IncorrectUsageException);
  EXPECT_THROW(s->assert_formula(Term()), IncorrectUsageException);
}

TEST_P(UnitSolveTests, WrappersDumpAsWrappedSolver)
{
  solvers::Kind kind = GetParam().solver_kind;
  std::string prefix = testing::TempDir() + to_string(kind);
  std::string plain = dump_equality(
      create_solver(SolverConfiguration(kind, false)), prefix + "-plain.smt2");
  // a logging configuration wraps the plain solver in a LoggingSolver
  EXPECT_EQ(dump_equality(create_solver(GetParam()), prefix + "-param.smt2"),
            plain);
  std::ostringstream printed;
  EXPECT_EQ(dump_equality(solvers::printing(create_solver(GetParam()), printed),
                          prefix + "-printing.smt2"),
            plain);
}

TEST_P(UnitSolveTests, DumpRefusesUnopenableFile)
{
  EXPECT_THROW(s->dump_smt2(testing::TempDir() + "no-such-dir/dump.smt2"),
               SystemException);
}

TEST_P(UnitSolveTests, DumpReportsFailedWrite)
{
  if (!std::filesystem::exists("/dev/full"))
  {
    GTEST_SKIP() << "this system has no /dev/full to fail writes";
  }
  EXPECT_THROW(s->dump_smt2("/dev/full"), SystemException);
}

INSTANTIATE_TEST_SUITE_P(
    ParameterizedUnitSolveTests,
    UnitSolveTests,
    testing::ValuesIn(filter_solver_configurations_with_generic(
        { SolverAttribute::TERMITER })));

TEST(Result, ComparesByKindAlone)
{
  EXPECT_EQ(Result::unknown("one"), Result::unknown("another"));
  EXPECT_FALSE(Result::unknown("one") != Result::unknown("another"));
  EXPECT_NE(Result::sat(), Result::unsat());
  EXPECT_NE(Result::unknown(), Result());
}

TEST(Result, NullPrintsNull) { EXPECT_EQ(Result().to_string(), "null"); }

}  // namespace

}  // namespace smt::tests
