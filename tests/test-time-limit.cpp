/*!
 * \file test-time-limit.cpp
 * \brief Tests for time limit option
 * \author Makai Mann
 * \date 2021
 * \copyright See the LICENSE file in the top-level source directory.
 */
#include <gtest/gtest.h>

#include <chrono>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <string>
#include <unordered_set>
#include <vector>

#include "available_solvers.h"
#include "smt-switch/exceptions.h"
#include "smt-switch/ops.h"
#include "smt-switch/result.h"
#include "smt-switch/smt_defs.h"
#include "smt-switch/solver.h"
#include "smt-switch/sort.h"

namespace smt::tests {

namespace {

GTEST_ALLOW_UNINSTANTIATED_PARAMETERIZED_TEST(TimeLimitTests);
class TimeLimitTests : public testing::Test,
                       public testing::WithParamInterface<SolverConfiguration>
{
 protected:
  void SetUp() override
  {
    s = create_solver(GetParam());
    s->set_opt("produce-models", "true");
  }
  /** Asserts a pigeonhole problem too hard to finish inside the limit, and
   *  returns a free boolean usable as a check_sat_assuming assumption.
   */
  Term set_up_hard_problem(const SmtSolver & solver) const
  {
    solver->set_opt("incremental", "true");
    solver->set_opt("time-limit", std::to_string(time_limit));

    Term b = solver->make_symbol("b", solver->make_sort(SortKind::BOOL));
    solver->assert_formula(b);

    // Bitwuzla ties a sort to the solver that made it, so each solver has to
    // build its own rather than share one from the fixture.
    Sort bvsort = solver->make_sort(SortKind::BV, bv_width);
    std::size_t num_vars = (std::size_t{ 1 } << bv_width) + 1;
    TermVec vars;
    vars.reserve(num_vars);
    for (std::size_t i = 0; i < num_vars; ++i)
    {
      vars.push_back(solver->make_symbol("x" + std::to_string(i), bvsort));
    }

    solver->push();
    for (std::size_t i = 0; i < num_vars - 1; ++i)
    {
      for (std::size_t j = i + 1; j < num_vars; ++j)
      {
        solver->assert_formula(
            solver->make_term(Op::Distinct, vars[i], vars[j]));
      }
    }
    return b;
  }

  SmtSolver s;
  std::uint64_t bv_width = 6;
  // Each hard check waits out the whole limit, so keep it short.
  double time_limit = 0.1;
};

TEST_P(TimeLimitTests, TestTimeLimit)
{
  set_up_hard_problem(s);

  // A steady clock, since the system clock can jump backwards and fail the
  // lower bound.
  auto start = std::chrono::steady_clock::now();
  Result r = s->check_sat();
  auto stop = std::chrono::steady_clock::now();
  std::chrono::duration<double> duration = stop - start;
  ASSERT_TRUE(r.is_unknown());
  // cvc5 times the limit with the system clock, which NTP may run slightly
  // fast, so allow a shortfall of 1%: far above any slew rate, and far below
  // a mistake in the units.
  EXPECT_GE(duration.count(), time_limit * 0.99);
  // Idle, every solver stops within a few milliseconds of the limit, but on
  // a loaded machine the overshoot reaches a few hundred.
  EXPECT_LT(duration.count(), time_limit + 0.5);
  s->pop();
  r = s->check_sat();
  ASSERT_TRUE(r.is_sat());
}

TEST_P(TimeLimitTests, TestTimeLimitAssuming)
{
  // Both entry points have to describe a timeout the same way. Yices2's
  // check_sat_assuming worked out whether the limit had fired and then threw
  // that away, answering a bare unknown where check_sat said why. Each check
  // gets its own solver: a context interrupted by the limit does not accept
  // another query.
  Term b = set_up_hard_problem(s);
  Result assuming = s->check_sat_assuming({ b });
  ASSERT_TRUE(assuming.is_unknown());

  SmtSolver plain_solver = create_solver(GetParam());
  plain_solver->set_opt("produce-models", "true");
  set_up_hard_problem(plain_solver);
  Result plain = plain_solver->check_sat();
  ASSERT_TRUE(plain.is_unknown());

  ASSERT_EQ(assuming.get_explanation(), plain.get_explanation());
}

TEST_P(TimeLimitTests, TimeLimitAfterReset)
{
  // the solver after the reset keeps its time limit working
  s->set_opt("time-limit", std::to_string(time_limit));
  s->reset();
  set_up_hard_problem(s);
  EXPECT_TRUE(s->check_sat().is_unknown());
}

TEST_P(TimeLimitTests, ResetDropsTimeLimit)
{
  // a limit set before the reset must not cut short a query after it
  s->set_opt("time-limit", "0.001");
  s->reset();

  // a pigeonhole problem that takes well over the old limit, but finishes
  Sort bvsort = s->make_sort(SortKind::BV, 3);
  Term holes = s->make_term(6, bvsort);
  TermVec vars;
  for (std::size_t i = 0; i < 7; ++i)
  {
    vars.push_back(s->make_symbol("x" + std::to_string(i), bvsort));
    s->assert_formula(s->make_term(Op::BVUlt, vars.back(), holes));
  }
  for (std::size_t i = 0; i < vars.size(); ++i)
  {
    for (std::size_t j = i + 1; j < vars.size(); ++j)
    {
      s->assert_formula(s->make_term(Op::Distinct, vars[i], vars[j]));
    }
  }
  EXPECT_TRUE(s->check_sat().is_unsat());
}

TEST_P(TimeLimitTests, RemovedLimitAfterTimeout)
{
  // a query after the limit is removed runs to the end, even though the
  // one before it ran out of time
  set_up_hard_problem(s);
  ASSERT_TRUE(s->check_sat().is_unknown());
  s->pop();
  try
  {
    s->set_opt("time-limit", "0");
  }
  catch (const IncorrectUsageException & e)
  {
    GTEST_SKIP() << e.what();
  }
  EXPECT_TRUE(s->check_sat().is_sat());
}

TEST_P(TimeLimitTests, HugeLimitStillSolves)
{
  // A limit past anything a clock or timer can count is as good as none.
  s->set_opt("time-limit", "1e300");
  Term b = s->make_symbol("b", s->make_sort(SortKind::BOOL));
  s->assert_formula(b);
  EXPECT_TRUE(s->check_sat().is_sat());
}

TEST_P(TimeLimitTests, RefusesValueOtherThanNonnegativeNumber)
{
  for (const char * value : { "-1", "abc", "1s", "", "inf", "nan" })
  {
    EXPECT_THROW(s->set_opt("time-limit", value), IncorrectUsageException)
        << value;
  }
}

INSTANTIATE_TEST_SUITE_P(
    ParameterizedTimeLimitTests,
    TimeLimitTests,
    testing::ValuesIn(filter_solver_configurations_with_generic(
        { SolverAttribute::TIMELIMIT })));

}  // namespace

}  // namespace smt::tests
