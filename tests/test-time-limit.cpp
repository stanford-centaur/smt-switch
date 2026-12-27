/*!
 * \file test-time-limit.cpp
 * \brief Tests for time limit option
 * \author Makai Mann
 * \date 2021
 * \copyright See the LICENSE file in the top-level source directory.
 */
#include <gtest/gtest.h>
#include <sys/time.h>

#include <chrono>
#include <csignal>
#include <cstddef>
#include <cstdint>
#include <future>
#include <iterator>
#include <memory>
#include <string>
#include <thread>
#include <unordered_set>
#include <vector>

#include "available_solvers.h"
#include "smt-switch/exceptions.h"
#include "smt-switch/interpolator.h"
#include "smt-switch/ops.h"
#include "smt-switch/result.h"
#include "smt-switch/smt_defs.h"
#include "smt-switch/solver.h"
#include "smt-switch/solver_enums.h"
#include "smt-switch/solver_factory.h"
#include "smt-switch/sort.h"
#include "smt-switch/term_builder.h"
#include "solver_test.h"

namespace smt::tests {

namespace {

// Each hard check waits out the whole limit, so keep it short.
constexpr double time_limit = 0.1;

/** The constraints of a pigeonhole problem too hard to finish inside the
 *  limit: one more bit-vector than its width has values, all different
 */
TermVec pigeonhole(AbsTermBuilder & builder, std::uint64_t width = 6)
{
  // Bitwuzla ties a sort to the solver that made it, so each one builds its
  // own.
  Sort bvsort = builder.make_sort(SortKind::BV, width);
  TermVec vars;
  for (std::size_t i = 0; i < (std::size_t{ 1 } << width) + 1; ++i)
  {
    vars.push_back(builder.make_symbol("x" + std::to_string(i), bvsort));
  }
  TermVec distincts;
  for (std::size_t i = 0; i < vars.size(); ++i)
  {
    for (std::size_t j = i + 1; j < vars.size(); ++j)
    {
      distincts.push_back(builder.make_term(Op::Distinct, vars[i], vars[j]));
    }
  }
  return distincts;
}

/** Asserts the pigeonhole problem in a scope of its own, so solver must be
 *  incremental
 *  @return a free boolean, asserted outside that scope, usable as a
 *          check_sat_assuming assumption
 */
Term assert_pigeonhole(const SmtSolver & solver)
{
  Term b = solver->make_symbol("b", solver->make_sort(SortKind::BOOL));
  solver->assert_formula(b);
  const TermVec distincts = pigeonhole(*solver);
  solver->push();
  for (const Term & distinct : distincts)
  {
    solver->assert_formula(distinct);
  }
  return b;
}

GTEST_ALLOW_UNINSTANTIATED_PARAMETERIZED_TEST(TimeLimitTest);
class TimeLimitTest : public SolverTest
{
 protected:
  void SetUp() override
  {
    SolverTest::SetUp();
    enable_incremental();
    s->set_opt("produce-models", "true");
  }
};

TEST_P(TimeLimitTest, StopsCheckSat)
{
  s->set_opt("time-limit", std::to_string(time_limit));
  assert_pigeonhole(s);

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

TEST_P(TimeLimitTest, StopsCheckSatAssuming)
{
  // Both entry points have to describe a timeout the same way. Yices2's
  // check_sat_assuming worked out whether the limit had fired and then threw
  // that away, answering a bare unknown where check_sat said why. Each check
  // gets its own solver: a context interrupted by the limit does not accept
  // another query.
  s->set_opt("time-limit", std::to_string(time_limit));
  Term b = assert_pigeonhole(s);
  Result assuming = s->check_sat_assuming({ b });
  ASSERT_TRUE(assuming.is_unknown());

  SmtSolver plain_solver = create_solver(GetParam());
  plain_solver->set_opt("incremental", "true");
  plain_solver->set_opt("produce-models", "true");
  plain_solver->set_opt("time-limit", std::to_string(time_limit));
  assert_pigeonhole(plain_solver);
  Result plain = plain_solver->check_sat();
  ASSERT_TRUE(plain.is_unknown());

  ASSERT_EQ(assuming.get_explanation(), plain.get_explanation());
}

TEST_P(TimeLimitTest, SetAfterTerms)
{
  // terms exist, but nothing is asserted yet
  s->make_symbol("y", s->make_sort(SortKind::BOOL));
  s->set_opt("time-limit", std::to_string(time_limit));
  assert_pigeonhole(s);
  EXPECT_TRUE(s->check_sat().is_unknown());
}

TEST_P(TimeLimitTest, WorksAfterReset)
{
  // the solver after the reset keeps its time limit working
  s->set_opt("time-limit", std::to_string(time_limit));
  s->reset();
  s->set_opt("incremental", "true");
  s->set_opt("time-limit", std::to_string(time_limit));
  assert_pigeonhole(s);
  EXPECT_TRUE(s->check_sat().is_unknown());
}

TEST_P(TimeLimitTest, ResetDropsLimit)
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

TEST_P(TimeLimitTest, RemovedLimitAfterTimeout)
{
  // a query after the limit is removed runs to the end, even though the
  // one before it ran out of time
  s->set_opt("time-limit", std::to_string(time_limit));
  assert_pigeonhole(s);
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

TEST_P(TimeLimitTest, HugeLimitStillSolves)
{
  // A limit past anything a clock or timer can count is as good as none.
  s->set_opt("time-limit", "1e300");
  Term b = s->make_symbol("b", s->make_sort(SortKind::BOOL));
  s->assert_formula(b);
  EXPECT_TRUE(s->check_sat().is_sat());
}

TEST_P(TimeLimitTest, RefusesValueOtherThanNonnegativeNumber)
{
  for (const char * value : { "-1", "abc", "1s", "", "inf", "nan" })
  {
    EXPECT_THROW(s->set_opt("time-limit", value), IncorrectUsageException)
        << value;
  }
}

TEST_P(TimeLimitTest, ConcurrentChecks)
{
  s->set_opt("time-limit", std::to_string(time_limit));
  assert_pigeonhole(s);
  SmtSolver other = create_solver(GetParam());
  other->set_opt("time-limit", std::to_string(time_limit));

  std::promise<void> started;
  std::future<void> started_future = started.get_future();
  std::future<Result> running =
      std::async(std::launch::async, [this, &started] {
        started.set_value();
        return s->check_sat();
      });
  // Waiting for the thread, however slow it is to be scheduled, leaves only
  // the few calls between its signal and the start of its check to sleep
  // through.
  started_future.wait();
  std::this_thread::sleep_for(std::chrono::milliseconds(10));
  try
  {
    EXPECT_TRUE(other->check_sat().is_sat());
  }
  catch (const NotImplementedException &)
  {
    // A backend may allow one time-limited check at a time.
  }
  EXPECT_TRUE(running.get().is_unknown());
}

// how many SIGALRMs reached the program's own handler
volatile sig_atomic_t alarms = 0;

void count_alarm(int /* signum */) { alarms = alarms + 1; }

void (*alarm_handler())(int)
{
  struct sigaction current{};
  sigaction(SIGALRM, nullptr, &current);
  return current.sa_handler;
}

/** Checks that time limits leave alone the program's own SIGALRM handler and
 *  timer, which a backend could use to time its checks
 */
GTEST_ALLOW_UNINSTANTIATED_PARAMETERIZED_TEST(TimeLimitAlarmTest);
class TimeLimitAlarmTest : public TimeLimitTest
{
 protected:
  void SetUp() override
  {
    TimeLimitTest::SetUp();
    alarms = 0;
    struct sigaction counting{};
    counting.sa_handler = count_alarm;
    sigemptyset(&counting.sa_mask);
    sigaction(SIGALRM, &counting, &previous_action);
  }

  void TearDown() override
  {
    itimerval disarm{};
    setitimer(ITIMER_REAL, &disarm, nullptr);
    sigaction(SIGALRM, &previous_action, nullptr);
    TimeLimitTest::TearDown();
  }

  struct sigaction previous_action{};
};

TEST_P(TimeLimitAlarmTest, KeepsHandler)
{
  s->set_opt("time-limit", "10");
  s->assert_formula(s->make_symbol("b", s->make_sort(SortKind::BOOL)));

  EXPECT_TRUE(s->check_sat().is_sat());
  EXPECT_EQ(alarm_handler(), count_alarm);
  raise(SIGALRM);
  EXPECT_EQ(alarms, 1);
}

TEST_P(TimeLimitAlarmTest, KeepsHandlerAfterTimeout)
{
  s->set_opt("time-limit", std::to_string(time_limit));
  assert_pigeonhole(s);

  EXPECT_TRUE(s->check_sat().is_unknown());
  EXPECT_EQ(alarm_handler(), count_alarm);
  // the limit's own alarm, if it used one, did not reach the program
  EXPECT_EQ(alarms, 0);
}

TEST_P(TimeLimitAlarmTest, KeepsArmedTimer)
{
  itimerval program_timer{};
  program_timer.it_value.tv_sec = 60;
  setitimer(ITIMER_REAL, &program_timer, nullptr);

  s->set_opt("time-limit", "10");
  // A backend timing its checks with SIGALRM may refuse while the program's
  // timer is armed.
  bool refused = false;
  try
  {
    EXPECT_TRUE(s->check_sat().is_sat());
  }
  catch (const NotImplementedException &)
  {
    refused = true;
  }

  itimerval remaining{};
  getitimer(ITIMER_REAL, &remaining);
  EXPECT_GT(remaining.it_value.tv_sec, 0);
  EXPECT_EQ(alarm_handler(), count_alarm);

  if (refused)
  {
    // the refusal left the timer free for a later check
    itimerval disarm{};
    setitimer(ITIMER_REAL, &disarm, nullptr);
    SmtSolver other = create_solver(GetParam());
    other->set_opt("time-limit", "10");
    EXPECT_TRUE(other->check_sat().is_sat());
  }
}

GTEST_ALLOW_UNINSTANTIATED_PARAMETERIZED_TEST(TimeLimitInterpolatorTest);
class TimeLimitInterpolatorTest
    : public testing::TestWithParam<interpolators::Kind>
{
};

TEST_P(TimeLimitInterpolatorTest, StopsGetInterpolant)
{
  SmtInterpolator itp = interpolators::create(GetParam());
  itp->set_opt("time-limit", std::to_string(time_limit));
  // Yices2's MCSAT finishes the smaller one in about 2.5 limits, too close
  // to stop reliably.
  const TermVec distincts = pigeonhole(*itp, 7);
  auto middle = std::next(distincts.begin(),
                          static_cast<std::ptrdiff_t>(distincts.size() / 2));
  Term A = itp->make_term(Op::And, TermVec(distincts.begin(), middle));
  Term B = itp->make_term(Op::And, TermVec(middle, distincts.end()));
  Term I;
  Result r = itp->get_interpolant(A, B, I);
  EXPECT_TRUE(r.is_unknown()) << r;

  // The interpolator still answers once a query is cut off. A query on
  // booleans alone, as cvc5 needs more than the limit to interpolate even
  // the simplest bit-vector one.
  Term p = itp->make_symbol("p", itp->make_sort(SortKind::BOOL));
  r = itp->get_interpolant(p, itp->make_term(Op::Not, p), I);
  EXPECT_TRUE(r.is_unsat()) << r;
  EXPECT_TRUE(I);
}

INSTANTIATE_TEST_SUITE_P(
    ,
    TimeLimitTest,
    testing::ValuesIn(filter_solver_configurations_with_generic(
        { SolverAttribute::TIMELIMIT })),
    ConfigName());

INSTANTIATE_TEST_SUITE_P(
    ,
    TimeLimitAlarmTest,
    testing::ValuesIn(filter_solver_configurations_with_generic(
        { SolverAttribute::TIMELIMIT })),
    ConfigName());

INSTANTIATE_TEST_SUITE_P(,
                         TimeLimitInterpolatorTest,
                         testing::ValuesIn(filter_interpolator_kinds(
                             { SolverAttribute::THEORY_BV,
                               SolverAttribute::TIMELIMIT })),
                         testing::PrintToStringParamName());

}  // namespace

}  // namespace smt::tests
