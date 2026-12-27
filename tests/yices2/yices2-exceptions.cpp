/*!
 * \file yices2-exceptions.cpp
 * \brief The exceptions Yices2 throws for failed calls and refused operators
 * \author Áron Ricardo Perez-Lopez
 * \date 2026
 * \copyright See the LICENSE file in the top-level source directory.
 *
 * Yices keeps the code of its last error until it is cleared, so a failed
 * call that is reported without clearing it would be reported again by the
 * next call that checks for one.
 */
#include <gtest/gtest.h>

#include <string>

#include "smt-switch/exceptions.h"
#include "smt-switch/ops.h"
#include "smt-switch/smt_defs.h"
#include "smt-switch/solver.h"
#include "smt-switch/sort.h"
#include "smt-switch/yices2_factory.h"

namespace smt::tests {

namespace {

TEST(Yices2Exceptions, LaterCallsDoNotReportAnEarlierError)
{
  SmtSolver s = Yices2SolverFactory::create(false);
  // wider than the widest bit-vector Yices2 makes
  EXPECT_THROW(s->make_sort(SortKind::BV, 1ULL << 31U),
               IncorrectUsageException);
  EXPECT_NO_THROW(s->make_sort(SortKind::BV, 4));

  SmtSolver fresh = Yices2SolverFactory::create(false);
  EXPECT_NO_THROW(fresh->make_sort(SortKind::BV, 4));
}

TEST(Yices2Exceptions, RefusedPushLeavesNoError)
{
  SmtSolver s = Yices2SolverFactory::create(false);
  s->set_opt("incremental", "false");
  EXPECT_THROW(s->push(), NotImplementedException);
  EXPECT_EQ(s->get_context_level(), 0u);
  EXPECT_NO_THROW(s->make_sort(SortKind::BV, 4));
}

TEST(Yices2Exceptions, MissingOperatorsAreNotImplemented)
{
  SmtSolver s = Yices2SolverFactory::create(false);
  Sort bvsort = s->make_sort(SortKind::BV, 4);
  Term x = s->make_symbol("x", bvsort);
  Term y = s->make_symbol("y", bvsort);

  Term p = s->make_param("p", bvsort);
  Term body = s->make_term(Op::Equal, p, y);

  EXPECT_THROW(s->make_term(Op::Apply_Tester, x, y), NotImplementedException);
  EXPECT_THROW(s->make_term(Op::Forall, p, body), NotImplementedException);
}

TEST(Yices2Exceptions, MisappliedOperatorsAreIncorrectUsage)
{
  SmtSolver s = Yices2SolverFactory::create(false);
  Sort bvsort = s->make_sort(SortKind::BV, 4);
  Term x = s->make_symbol("x", bvsort);
  Term y = s->make_symbol("y", bvsort);

  EXPECT_THROW(s->make_term(Op(Op::Not, 3), x), IncorrectUsageException);
  EXPECT_THROW(s->make_term(Op(Op::Extract, 3, 0), x, y),
               IncorrectUsageException);
  EXPECT_THROW(s->make_term(Op::Concat, x), IncorrectUsageException);
}

}  // namespace

}  // namespace smt::tests
