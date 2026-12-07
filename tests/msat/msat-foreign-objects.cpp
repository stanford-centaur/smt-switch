/*!
 * \file msat-foreign-objects.cpp
 * \brief Tests that MathSAT refuses, and tells apart, terms and sorts from
 *        another environment
 * \author Áron Ricardo Perez-Lopez
 * \date 2026
 * \copyright See the LICENSE file in the top-level source directory.
 *
 * Each MathSAT solver has its own environment, and reset() replaces it, so
 * a term or sort made by another solver, or by the same one before a reset,
 * would be read by MathSAT as one of this environment's. Two solvers that
 * make the same terms and sorts in the same order get the same ids for
 * them.
 */
#include <gtest/gtest.h>

#include <memory>
#include <string>

#include "smt-switch/exceptions.h"
#include "smt-switch/interpolator.h"
#include "smt-switch/msat_factory.h"
#include "smt-switch/ops.h"
#include "smt-switch/result.h"
#include "smt-switch/smt_defs.h"
#include "smt-switch/solver.h"
#include "smt-switch/sort.h"

namespace smt::tests {

namespace {

TEST(MsatForeignObjects, AnotherSolversTermsRefused)
{
  SmtSolver s = MsatSolverFactory::create(false);
  s->set_opt("produce-models", "true");
  SmtSolver other = MsatSolverFactory::create(false);
  Sort bv8 = s->make_sort(SortKind::BV, 8);
  Term x = s->make_symbol("x", bv8);
  Sort other_bv8 = other->make_sort(SortKind::BV, 8);
  Term y = other->make_symbol("y", other_bv8);
  Term p = other->make_term(Op::Equal, y, y);
  Term f = other->make_symbol(
      "f",
      other->make_sort(SortKind::FUNCTION, SortVec{ other_bv8, other_bv8 }));

  EXPECT_THROW(s->assert_formula(p), IncorrectUsageException);
  EXPECT_THROW(s->check_sat_assuming(TermVec{ p }), IncorrectUsageException);
  EXPECT_THROW(s->make_term(Op::BVAdd, x, y), IncorrectUsageException);
  EXPECT_THROW(s->make_term(Op::Apply, f, x), IncorrectUsageException);
  EXPECT_THROW(s->substitute(x, { { x, y } }), IncorrectUsageException);
  EXPECT_THROW(s->substitute(x, { { y, x } }), IncorrectUsageException);
  EXPECT_THROW(s->substitute(y, { { x, x } }), IncorrectUsageException);
  Sort arr = s->make_sort(SortKind::ARRAY, bv8, bv8);
  EXPECT_THROW(s->make_term(y, arr), IncorrectUsageException);

  ASSERT_TRUE(s->check_sat().is_sat());
  EXPECT_THROW(s->get_value(y), IncorrectUsageException);
}

TEST(MsatForeignObjects, AnotherSolversAssertionRefused)
{
  SmtSolver s = MsatSolverFactory::create(false);
  SmtSolver other = MsatSolverFactory::create(false);
  Term a = s->make_symbol("a", s->make_sort(SortKind::BOOL));
  Term b = other->make_symbol("b", other->make_sort(SortKind::BOOL));
  s->assert_formula(a);

  EXPECT_THROW(s->assert_formula(other->make_term(Op::Not, b)),
               IncorrectUsageException);
  EXPECT_TRUE(s->check_sat().is_sat());
}

TEST(MsatForeignObjects, AnotherSolversSortsRefused)
{
  SmtSolver s = MsatSolverFactory::create(false);
  SmtSolver other = MsatSolverFactory::create(false);
  Sort bv8 = s->make_sort(SortKind::BV, 8);
  Sort other_bv8 = other->make_sort(SortKind::BV, 8);
  Sort other_arr = other->make_sort(SortKind::ARRAY, other_bv8, other_bv8);

  EXPECT_THROW(s->make_symbol("x", other_bv8), IncorrectUsageException);
  EXPECT_THROW(s->make_param("x", other_bv8), IncorrectUsageException);
  EXPECT_THROW(s->make_term(s->make_term(0, bv8), other_arr),
               IncorrectUsageException);
  EXPECT_THROW(s->make_sort(SortKind::ARRAY, bv8, other_bv8),
               IncorrectUsageException);
  EXPECT_THROW(s->make_sort(SortKind::FUNCTION, SortVec{ other_bv8, bv8 }),
               IncorrectUsageException);
  EXPECT_THROW(s->make_sort(SortKind::FUNCTION, SortVec{ bv8, other_bv8 }),
               IncorrectUsageException);
}

TEST(MsatForeignObjects, ObjectsFromBeforeResetRefused)
{
  SmtSolver s = MsatSolverFactory::create(false);
  Sort bv8 = s->make_sort(SortKind::BV, 8);
  Term x = s->make_symbol("x", bv8);
  Term p = s->make_term(Op::Equal, x, x);
  s->reset();

  EXPECT_THROW(s->assert_formula(p), IncorrectUsageException);
  EXPECT_THROW(s->make_symbol("y", bv8), IncorrectUsageException);
}

TEST(MsatForeignObjects, AnotherInterpolatorsTermsRefused)
{
  SmtInterpolator itp = MsatSolverFactory::create_interpolator();
  SmtInterpolator other = MsatSolverFactory::create_interpolator();
  Sort other_bv8 = other->make_sort(SortKind::BV, 8);
  Term y = other->make_symbol("y", other_bv8);
  Term other_a = other->make_term(Op::Equal, y, other->make_term(0, other_bv8));
  Term other_b = other->make_term(Op::Equal, y, other->make_term(1, other_bv8));
  Sort bv8 = itp->make_sort(SortKind::BV, 8);
  Term x = itp->make_symbol("x", bv8);
  Term a = itp->make_term(Op::Equal, x, itp->make_term(0, bv8));
  Term b = itp->make_term(Op::Equal, x, itp->make_term(1, bv8));

  Term out_I;
  EXPECT_THROW(itp->get_interpolant(a, other_b, out_I),
               IncorrectUsageException);
  EXPECT_THROW(itp->get_interpolant(other_a, b, out_I),
               IncorrectUsageException);
  EXPECT_TRUE(itp->get_interpolant(a, b, out_I).is_unsat());
}

TEST(MsatForeignObjects, AnotherSolversTermNotEqual)
{
  SmtSolver s = MsatSolverFactory::create(false);
  SmtSolver other = MsatSolverFactory::create(false);
  Term a = s->make_symbol("a", s->make_sort(SortKind::BOOL));
  Term b = other->make_symbol("b", other->make_sort(SortKind::BOOL));

  EXPECT_NE(a, b);
  EXPECT_NE(b, a);
}

TEST(MsatForeignObjects, AnotherSolversSortNotEqual)
{
  SmtSolver s = MsatSolverFactory::create(false);
  SmtSolver other = MsatSolverFactory::create(false);
  Sort bv8 = s->make_sort(SortKind::BV, 8);
  Sort other_bv8 = other->make_sort(SortKind::BV, 8);

  EXPECT_NE(bv8, other_bv8);
  EXPECT_NE(other_bv8, bv8);
  EXPECT_NE(bv8 < other_bv8, other_bv8 < bv8);
}

}  // namespace

}  // namespace smt::tests
