/*!
 * \file btor-substituted-values.cpp
 * \brief Tests what Boolector terms report after a substitution simplifies
 *        them
 * \author Áron Ricardo Perez-Lopez
 * \date 2026
 * \copyright See the LICENSE file in the top-level source directory.
 *
 * Boolector substitutes the symbols an assertion fixes when it checks, so a
 * term made before the check can have other children afterwards, or become a
 * value.
 */
#include <gtest/gtest.h>

#include <memory>
#include <string>

#include "smt-switch/boolector_factory.h"
#include "smt-switch/ops.h"
#include "smt-switch/result.h"
#include "smt-switch/smt_defs.h"
#include "smt-switch/solver.h"
#include "smt-switch/sort.h"
#include "smt-switch/term.h"

namespace smt::tests {

namespace {

TEST(BtorSubstitutedValues, BitVector)
{
  SmtSolver s = BoolectorSolverFactory::create(false);
  Sort bvsort4 = s->make_sort(SortKind::BV, 4);
  Term x = s->make_symbol("x", bvsort4);
  Term y = s->make_symbol("y", bvsort4);
  Term sum = s->make_term(Op::BVAdd, x, y);
  s->assert_formula(s->make_term(Op::Equal, x, s->make_term(1, bvsort4)));
  s->assert_formula(s->make_term(Op::Equal, y, s->make_term(2, bvsort4)));
  ASSERT_TRUE(s->check_sat().is_sat());

  EXPECT_TRUE(sum->is_value());
  EXPECT_EQ(sum->to_int(), 3);
  EXPECT_FALSE(x->is_value());
}

TEST(BtorSubstitutedValues, Array)
{
  SmtSolver s = BoolectorSolverFactory::create(false);
  Sort bvsort4 = s->make_sort(SortKind::BV, 4);
  Sort arrsort = s->make_sort(SortKind::ARRAY, bvsort4, bvsort4);
  Term zero = s->make_term(0, bvsort4);
  Term c = s->make_symbol("c", s->make_sort(SortKind::BOOL));
  Term a = s->make_symbol("a", arrsort);
  Term ite = s->make_term(Op::Ite, c, s->make_term(zero, arrsort), a);
  Term store = s->make_term(Op::Store, ite, zero, s->make_term(1, bvsort4));
  s->assert_formula(c);
  ASSERT_TRUE(s->check_sat().is_sat());

  EXPECT_TRUE(ite->is_value());
  EXPECT_TRUE(store->is_value());
}

TEST(BtorSubstitutedValues, Children)
{
  SmtSolver s = BoolectorSolverFactory::create(false);
  s->set_opt("incremental", "true");
  Sort bvsort4 = s->make_sort(SortKind::BV, 4);
  Term x = s->make_symbol("x", bvsort4);
  Term y = s->make_symbol("y", bvsort4);
  Term sum = s->make_term(Op::BVAdd, x, y);
  EXPECT_EQ(TermVec(sum->begin(), sum->end()), (TermVec{ x, y }));

  s->assert_formula(s->make_term(Op::Equal, x, s->make_term(1, bvsort4)));
  ASSERT_TRUE(s->check_sat().is_sat());
  EXPECT_EQ(sum->get_op(), Op::BVAdd);
  EXPECT_EQ(TermVec(sum->begin(), sum->end()),
            (TermVec{ y, s->make_term(1, bvsort4) }));

  s->assert_formula(s->make_term(Op::Equal, y, s->make_term(2, bvsort4)));
  ASSERT_TRUE(s->check_sat().is_sat());
  EXPECT_TRUE(sum->is_value());
  EXPECT_EQ(sum->begin(), sum->end());
}

}  // namespace

}  // namespace smt::tests
