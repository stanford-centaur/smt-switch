/*!
 * \file unit-term-id.cpp
 * \brief Unit tests for Term unique ids
 * \author Makai Mann
 * \date 2020
 * \copyright See the LICENSE file in the top-level source directory.
 */
#include <gtest/gtest.h>

#include <string>
#include <vector>

#include "available_solvers.h"
#include "smt-switch/ops.h"
#include "smt-switch/smt_defs.h"
#include "smt-switch/solver.h"
#include "smt-switch/sort.h"
#include "smt-switch/term.h"
#include "solver_test.h"

namespace smt::tests {

namespace {

GTEST_ALLOW_UNINSTANTIATED_PARAMETERIZED_TEST(TermIdTest);
class TermIdTest : public SolverTest
{
 protected:
  void SetUp() override
  {
    SolverTest::SetUp();
    s->set_opt("produce-models", "true");
    enable_incremental();

    boolsort = s->make_sort(SortKind::BOOL);
    bvsort = s->make_sort(SortKind::BV, 4);
    a = s->make_symbol("a", boolsort);
    b = s->make_symbol("b", boolsort);
    x = s->make_symbol("x", bvsort);
    y = s->make_symbol("y", bvsort);
    one = s->make_term(1, bvsort);
  }
  Sort boolsort, bvsort;
  Term a, b, x, y, one;
};

TEST_P(TermIdTest, IdsFollowTermEquality)
{
  EXPECT_EQ(a->get_id(), a->get_id());
  EXPECT_EQ(x->get_id(), x->get_id());

  EXPECT_NE(a->get_id(), b->get_id());
  EXPECT_NE(x->get_id(), y->get_id());
  EXPECT_NE(x->get_id(), one->get_id());

  Term second_one = s->make_term(1, bvsort);
  Term two = s->make_term(2, bvsort);
  EXPECT_EQ(one->get_id(), second_one->get_id());
  EXPECT_EQ(one, second_one);
  EXPECT_NE(one->get_id(), two->get_id());
  EXPECT_NE(one, two);

  Term a_and_b = s->make_term(Op::And, a, b);
  EXPECT_NE(b->get_id(), a_and_b->get_id());

  Term a_and_b_2 = s->make_term(Op::And, a, b);
  EXPECT_EQ(a_and_b->get_id(), a_and_b_2->get_id());

  Term xp1 = s->make_term(Op::BVAdd, x, one);
  EXPECT_NE(x->get_id(), xp1->get_id());

  Term xp1_2 = s->make_term(Op::BVAdd, x, one);
  EXPECT_EQ(xp1->get_id(), xp1_2->get_id());

  Term yp1 = s->make_term(Op::BVAdd, y, one);
  EXPECT_NE(y->get_id(), yp1->get_id());

  Term yp1_2 = s->make_term(Op::BVAdd, y, one);
  EXPECT_EQ(yp1->get_id(), yp1->get_id());
}

INSTANTIATE_TEST_SUITE_P(
    ,
    TermIdTest,
    testing::ValuesIn(available_solver_configurations_with_generic()),
    ConfigName());

}  // namespace

}  // namespace smt::tests
