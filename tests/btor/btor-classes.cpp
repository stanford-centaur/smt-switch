/*!
 * \file btor-classes.cpp
 * \brief Tests that the Boolector backend hands out its own classes, holding
 *        Boolector's objects
 * \author Áron Ricardo Perez-Lopez
 * \date 2026
 * \copyright See the LICENSE file in the top-level source directory.
 */
#include <boolector.h>
#include <gtest/gtest.h>

#include <memory>
#include <string>

#include "smt-switch/boolector_solver.h"
#include "smt-switch/boolector_sort.h"
#include "smt-switch/boolector_term.h"
#include "smt-switch/sort.h"

namespace smt::tests {

namespace {

TEST(BtorClasses, SortHoldsTheBoolectorSort)
{
  auto s = std::make_shared<BoolectorSolver>();
  auto bv8 = std::dynamic_pointer_cast<BoolectorSortBase>(
      s->make_sort(SortKind::BV, 8));
  ASSERT_NE(bv8, nullptr);
  Btor * btor = s->get_btor().get();
  EXPECT_TRUE(boolector_is_bitvec_sort(btor, bv8->get_btor_sort()));
  EXPECT_EQ(boolector_bitvec_sort_get_width(btor, bv8->get_btor_sort()), 8U);
}

TEST(BtorClasses, TermHoldsTheBoolectorNode)
{
  auto s = std::make_shared<BoolectorSolver>();
  auto x = std::dynamic_pointer_cast<BoolectorTerm>(
      s->make_symbol("x", s->make_sort(SortKind::BV, 8)));
  ASSERT_NE(x, nullptr);
  Btor * btor = s->get_btor().get();
  EXPECT_EQ(boolector_get_width(btor, x->get_btor_node()), 8U);
  EXPECT_STREQ(boolector_get_symbol(btor, x->get_btor_node()), "x");
}

}  // namespace

}  // namespace smt::tests
