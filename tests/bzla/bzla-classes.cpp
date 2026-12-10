/*!
 * \file bzla-classes.cpp
 * \brief Tests that the Bitwuzla backend hands out its own classes, holding
 *        Bitwuzla's objects
 * \author Áron Ricardo Perez-Lopez
 * \date 2026
 * \copyright See the LICENSE file in the top-level source directory.
 */
#include <bitwuzla/cpp/bitwuzla.h>
#include <gtest/gtest.h>

#include <functional>
#include <memory>
#include <optional>
#include <string>

#include "smt-switch/bitwuzla_factory.h"
#include "smt-switch/bitwuzla_interpolator.h"
#include "smt-switch/bitwuzla_sort.h"
#include "smt-switch/bitwuzla_term.h"
#include "smt-switch/interpolator.h"
#include "smt-switch/smt_defs.h"
#include "smt-switch/solver.h"
#include "smt-switch/sort.h"

namespace smt::tests {

namespace {

TEST(BzlaClasses, SortHoldsTheBitwuzlaSort)
{
  SmtSolver s = BitwuzlaSolverFactory::create(false);
  auto bv8 = std::dynamic_pointer_cast<BzlaSort>(s->make_sort(SortKind::BV, 8));
  ASSERT_NE(bv8, nullptr);
  bitwuzla::Sort native = bv8->get_bitwuzla_sort();
  EXPECT_TRUE(native.is_bv());
  EXPECT_EQ(native.bv_size(), 8U);
}

TEST(BzlaClasses, TermHoldsTheBitwuzlaTerm)
{
  SmtSolver s = BitwuzlaSolverFactory::create(false);
  auto bv8 = std::dynamic_pointer_cast<BzlaSort>(s->make_sort(SortKind::BV, 8));
  ASSERT_NE(bv8, nullptr);
  auto x = std::dynamic_pointer_cast<BzlaTerm>(s->make_symbol("x", bv8));
  ASSERT_NE(x, nullptr);
  bitwuzla::Term native = x->get_bitwuzla_term();
  EXPECT_EQ(native.sort(), bv8->get_bitwuzla_sort());
  ASSERT_TRUE(native.symbol().has_value());
  EXPECT_EQ(native.symbol()->get(), "x");
}

TEST(BzlaClasses, InterpolatorIsABzlaInterpolator)
{
  EXPECT_NE(std::dynamic_pointer_cast<BzlaInterpolator>(
                BitwuzlaSolverFactory::create_interpolator()),
            nullptr);
}

}  // namespace

}  // namespace smt::tests
