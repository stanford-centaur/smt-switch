/*!
 * \file cvc5-classes.cpp
 * \brief Tests that the cvc5 backend hands out its own classes, holding cvc5's
 *        objects
 * \author Áron Ricardo Perez-Lopez
 * \date 2026
 * \copyright See the LICENSE file in the top-level source directory.
 */
#include <cvc5/cvc5.h>
#include <gtest/gtest.h>

#include <memory>
#include <string>

#include "smt-switch/cvc5_factory.h"
#include "smt-switch/cvc5_interpolator.h"
#include "smt-switch/cvc5_sort.h"
#include "smt-switch/cvc5_term.h"
#include "smt-switch/interpolator.h"
#include "smt-switch/smt_defs.h"
#include "smt-switch/solver.h"
#include "smt-switch/sort.h"

namespace smt::tests {

namespace {

TEST(Cvc5Classes, SortIsACvc5Sort)
{
  SmtSolver s = Cvc5SolverFactory::create(false);
  EXPECT_NE(std::dynamic_pointer_cast<Cvc5Sort>(s->make_sort(SortKind::BV, 8)),
            nullptr);
}

TEST(Cvc5Classes, TermHoldsTheCvc5Term)
{
  SmtSolver s = Cvc5SolverFactory::create(false);
  auto x = std::dynamic_pointer_cast<Cvc5Term>(
      s->make_symbol("x", s->make_sort(SortKind::BV, 8)));
  ASSERT_NE(x, nullptr);
  cvc5::Term native = x->get_cvc5_term();
  EXPECT_TRUE(native.getSort().isBitVector());
  EXPECT_EQ(native.getSort().getBitVectorSize(), 8U);
  ASSERT_TRUE(native.hasSymbol());
  EXPECT_EQ(native.getSymbol(), "x");
}

TEST(Cvc5Classes, InterpolatorIsACvc5Interpolator)
{
  EXPECT_NE(std::dynamic_pointer_cast<Cvc5Interpolator>(
                Cvc5SolverFactory::create_interpolator()),
            nullptr);
}

}  // namespace

}  // namespace smt::tests
