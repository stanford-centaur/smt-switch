/*!
 * \file yices2-classes.cpp
 * \brief Tests that the Yices2 backend hands out its own classes, holding
 *        Yices2's objects
 * \author Áron Ricardo Perez-Lopez
 * \date 2026
 * \copyright See the LICENSE file in the top-level source directory.
 */
#include <gmp.h>  // IWYU pragma: keep (required by yices.h)
#include <gtest/gtest.h>
#include <yices.h>

#include <memory>
#include <string>

#include "smt-switch/interpolator.h"
#include "smt-switch/smt_defs.h"
#include "smt-switch/solver.h"
#include "smt-switch/sort.h"
#include "smt-switch/yices2_factory.h"
#include "smt-switch/yices2_interpolator.h"
#include "smt-switch/yices2_sort.h"

namespace smt::tests {

namespace {

TEST(Yices2Classes, SortHoldsTheYices2Type)
{
  SmtSolver s = Yices2SolverFactory::create(false);
  auto bv8 =
      std::dynamic_pointer_cast<Yices2Sort>(s->make_sort(SortKind::BV, 8));
  ASSERT_NE(bv8, nullptr);
  EXPECT_NE(yices_type_is_bitvector(bv8->get_ytype()), 0);
  EXPECT_EQ(yices_bvtype_size(bv8->get_ytype()), 8U);
}

TEST(Yices2Classes, InterpolatorIsAYices2Interpolator)
{
  if (!yices_has_mcsat())
  {
    GTEST_SKIP() << "this Yices2 was built without MCSAT, which interpolation "
                    "needs";
  }
  EXPECT_NE(std::dynamic_pointer_cast<Yices2Interpolator>(
                Yices2SolverFactory::create_interpolator()),
            nullptr);
}

}  // namespace

}  // namespace smt::tests
