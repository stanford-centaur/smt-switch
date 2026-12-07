/*!
 * \file msat-ownership.cpp
 * \brief Tests that the environment get_msat_env() returns outlives what it
 *        came from
 * \author Áron Ricardo Perez-Lopez
 * \date 2026
 * \copyright See the LICENSE file in the top-level source directory.
 *
 * get_msat_env() shares the MathSAT environment with the caller, so a pointer
 * taken before reset() or before the solver is destroyed still works
 * afterwards.
 */
#include <gtest/gtest.h>
#include <mathsat.h>

#include <memory>
#include <string>

#include "smt-switch/msat_solver.h"

namespace smt::tests {

namespace {

// asserts x = 3 for a fresh 4-bit x on e and solves
msat_result solve_on(msat_env e)
{
  msat_type bv = msat_get_bv_type(e, 4);
  msat_term x = msat_make_constant(e, msat_declare_function(e, "x", bv));
  msat_term three = msat_make_bv_number(e, "3", 4, 10);
  msat_assert_formula(e, msat_make_equal(e, x, three));
  return msat_solve(e);
}

TEST(MsatOwnership, UsableAfterReset)
{
  auto s = std::make_shared<MsatSolver>();
  std::shared_ptr<msat_env> env = s->get_msat_env();
  s->reset();
  EXPECT_NE(s->get_msat_env(), env);
  EXPECT_EQ(solve_on(*env), MSAT_SAT);
}

TEST(MsatOwnership, UsableAfterDestruction)
{
  auto s = std::make_shared<MsatSolver>();
  std::shared_ptr<msat_env> env = s->get_msat_env();
  s.reset();
  EXPECT_EQ(solve_on(*env), MSAT_SAT);
}

}  // namespace

}  // namespace smt::tests
