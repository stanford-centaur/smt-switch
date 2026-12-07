/*!
 * \file z3-ownership.cpp
 * \brief Tests that the solver get_z3_solver() returns outlives what it came
 *        from
 * \author Áron Ricardo Perez-Lopez
 * \date 2026
 * \copyright See the LICENSE file in the top-level source directory.
 *
 * get_z3_solver() shares the Z3 solver and its context with the caller, so a
 * pointer taken before reset() or before the solver is destroyed still works
 * afterwards.
 */
#include <gtest/gtest.h>
#include <z3++.h>

#include <memory>
#include <string>

#include "smt-switch/z3_solver.h"

namespace smt::tests {

namespace {

// asserts x = 3 for a fresh 4-bit x on s and solves
z3::check_result solve_on(z3::solver & s)
{
  z3::expr x = s.ctx().bv_const("x", 4);
  s.add(x == s.ctx().bv_val(3, 4));
  return s.check();
}

TEST(Z3Ownership, UsableAfterReset)
{
  auto s = std::make_shared<Z3Solver>();
  std::shared_ptr<z3::solver> z3_solver = s->get_z3_solver();
  s->reset();
  EXPECT_NE(s->get_z3_solver(), z3_solver);
  EXPECT_EQ(solve_on(*z3_solver), z3::sat);
}

TEST(Z3Ownership, UsableAfterDestruction)
{
  auto s = std::make_shared<Z3Solver>();
  std::shared_ptr<z3::solver> z3_solver = s->get_z3_solver();
  s.reset();
  EXPECT_EQ(solve_on(*z3_solver), z3::sat);
}

}  // namespace

}  // namespace smt::tests
