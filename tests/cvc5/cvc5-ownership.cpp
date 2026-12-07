/*!
 * \file cvc5-ownership.cpp
 * \brief Tests that what get_cvc5_solver() and get_term_manager() return
 *        outlives what it came from
 * \author Áron Ricardo Perez-Lopez
 * \date 2026
 * \copyright See the LICENSE file in the top-level source directory.
 *
 * get_cvc5_solver() and get_term_manager() share the cvc5 solver and term
 * manager with the caller, so pointers taken before reset() or before the
 * solver is destroyed still work afterwards.
 */
#include <cvc5/cvc5.h>
#include <gtest/gtest.h>

#include <memory>
#include <string>
#include <vector>

#include "smt-switch/cvc5_solver.h"

namespace smt::tests {

namespace {

// asserts x = 3 for a fresh 4-bit x on s, whose terms tm makes, and solves
cvc5::Result solve_on(cvc5::TermManager & tm, cvc5::Solver & s)
{
  cvc5::Sort bv = tm.mkBitVectorSort(4);
  cvc5::Term x = tm.mkConst(bv, "x");
  s.assertFormula(tm.mkTerm(cvc5::Kind::EQUAL, { x, tm.mkBitVector(4, 3) }));
  return s.checkSat();
}

TEST(Cvc5Ownership, UsableAfterReset)
{
  auto s = std::make_shared<Cvc5Solver>();
  std::shared_ptr<cvc5::TermManager> tm = s->get_term_manager();
  std::shared_ptr<cvc5::Solver> cvc5_solver = s->get_cvc5_solver();
  s->reset();
  EXPECT_NE(s->get_cvc5_solver(), cvc5_solver);
  EXPECT_TRUE(solve_on(*tm, *cvc5_solver).isSat());
}

TEST(Cvc5Ownership, UsableAfterDestruction)
{
  auto s = std::make_shared<Cvc5Solver>();
  std::shared_ptr<cvc5::TermManager> tm = s->get_term_manager();
  std::shared_ptr<cvc5::Solver> cvc5_solver = s->get_cvc5_solver();
  s.reset();
  EXPECT_TRUE(solve_on(*tm, *cvc5_solver).isSat());
}

}  // namespace

}  // namespace smt::tests
