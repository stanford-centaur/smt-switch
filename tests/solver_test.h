/*!
 * \file solver_test.h
 * \brief A test fixture over one solver configuration that checks what terms
 *        mean
 * \author Áron Ricardo Perez-Lopez
 * \date 2026
 * \copyright See the LICENSE file in the top-level source directory.
 */
#ifndef SMT_SWITCH_SOLVER_TEST_H
#define SMT_SWITCH_SOLVER_TEST_H

#include <gtest/gtest.h>

#include "available_solvers.h"
#include "smt-switch/smt_defs.h"

namespace smt::tests {

/** A test over a fresh solver of its configuration */
class SolverTest : public testing::Test,
                   public testing::WithParamInterface<SolverConfiguration>
{
 protected:
  void SetUp() override;

  /** Makes the solver incremental, so that valid and equivalent leave its
   *  assertions as they were
   */
  void enable_incremental();

  /** Checks that formula holds in every model. Without enable_incremental,
   *  the negation stays asserted, so a second check fails.
   */
  testing::AssertionResult valid(const Term & formula);

  /** Checks that a and b are equal in every model, as valid does */
  testing::AssertionResult equivalent(const Term & a, const Term & b);

  SmtSolver s;

 private:
  bool incremental = false;
  bool checked = false;
};

}  // namespace smt::tests

#endif  // SMT_SWITCH_SOLVER_TEST_H
