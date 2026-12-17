/*!
 * \file solver_test.cpp
 * \brief A test fixture over one solver configuration that checks what terms
 *        mean
 * \author Áron Ricardo Perez-Lopez
 * \date 2026
 * \copyright See the LICENSE file in the top-level source directory.
 */
#include "solver_test.h"

#include <string>

#include "smt-switch/ops.h"
#include "smt-switch/result.h"
#include "smt-switch/solver.h"

namespace smt::tests {

void SolverTest::SetUp() { s = create_solver(GetParam()); }

void SolverTest::enable_incremental()
{
  s->set_opt("incremental", "true");
  incremental = true;
}

testing::AssertionResult SolverTest::valid(const Term & formula)
{
  if (incremental)
  {
    s->push();
  }
  else if (checked)
  {
    return testing::AssertionFailure()
           << "a second check needs enable_incremental";
  }
  checked = true;
  s->assert_formula(s->make_term(Op::Not, formula));
  const Result r = s->check_sat();
  if (incremental)
  {
    s->pop();
  }
  if (r.is_unsat())
  {
    return testing::AssertionSuccess();
  }
  return testing::AssertionFailure() << formula << " can be false";
}

testing::AssertionResult SolverTest::equivalent(const Term & a, const Term & b)
{
  // Not and Equal rather than Distinct, so that Distinct can be checked
  return valid(s->make_term(Op::Equal, a, b));
}

}  // namespace smt::tests
