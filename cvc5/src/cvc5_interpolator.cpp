/*!
 * \file cvc5_interpolator.cpp
 * \brief cvc5 implementation of AbsSmtInterpolator
 * \author Áron Ricardo Perez-Lopez
 * \date 2026
 * \copyright See the LICENSE file in the top-level source directory.
 */
#include "smt-switch/cvc5_interpolator.h"

#include <cvc5/cvc5.h>

#include <memory>
#include <string>

#include "smt-switch/cvc5_solver.h"
#include "smt-switch/cvc5_term.h"
#include "smt-switch/exceptions.h"
#include "smt-switch/ops.h"
#include "smt-switch/result.h"
#include "smt-switch/solver_enums.h"
#include "smt-switch/solver_utils.h"
#include "smt-switch/term.h"

namespace smt {

Cvc5Interpolator::Cvc5Interpolator()
    : AbsSmtInterpolator(interpolators::CVC5),
      solver(std::make_unique<cvc5::Solver>(*tm))
{
  Cvc5Solver::set_default_options(*solver);
  initialize();
}

void Cvc5Interpolator::set_logic(const std::string logic)
{
  Cvc5Solver::set_cvc5_logic(*solver, logic);
}

void Cvc5Interpolator::initialize()
{
  // set_opt refuses produce-interpolants, so this is the only place it is set
  Cvc5Solver::set_cvc5_option(*solver, "produce-interpolants", "true");
  // each query is asked between a push and a pop, which need it
  Cvc5Solver::set_cvc5_option(*solver, "incremental", "true");
}

// incremental never gets here, so cvc5's own option stays on
void Cvc5Interpolator::do_set_opt(const std::string & option,
                                  const std::string & value)
{
  if (option == "produce-interpolants")
  {
    throw IncorrectUsageException(
        "The cvc5 interpolator does not allow the option " + option);
  }
  Cvc5Solver::set_cvc5_option(*solver, option, value);
}

void Cvc5Interpolator::reset_backend()
{
  solver.reset();
  reset_terms();
  solver = std::make_unique<cvc5::Solver>(*tm);
  Cvc5Solver::set_default_options(*solver);
}

void Cvc5Interpolator::reset_backend_assertions()
try
{
  solver->resetAssertions();
}
catch (cvc5::CVC5ApiException & e)
{
  rethrow_cvc5_error(e);
}

// cvc5 interpolates between its assertions and a given formula, so A is
// asserted and the interpolant asked for not B. cvc5 synthesizes the
// interpolant. It finds none both when A and B are satisfiable and when its
// search gives up. On a satisfiable query, the search may also run on without
// end, so A and B are checked first.
Result Cvc5Interpolator::compute_interpolant(const Term & A,
                                             const Term & B,
                                             Term & out_I) const
{
  cvc5::Term notB =
      std::static_pointer_cast<Cvc5Term>(make_term(Op::Not, B))->term;
  Result r;
  cvc5::Term I;
  solver->push();
  try
  {
    solver->assertFormula(backend::pointer_cast<Cvc5Term>(A)->term);
    r = Cvc5Solver::to_result(
        solver->checkSatAssuming(backend::pointer_cast<Cvc5Term>(B)->term));
    // an interpolant proves unsat, so one is still worth asking for when
    // the check answers unknown
    if (!r.is_sat())
    {
      I = solver->getInterpolant(notB);
    }
  }
  catch (cvc5::CVC5ApiException & e)
  {
    solver->pop();
    throw SolverException(e.what());
  }
  catch (...)
  {
    solver->pop();
    throw;
  }
  solver->pop();
  if (r.is_sat())
  {
    return Result::sat();
  }
  if (I.isNull())
  {
    std::string explanation = "cvc5 found no interpolant";
    if (r.is_unknown())
    {
      explanation +=
          ", and the satisfiability check of A and B answered unknown: "
          + r.get_explanation();
    }
    return Result::unknown(explanation);
  }
  out_I = std::make_shared<Cvc5Term>(I);
  return Result::unsat();
}

Result Cvc5Interpolator::compute_seq_interpolants(const TermVec & formulae,
                                                  TermVec & out_I) const
{
  return sequence_from_interpolants(formulae, out_I);
}

}  // namespace smt
