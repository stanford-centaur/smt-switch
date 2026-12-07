/*!
 * \file cvc5_solver.cpp
 * \brief cvc5 implementation of AbsSmtSolver
 * \author Makai Mann
 * \author Áron Ricardo Perez-Lopez
 * \date 2019
 * \copyright See the LICENSE file in the top-level source directory.
 */
#include "smt-switch/cvc5_solver.h"

#include <chrono>
#include <cstdint>
#include <exception>
#include <fstream>
#include <memory>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

#include "smt-switch/cvc5_term.h"
#include "smt-switch/exceptions.h"
#include "smt-switch/option_utils.h"
#include "smt-switch/result.h"
#include "smt-switch/solver_enums.h"
#include "smt-switch/solver_utils.h"
#include "smt-switch/term.h"
#include "smt-switch/text_utils.h"

namespace smt {

/* Cvc5Solver implementation */

struct Cvc5Solver::Instance
{
  explicit Instance(const std::shared_ptr<cvc5::TermManager> & term_manager)
      : tm(term_manager), solver(*tm)
  {
    set_default_options(solver);
  }

  // solver uses tm, so tm is declared first and outlives it
  std::shared_ptr<cvc5::TermManager> tm;
  cvc5::Solver solver;
};

Cvc5Solver::Cvc5Solver()
    : AbsSmtSolver(solvers::CVC5), instance(std::make_shared<Instance>(tm))
{
}

void Cvc5Solver::set_opt(const std::string & option, const std::string & value)
{
  set_cvc5_option(instance->solver, option, value);
}

void Cvc5Solver::set_logic(const std::string & logic)
{
  set_cvc5_logic(instance->solver, logic);
}

void Cvc5Solver::set_default_options(cvc5::Solver & solver)
{
  solver.setOption("lang", "smt2");
  solver.setOption("bv-print-consts-as-indexed-symbols", "true");
  solver.setOption("arrays-exp", "true");
}

void Cvc5Solver::set_cvc5_option(cvc5::Solver & solver,
                                 const std::string & option,
                                 const std::string & value)
{
  std::string cvc5option = option;
  std::string cvc5value = value;
  if (option == "time-limit")
  {
    cvc5option = "tlimit-per";
    cvc5value =
        std::to_string(std::chrono::duration_cast<std::chrono::milliseconds>(
                           backend::options::to_time_limit(value))
                           .count());
  }

  try
  {
    solver.setOption(cvc5option, cvc5value);
  }
  catch (cvc5::CVC5ApiUnsupportedException &)
  {
    throw NotImplementedException("cvc5 does not support the option " + option);
  }
  catch (cvc5::CVC5ApiException & e)
  {
    // a value cvc5 does not allow, or an option it no longer accepts
    throw IncorrectUsageException(e.what());
  }
}

void Cvc5Solver::set_cvc5_logic(cvc5::Solver & solver,
                                const std::string & logic)
{
  // cvc5 reads an empty name, or a prefix such as QF_ with no theory after
  // it, as propositional logic, which no logic name means. Its other names
  // beyond SMT-LIB's, such as HORN, are its own extensions.
  if (logic.empty() || logic.back() == '_')
  {
    throw IncorrectUsageException(logic + " is not a logic");
  }
  // cvc5 refuses an unknown logic, a second one and one after the first
  // assertion, check or push
  try
  {
    solver.setLogic(logic);
  }
  catch (cvc5::CVC5ApiException & e)
  {
    // All three are the same exception, but a fresh solver can refuse only
    // the logic itself.
    cvc5::Solver fresh(solver.getTermManager());
    try
    {
      fresh.setLogic(logic);
    }
    catch (cvc5::CVC5ApiException &)
    {
      if (!smtlib::is_logic(logic))
      {
        throw IncorrectUsageException(logic + " is not a logic");
      }
      // A cvc5 without QF_EIA still solves the ** Pow is under QF_NIA, as far
      // as it can.
      if (logic == "QF_EIA")
      {
        set_cvc5_logic(solver, "QF_NIA");
        return;
      }
      throw NotImplementedException("cvc5 does not support the logic " + logic);
    }
    throw IncorrectUsageException(e.what());
  }
}

Result Cvc5Solver::to_result(const cvc5::Result & r)
{
  if (r.isUnsat())
  {
    return Result::unsat();
  }
  else if (r.isSat())
  {
    return Result::sat();
  }
  else if (r.isUnknown())
  {
    std::stringstream ss;
    ss << r.getUnknownExplanation();
    return Result::unknown(ss.str());
  }
  else
  {
    throw InternalException(
        "cvc5 gave a result that is not sat, unsat or unknown");
  }
}

void Cvc5Solver::do_assert(const Term & t)
try
{
  std::shared_ptr<Cvc5Term> cterm = backend::pointer_cast<Cvc5Term>(t);
  instance->solver.assertFormula(cterm->term);
}
catch (cvc5::CVC5ApiException & e)
{
  rethrow_cvc5_error(e);
}

Result Cvc5Solver::check_sat()
try
{
  return to_result(instance->solver.checkSat());
}
catch (cvc5::CVC5ApiException & e)
{
  rethrow_cvc5_error(e);
}

Result Cvc5Solver::do_check_sat_assuming(const TermVec & assumptions)
try
{
  std::vector<cvc5::Term> cvc5assumps;
  cvc5assumps.reserve(assumptions.size());
  for (const Term & a : assumptions)
  {
    cvc5assumps.push_back(backend::pointer_cast<Cvc5Term>(a)->term);
  }

  return to_result(instance->solver.checkSatAssuming(cvc5assumps));
}
catch (cvc5::CVC5ApiException & e)
{
  rethrow_cvc5_error(e);
}

void Cvc5Solver::do_push(std::uint64_t num)
try
{
  instance->solver.push(backend::narrow_levels(num));
}
catch (cvc5::CVC5ApiException & e)
{
  rethrow_cvc5_error(e);
}

void Cvc5Solver::do_pop(std::uint64_t num)
try
{
  instance->solver.pop(backend::narrow_levels(num));
}
catch (cvc5::CVC5ApiException & e)
{
  rethrow_cvc5_error(e);
}

Term Cvc5Solver::get_value(const Term & t) const
try
{
  std::shared_ptr<Cvc5Term> cterm = backend::pointer_cast<Cvc5Term>(t);
  return std::make_shared<Cvc5Term>(instance->solver.getValue(cterm->term));
}
catch (cvc5::CVC5ApiException & e)
{
  rethrow_cvc5_error(e);
}

UnorderedTermMap Cvc5Solver::get_array_values(const Term & arr,
                                              Term & out_const_base) const
try
{
  out_const_base = nullptr;
  cvc5::Term carr = backend::pointer_cast<Cvc5Term>(arr)->term;
  // get the array value
  // cvc5 returns a sequence of stores
  carr = instance->solver.getValue(carr);

  std::vector<std::pair<Term, Term>> stores;
  while (carr.hasOp() && carr.getKind() == cvc5::Kind::STORE)
  {
    stores.push_back(
        { Term(new Cvc5Term(carr[1])), Term(new Cvc5Term(carr[2])) });
    carr = carr[0];
  }

  if (carr.getKind() == cvc5::Kind::CONST_ARRAY)
  {
    out_const_base = Term(new Cvc5Term(carr.getConstArrayBase()));
  }

  return store_chain_values(stores);
}
catch (cvc5::CVC5ApiException & e)
{
  rethrow_cvc5_error(e);
}

void Cvc5Solver::get_unsat_assumptions(UnorderedTermSet & out) const
{
  Term f;
  try
  {
    for (auto cterm : instance->solver.getUnsatAssumptions())
    {
      out.insert(std::make_shared<Cvc5Term>(cterm));
    }
  }
  catch (const cvc5::CVC5ApiException & e)
  {
    rethrow_cvc5_error(e);
  }
  // this function seems to return a different exception type
  catch (std::exception & e)
  {
    throw SolverException(e.what());
  }
}

void Cvc5Solver::do_reset()
{
  // cvc5 has no public reset, so start again with a new term manager and
  // solver. Each cvc5 term and sort holds a shared pointer to the node
  // manager that stores it, so terms still held from before stay valid after
  // the old term manager is destroyed, but the new solver refuses them.
  reset_terms();
  instance = std::make_shared<Instance>(tm);
}

void Cvc5Solver::do_reset_assertions()
try
{
  instance->solver.resetAssertions();
}
catch (cvc5::CVC5ApiException & e)
{
  rethrow_cvc5_error(e);
}

void Cvc5Solver::dump_smt2(std::string filename) const
{
  TermVec assertions;
  for (const cvc5::Term & a : instance->solver.getAssertions())
  {
    assertions.push_back(std::make_shared<Cvc5Term>(a));
  }
  std::ofstream out(filename);
  if (!out)
  {
    throw SystemException("Cannot open " + filename + " for writing");
  }
  smtlib::benchmark(
      out,
      instance->solver.isLogicSet() ? instance->solver.getLogic() : "ALL",
      assertions);
  out.close();
  if (!out)
  {
    throw SystemException("Cannot write " + filename);
  }
}

std::shared_ptr<cvc5::Solver> Cvc5Solver::get_cvc5_solver()
{
  return std::shared_ptr<cvc5::Solver>(instance, &instance->solver);
}

/* end Cvc5Solver implementation */

}  // namespace smt
