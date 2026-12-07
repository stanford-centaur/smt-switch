/*!
 * \file bitwuzla_solver.cpp
 * \brief Bitwuzla implementation of AbsSmtSolver
 * \author Makai Mann
 * \author Samantha Archer
 * \author Po-Chun Chien
 * \date 2021
 * \copyright See the LICENSE file in the top-level source directory.
 */
#include "smt-switch/bitwuzla_solver.h"

#include <bitwuzla/cpp/bitwuzla.h>

#include <chrono>
#include <cstdint>
#include <exception>
#include <fstream>
#include <memory>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "smt-switch/bitwuzla_term.h"
#include "smt-switch/bitwuzla_term_manager.h"
#include "smt-switch/exceptions.h"
#include "smt-switch/option_utils.h"
#include "smt-switch/result.h"
#include "smt-switch/solver_enums.h"
#include "smt-switch/solver_utils.h"
#include "smt-switch/text_utils.h"

namespace smt {

struct BzlaSolver::Instance
{
  Instance(const std::shared_ptr<BzlaTermManager> & term_manager,
           const bitwuzla::Options & bzla_options)
      : tm(term_manager), bzla(*tm, bzla_options)
  {
  }

  // bzla uses tm, so tm is declared first and outlives it
  std::shared_ptr<BzlaTermManager> tm;
  bitwuzla::Bitwuzla bzla;
};

BzlaSolver::BzlaSolver() : AbsSmtSolver(solvers::BZLA) {}

std::shared_ptr<bitwuzla::Bitwuzla> BzlaSolver::get_bitwuzla()
{
  if (!instance)
  {
    instance = std::make_shared<Instance>(tm, options);
  }
  return std::shared_ptr<bitwuzla::Bitwuzla>(instance, &instance->bzla);
}

bool BzlaSolver::is_initialized() const { return instance != nullptr; }

void BzlaSolver::set_opt(const std::string & option, const std::string & value)
{
  if (option == "incremental")
  {
    if (!backend::options::to_bool(option, value))
    {
      throw NotImplementedException("Bitwuzla cannot turn off " + option);
    }
    return;
  }
  if (is_initialized())
  {
    // the Bitwuzla instance took its options when it was created
    throw IncorrectUsageException(
        "Options must be set before the solver is used");
  }
  set_bitwuzla_option(options, option, value);
}

void BzlaSolver::set_logic(const std::string & logic)
{
  check_logic(logic);
  logic_ = logic;
}

void BzlaSolver::set_bitwuzla_option(bitwuzla::Options & options,
                                     const std::string & option,
                                     const std::string & value)
{
  if (option == "time-limit")
  {
    // to_time_limit gives a nonnegative limit
    options.set(bitwuzla::Option::TIME_LIMIT_PER,
                static_cast<std::uint64_t>(
                    std::chrono::duration_cast<std::chrono::milliseconds>(
                        backend::options::to_time_limit(value))
                        .count()));
  }
  else if (!options.is_valid(option))
  {
    throw NotImplementedException("Bitwuzla does not support the option "
                                  + option);
  }
  else
  {
    // Bitwuzla also takes 1 and 0 for these, which SMT-LIB does not.
    std::string bzla_value = value;
    if (option == "produce-models" || option == "produce-unsat-assumptions")
    {
      bzla_value = backend::options::to_bool(option, value) ? "true" : "false";
    }
    try
    {
      // Bitwuzla checks a number against the option's range only when given
      // it as a number.
      bitwuzla::Option opt = options.option(option.c_str());
      if (options.is_numeric(opt))
      {
        options.set(opt, backend::options::to_nat(option, value));
      }
      else
      {
        options.set(option, bzla_value);
      }
    }
    catch (const bitwuzla::Exception & exception)
    {
      std::string detail = exception.what();
      // Bitwuzla's argument checks start with "invalid call to '<the
      // function>', ", which says nothing to the caller.
      const std::string call_prefix = "invalid call to '";
      std::string::size_type call_end = detail.find("', ");
      if (detail.compare(0, call_prefix.size(), call_prefix) == 0
          && call_end != std::string::npos)
      {
        detail.erase(0, call_end + 3);
      }
      throw IncorrectUsageException("Bitwuzla got a bad value for the option "
                                    + option + ": " + detail);
    }
  }
}

void BzlaSolver::check_logic(const std::string & logic)
{
  if (!smtlib::is_logic(logic))
  {
    throw IncorrectUsageException(logic + " is not an SMT-LIB logic");
  }
  // AX is refused by the bitwuzla binary, but this backend handles it
  // through uninterpreted sorts
  if (logic == "ALL" || logic == "AX" || logic == "QF_AX")
  {
    return;
  }
  // an optional QF_ followed by at least one of A, UF, BV and FPLRA or FP,
  // in that order, as the bitwuzla binary accepts
  std::string_view theories = logic;
  if (theories.substr(0, 3) == "QF_")
  {
    theories.remove_prefix(3);
  }
  std::string_view rest = theories;
  for (std::string_view theory : { "A", "UF", "BV" })
  {
    if (rest.substr(0, theory.size()) == theory)
    {
      rest.remove_prefix(theory.size());
    }
  }
  if (theories.empty() || !(rest.empty() || rest == "FP" || rest == "FPLRA"))
  {
    throw NotImplementedException("Bitwuzla does not support the logic "
                                  + logic);
  }
}

void BzlaSolver::do_assert(const Term & t)
try
{
  get_bitwuzla()->assert_formula(bzla_term(t));
}
catch (const bitwuzla::Exception & e)
{
  throw IncorrectUsageException(e.what());
}

Result BzlaSolver::check_sat()
{
  bitwuzla::Result r;
  try
  {
    r = get_bitwuzla()->check_sat();
  }
  // Bitwuzla raises its own exception for a call its API does not allow
  catch (const bitwuzla::Exception & e)
  {
    throw IncorrectUsageException(e.what());
  }
  catch (std::exception & e)
  {
    throw SolverException(e.what());
  }

  if (r == bitwuzla::Result::SAT)
  {
    return Result::sat();
  }
  else if (r == bitwuzla::Result::UNSAT)
  {
    return Result::unsat();
  }
  else
  {
    return Result::unknown();
  }
}

Result BzlaSolver::do_check_sat_assuming(const TermVec & assumptions)
{
  std::vector<bitwuzla::Term> bzla_assumptions;
  bzla_assumptions.reserve(assumptions.size());
  for (const Term & a : assumptions)
  {
    bzla_assumptions.push_back(bzla_term(a));
  }

  bitwuzla::Result res;
  try
  {
    res = get_bitwuzla()->check_sat(bzla_assumptions);
  }
  catch (const bitwuzla::Exception & e)
  {
    throw IncorrectUsageException(e.what());
  }
  catch (std::exception & e)
  {
    throw SolverException(e.what());
  }

  if (res == bitwuzla::Result::SAT)
  {
    return Result::sat();
  }
  else if (res == bitwuzla::Result::UNSAT)
  {
    return Result::unsat();
  }
  else
  {
    return Result::unknown();
  }
}

void BzlaSolver::do_push(std::uint64_t num)
try
{
  get_bitwuzla()->push(backend::narrow_levels(num));
}
catch (const bitwuzla::Exception & e)
{
  throw IncorrectUsageException(e.what());
}

void BzlaSolver::do_pop(std::uint64_t num)
try
{
  get_bitwuzla()->pop(backend::narrow_levels(num));
}
catch (const bitwuzla::Exception & e)
{
  throw IncorrectUsageException(e.what());
}

Term BzlaSolver::get_value(const Term & t) const
try
{
  if (!instance)
  {
    throw IncorrectUsageException("Bitwuzla has no model before a check_sat");
  }
  return std::make_shared<BzlaTerm>(tm, instance->bzla.get_value(bzla_term(t)));
}
catch (const bitwuzla::Exception & e)
{
  throw IncorrectUsageException(e.what());
}

UnorderedTermMap BzlaSolver::get_array_values(const Term & arr,
                                              Term & out_const_base) const
try
{
  out_const_base = nullptr;
  if (!instance)
  {
    throw IncorrectUsageException("Bitwuzla has no model before a check_sat");
  }
  // Bitwuzla gives an array model as a chain of stores over a constant
  // base, outermost store first.
  bitwuzla::Term bval = instance->bzla.get_value(bzla_term(arr));

  std::vector<std::pair<Term, Term>> stores;
  while (bval.kind() == bitwuzla::Kind::ARRAY_STORE)
  {
    std::vector<bitwuzla::Term> children = bval.children();
    stores.push_back({ std::make_shared<BzlaTerm>(tm, children[1]),
                       std::make_shared<BzlaTerm>(tm, children[2]) });
    bval = children[0];
  }

  if (bval.kind() != bitwuzla::Kind::CONST_ARRAY)
  {
    // Nothing else is expected under the stores. Say which head turned up
    // rather than return a map that quietly omits it.
    throw NotImplementedException("Bitwuzla gave an array model headed by "
                                  + bval.str()
                                  + ", which has no constant base");
  }
  out_const_base = std::make_shared<BzlaTerm>(tm, bval.children()[0]);

  return store_chain_values(stores);
}
catch (const bitwuzla::Exception & e)
{
  throw IncorrectUsageException(e.what());
}

void BzlaSolver::get_unsat_assumptions(UnorderedTermSet & out) const
{
  if (!instance)
  {
    throw IncorrectUsageException(
        "Bitwuzla has no unsat assumptions before a check_sat_assuming");
  }
  std::vector<bitwuzla::Term> bcore;
  try
  {
    bcore = instance->bzla.get_unsat_assumptions();
  }
  catch (const bitwuzla::Exception & e)
  {
    throw IncorrectUsageException(e.what());
  }
  catch (std::exception & e)
  {
    throw SolverException(e.what());
  }
  for (auto && elt : bcore)
  {
    out.insert(std::make_shared<BzlaTerm>(tm, elt));
  }
}

void BzlaSolver::do_reset()
{
  instance.reset();
  options = {};
  logic_ = "ALL";
  reset_terms();
  // get_bitwuzla() creates the instance on first use, so options can be
  // set again until then, as after construction
}

void BzlaSolver::do_reset_assertions()
{
  instance = std::make_shared<Instance>(tm, options);
}

void BzlaSolver::dump_smt2(std::string filename) const
{
  // Bitwuzla's print_formula declares no uninterpreted sort
  TermVec assertions;
  if (instance)
  {
    for (const bitwuzla::Term & a : instance->bzla.get_assertions())
    {
      assertions.push_back(std::make_shared<BzlaTerm>(tm, a));
    }
  }
  std::ofstream out(filename);
  if (!out)
  {
    throw SystemException("Cannot open " + filename + " for writing");
  }
  smtlib::benchmark(out, logic_, assertions);
  out.close();
  if (!out)
  {
    throw SystemException("Cannot write " + filename);
  }
}

}  // namespace smt
