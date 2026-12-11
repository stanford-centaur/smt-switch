/*!
 * \file msat_interpolator.cpp
 * \brief MathSAT implementation of AbsSmtInterpolator
 * \author Áron Ricardo Perez-Lopez
 * \date 2026
 * \copyright See the LICENSE file in the top-level source directory.
 */
#include "smt-switch/msat_interpolator.h"

#include <mathsat.h>

#include <chrono>
#include <cstddef>
#include <format>
#include <memory>
#include <string>
#include <vector>

#include "smt-switch/exceptions.h"
#include "smt-switch/msat_env.h"
#include "smt-switch/msat_term.h"
#include "smt-switch/option_utils.h"
#include "smt-switch/result.h"
#include "smt-switch/solver_enums.h"

namespace smt {

namespace {

/** text, followed by error if there is one */
std::string with_error(const std::string & text, const std::string & error)
{
  return error.empty() ? text : std::format("{}: {}", text, error);
}

// After MathSAT refuses a push or pop, the assertions kept for reuse no
// longer match its backtrack points, so the next query starts afresh.
[[noreturn]] void throw_and_forget_query(const std::string & what,
                                         msat_env env,
                                         TermVec & assertions,
                                         std::vector<int> & groups)
{
  std::string error = msat_last_error_message(env);
  msat_reset_env(env);
  assertions.clear();
  groups.clear();
  throw SolverException(with_error("MathSAT refused to " + what, error));
}

}  // namespace

MsatInterpolator::MsatInterpolator() : AbsSmtInterpolator(interpolators::MSAT)
{
  initialize();
}

void MsatInterpolator::set_logic(const std::string & logic)
{
  env_wrapper_.set_logic(logic);
}

void MsatInterpolator::initialize()
{
  // without interpolation there are no interpolants, and the eager BV
  // solver produces no proofs
  set_msat_option("interpolation", "true");
  set_msat_option("theory.bv.eager", "false");
  // only a preference, which a caller's own set_opt replaces
  set_msat_option("theory.bv.bit_blast_mode", "0");
  // TODO: decide if we should add this
  // set_msat_option("theory.eq_propagation", "false");
}

void MsatInterpolator::do_set_opt(const std::string & option,
                                  const std::string & value)
{
  // The constructor sets these, and the interpolator cannot do without them.
  if (option == "produce-interpolants" || option == "interpolation"
      || option == "theory.bv.eager")
  {
    throw IncorrectUsageException(
        "The MathSAT interpolator does not allow the option " + option);
  }
  if (option == "time-limit")
  {
    time_limit = backend::options::to_time_limit(value);
    return;
  }
  set_msat_option(option, value);
}

void MsatInterpolator::do_reset()
{
  // first, as these terms belong to the environment the reset destroys
  last_itp_query_assertions_.clear();
  itp_grps_.clear();
  reset_terms();
  time_limit = {};
}

void MsatInterpolator::do_reset_assertions()
{
  last_itp_query_assertions_.clear();
  itp_grps_.clear();
  // with no environment yet, nothing is asserted
  if (is_initialized())
  {
    msat_reset_env(env_wrapper_.env()->get());
  }
}

// delegate the interpolation procedure to `compute_seq_interpolants`
Result MsatInterpolator::compute_interpolant(const Term & A,
                                             const Term & B,
                                             Term & out_I) const
{
  return interpolant_from_sequence(A, B, out_I);
}

// Compute interpolation sequence with incremental solving.
// The function tries to reuse as many previously-asserted formulas as possible.
// To achieve this, an assertion stack is maintained, where each assertion
// is associated with a context level (backtrack point in MathSAT) and an
// interpolation group.
//
// Before SMT solving, the function scans the assertion stack and the current
// input formulae in order, checking if they match at each position.
// Specifically, the i-th element on the assertion stack must match the i-th
// element in the input formulae. If they match, the assertion can be reused;
// otherwise, the function backtracks the solver to the point where the match
// ends and asserts the remaining formulas from that point onward.
//
// The following invariant should hold before and after the call:
// `#backtrack-points == last_itp_query_assertions_.size() == itp_grps_.size()`
Result MsatInterpolator::compute_seq_interpolants(const TermVec & formulae,
                                                  TermVec & out_I) const
{
  const std::shared_ptr<MsatEnv> & env = env_wrapper_.env();

  // unwrapped before anything changes, so a refused formula leaves the
  // assertion stack as it was
  std::vector<msat_term> mformulae;
  mformulae.reserve(formulae.size());
  for (const Term & f : formulae)
  {
    mformulae.push_back(get_msat_term(f)->term);
  }

  // count how many assertions can be reused, unless reuse is off
  std::size_t num_reused = 0;
  while (incremental_mode && num_reused < last_itp_query_assertions_.size()
         && num_reused < formulae.size()
         && last_itp_query_assertions_.at(num_reused)
                == formulae.at(num_reused))
  {
    ++num_reused;
  }

  // pop formulas that cannot be reused
  if (num_reused == 0)
  {
    // no reusable formulas, simply reset
    msat_reset_env(env->get());
  }
  else
  {
    for (std::size_t i = num_reused; i < last_itp_query_assertions_.size(); ++i)
    {
      if (msat_pop_backtrack_point(env->get()))
      {
        throw_and_forget_query(
            "pop", env->get(), last_itp_query_assertions_, itp_grps_);
      }
    }
  }

  // update the interpolation groups and assertions
  itp_grps_.resize(num_reused);
  itp_grps_.reserve(formulae.size());
  last_itp_query_assertions_.resize(num_reused);
  last_itp_query_assertions_.reserve(formulae.size());

  // add new assertions from formulas
  for (std::size_t k = num_reused; k < formulae.size(); ++k)
  {
    // Add a new interpolation group and a new backtrack point
    // then push the formula.
    int grp = msat_create_itp_group(env->get());
    msat_set_itp_group(env->get(), grp);
    if (msat_push_backtrack_point(env->get()))
    {
      throw_and_forget_query(
          "push", env->get(), last_itp_query_assertions_, itp_grps_);
    }
    msat_assert_formula(env->get(), mformulae.at(k));
    itp_grps_.push_back(grp);
    last_itp_query_assertions_.push_back(formulae.at(k));
  }

  // solve query and get interpolants
  bool timed_out = false;
  msat_result msat_res = env->solve({}, time_limit, timed_out);

  if (msat_res == MSAT_SAT)
  {
    return Result::sat();
  }
  else if (msat_res == MSAT_UNKNOWN)
  {
    if (timed_out)
    {
      return Result::unknown("Time limit reached.");
    }
    return Result::unknown(with_error("Interpolation failure",
                                      msat_last_error_message(env->get())));
  }

  std::string failure;
  for (std::size_t i = 1; i < itp_grps_.size(); ++i)
  {
    msat_term mI = msat_get_interpolant(env->get(), itp_grps_.data(), i);
    if (MSAT_ERROR_TERM(mI))
    {
      // add a null term -- see solver.h documentation for this function
      Term nullterm;
      out_I.push_back(nullterm);
      // MathSAT reports the error behind an error term, and the first
      // failure's report explains the result
      if (failure.empty())
      {
        failure = with_error(
            "Had at least one interpolation failure in "
            "get_sequence_interpolants",
            msat_last_error_message(env->get()));
      }
    }
    else
    {
      out_I.push_back(std::make_shared<MsatTerm>(env, mI));
    }
  }

  return failure.empty() ? Result::unsat() : Result::unknown(failure);
}

}  // namespace smt
