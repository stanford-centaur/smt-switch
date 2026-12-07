/*!
 * \file msat_solver.cpp
 * \brief MathSAT implementation of AbsSmtSolver
 * \author Makai Mann
 * \date 2019
 * \copyright See the LICENSE file in the top-level source directory.
 */
#include "smt-switch/msat_solver.h"

#include <mathsat.h>

#include <algorithm>
#include <chrono>
#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <memory>
#include <string>
#include <vector>

#include "smt-switch/exceptions.h"
#include "smt-switch/msat_env.h"
#include "smt-switch/msat_term.h"
#include "smt-switch/name_utils.h"
#include "smt-switch/option_utils.h"
#include "smt-switch/result.h"
#include "smt-switch/solver_enums.h"
#include "smt-switch/sort.h"
#include "smt-switch/term.h"

namespace smt {

// MsatSolver implementation

MsatSolver::MsatSolver() : AbsSmtSolver(solvers::MSAT) {}

void MsatSolver::set_opt(const std::string option, const std::string value)
{
  // Note: mathsat needs options to be set on a configuration before creating an
  // environment. To handle this we lazily create the environment when needed
  // Correct usage will call set_logic / set_opt before any other calls

  // TODO although the current interface more like smt-lib, we should consider
  // passing the logic and options to the solver up front (on creation)
  // might make more sense for the API

  if (option == "time-limit")
  {
    time_limit = backend::options::to_time_limit(value);
    return;
  }
  set_msat_option(option, value);
}

void MsatSolver::set_logic(const std::string logic_name)
{
  env_wrapper_.set_logic(logic_name);
}

void MsatSolver::do_assert(const Term & t)
{
  const std::shared_ptr<MsatEnv> & env = env_wrapper_.get_env();
  std::shared_ptr<MsatTerm> mterm = get_msat_term(t);
  if (msat_assert_formula(env->get(), mterm->term))
  {
    std::string msg("Can't assert the term ");
    msg += t->to_string();
    throw IncorrectUsageException(msg);
  }

  if (!msat_num_backtrack_points(env->get()))
  {
    // keep track of base-level assertions
    base_assertions_.push_back(mterm->term);
  }
  last_unsat = false;
}

Result MsatSolver::check_sat()
{
  const std::shared_ptr<MsatEnv> & env = env_wrapper_.get_env();
  last_query_assuming = false;
  clear_assumption_clauses();
  bool timed_out = false;
  msat_result mres = solve({}, timed_out);

  if (mres == MSAT_SAT)
  {
    return Result::sat();
  }
  else if (mres == MSAT_UNSAT)
  {
    return Result::unsat();
  }
  else if (timed_out)
  {
    return Result::unknown("Time limit reached.");
  }
  else
  {
    // MathSAT sets a message for every unknown result, terminations
    // included, and keeps it until the next error replaces it
    const std::string error = msat_last_error_message(env->get());
    return error.empty() ? Result::unknown() : Result::unknown(error);
  }
}

Result MsatSolver::do_check_sat_assuming(const TermVec & assumptions)
{
  const std::shared_ptr<MsatEnv> & env = env_wrapper_.get_env();
  // unwrapped before anything changes, so a refused assumption leaves
  // no label clause behind
  std::vector<msat_term> massumptions;
  massumptions.reserve(assumptions.size());
  for (const Term & a : assumptions)
  {
    massumptions.push_back(get_msat_term(a)->term);
  }

  // a check without assumptions is a plain check
  last_query_assuming = !assumptions.empty();
  clear_assumption_clauses();

  msat_term lbl;
  assumption_map_.clear();
  std::vector<msat_term> lbls;
  lbls.reserve(assumptions.size());
  for (msat_term ma : massumptions)
  {
    lbl = label(ma);
    msat_assert_formula(
        env->get(),
        msat_make_or(env->get(), msat_make_not(env->get(), lbl), ma));
    num_assump_clauses_++;
    assumption_map_[msat_term_id(lbl)] = ma;
    lbls.push_back(lbl);
  }

  bool timed_out = false;
  msat_result mres = solve(lbls, timed_out);

  if (mres == MSAT_SAT)
  {
    return Result::sat();
  }
  else if (mres == MSAT_UNSAT)
  {
    return Result::unsat();
  }
  else if (timed_out)
  {
    return Result::unknown("Time limit reached.");
  }
  else
  {
    const std::string error = msat_last_error_message(env->get());
    return error.empty() ? Result::unknown() : Result::unknown(error);
  }
}

void MsatSolver::do_push(std::uint64_t num)
{
  const std::shared_ptr<MsatEnv> & env = env_wrapper_.get_env();
  for (std::uint64_t i = 0; i < num; i++)
  {
    if (msat_push_backtrack_point(env->get()))
    {
      std::string error = msat_last_error_message(env->get());
      // undo the levels this call pushed before the refused one
      for (std::uint64_t j = 0; j < i; j++)
      {
        msat_pop_backtrack_point(env->get());
      }
      throw SolverException("MathSAT refused to push: " + error);
    }
  }
}

void MsatSolver::do_pop(std::uint64_t num)
{
  const std::shared_ptr<MsatEnv> & env = env_wrapper_.get_env();
  for (std::uint64_t i = 0; i < num; i++)
  {
    if (msat_pop_backtrack_point(env->get()))
    {
      throw SolverException(std::string("MathSAT refused to pop: ")
                            + msat_last_error_message(env->get()));
    }
  }
}

std::uint64_t MsatSolver::get_context_level() const
{
  // with no environment yet, there are no backtrack points
  if (!env_wrapper_.is_initialized())
  {
    return 0;
  }
  const std::shared_ptr<MsatEnv> & env = env_wrapper_.get_env();
  return msat_num_backtrack_points(env->get());
}

Term MsatSolver::get_value(const Term & t) const
{
  const std::shared_ptr<MsatEnv> & env = env_wrapper_.get_env();
  std::shared_ptr<MsatTerm> mterm = get_msat_term(t);
  msat_term val = msat_get_model_value(env->get(), mterm->term);

  if (MSAT_ERROR_TERM(val))
  {
    std::string msg("Can't get the value of ");
    msg += t->to_string();
    msg +=
        " unless the last check-sat was sat and the term contains only this "
        "solver's symbols";
    throw IncorrectUsageException(msg);
  }

  return std::make_shared<MsatTerm>(env, val);
}

UnorderedTermMap MsatSolver::get_array_values(const Term & arr,
                                              Term & out_const_base) const
{
  const std::shared_ptr<MsatEnv> & env = env_wrapper_.get_env();
  UnorderedTermMap assignments;
  out_const_base = nullptr;

  if (arr->get_sort()->get_kind() != SortKind::ARRAY)
  {
    throw IncorrectUsageException("Can't get the array values of "
                                  + arr->to_string()
                                  + ", which is not an array");
  }

  std::shared_ptr<MsatTerm> marr = get_msat_term(arr);
  msat_term mval = msat_get_model_value(env->get(), marr->term);

  if (MSAT_ERROR_TERM(mval))
  {
    std::string msg("Can't get the value of ");
    msg += arr->to_string();
    msg +=
        " unless the last check-sat was sat and the term contains only this "
        "solver's symbols";
    throw IncorrectUsageException(msg);
  }

  Term idx;
  Term val;
  while (msat_term_is_array_write(env->get(), mval))
  {
    idx = std::make_shared<MsatTerm>(env, msat_term_get_arg(mval, 1));
    val = std::make_shared<MsatTerm>(env, msat_term_get_arg(mval, 2));
    assignments[idx] = val;
    mval = msat_term_get_arg(mval, 0);
  }

  if (msat_term_is_array_const(env->get(), mval))
  {
    out_const_base =
        std::make_shared<MsatTerm>(env, msat_term_get_arg(mval, 0));
  }

  return assignments;
}

void MsatSolver::get_unsat_assumptions(UnorderedTermSet & out) const
{
  if (!env_wrapper_.is_initialized() || !last_unsat)
  {
    throw IncorrectUsageException(
        "MathSAT has no unsat assumptions unless the last check was unsat");
  }
  // a check without assumptions needed none of them
  if (!last_query_assuming)
  {
    return;
  }
  const std::shared_ptr<MsatEnv> & env = env_wrapper_.get_env();
  std::size_t core_size;
  std::unique_ptr<msat_term, decltype(&msat_free)> mcore(
      msat_get_unsat_assumptions(env->get(), &core_size), &msat_free);
  if (!mcore)
  {
    throw IncorrectUsageException(
        std::string("MathSAT gave no unsat assumptions: ")
        + msat_last_error_message(env->get()));
  }
  std::for_each_n(mcore.get(), core_size, [&](msat_term assumption) {
    if (MSAT_ERROR_TERM(assumption))
    {
      throw SolverException("MathSAT gave an error term in the unsat core");
    }
    out.insert(std::make_shared<MsatTerm>(
        env, assumption_map_.at(msat_term_id(assumption))));
  });
}

void MsatSolver::do_reset()
{
  // get_env() creates the environment on first use, so options can be set
  // again until then, as after construction
  reset_terms();
  base_assertions_.clear();
  time_limit = {};
  last_unsat = false;
}

void MsatSolver::do_reset_assertions()
{
  // with no environment yet, nothing is asserted
  if (env_wrapper_.is_initialized())
  {
    msat_reset_env(env_wrapper_.get_env()->get());
  }
  base_assertions_.clear();
  last_unsat = false;
}

void MsatSolver::dump_smt2(std::string filename) const
{
  // with no environment yet nothing is asserted, and a throwaway one prints
  // that without fixing this solver's configuration
  std::shared_ptr<MsatEnv> env = env_wrapper_.is_initialized()
                                     ? env_wrapper_.get_env()
                                     : EnvWrapper().get_env();
  std::size_t num_asserted;
  msat_term * assertions =
      msat_get_asserted_formulas(env->get(), &num_asserted);
  if (!assertions)
  {
    throw SolverException("Failed to gather all assertions");
  }
  msat_term all_asserts = msat_make_true(env->get());
  std::for_each_n(assertions, num_asserted, [&](msat_term a) {
    all_asserts = msat_make_and(env->get(), all_asserts, a);
  });
  msat_free(assertions);
  if (MSAT_ERROR_TERM(all_asserts))
  {
    throw SolverException("Failed to gather all assertions");
  }
  const std::string & logic = env_wrapper_.get_logic();
  const char * log = logic.empty() ? NULL : logic.c_str();
  FILE * file = fopen(filename.c_str(), "w");
  if (!file)
  {
    throw SystemException("Cannot open " + filename + " for writing");
  }
  bool write_failed =
      msat_to_smtlib2_ext_file(env->get(), all_asserts, log, true, file) != 0
      || fprintf(file, "\n(check-sat)\n") < 0 || ferror(file) != 0;
  // closing flushes the rest, which can fail as well
  if (fclose(file) != 0 || write_failed)
  {
    throw SystemException("Cannot write " + filename);
  }
}

// helpers
msat_term MsatSolver::label(msat_term p) const
{
  const std::shared_ptr<MsatEnv> & env = env_wrapper_.get_env();

  // A (negated) Boolean constant needs a label too: MathSAT's model can
  // contradict an assumed constant that occurs in no remaining clause (e.g.,
  // a = false after (assert c) and assuming a). The label clause keeps the
  // constant in the formula.
  std::string name = backend::internal_name("assump", msat_term_id(p));
  msat_decl d = msat_declare_function(
      env->get(), name.c_str(), msat_get_bool_type(env->get()));
  // if it already existed, mathsat gives the same symbol
  // in this case, those semantics are perfect -- we don't need a cache
  return msat_make_constant(env->get(), d);
}

msat_result MsatSolver::solve(const std::vector<msat_term> & labels,
                              bool & timed_out)
{
  msat_result res =
      env_wrapper_.get_env()->solve(labels, time_limit, timed_out);
  last_unsat = res == MSAT_UNSAT;
  return res;
}

void MsatSolver::clear_assumption_clauses()
{
  const std::shared_ptr<MsatEnv> & env = env_wrapper_.get_env();
  // can only reset at context 0, and only do so if
  // there's a "magic large number" of assumption clauses
  if (!msat_num_backtrack_points(env->get())
      && num_assump_clauses_ >= max_assump_clauses_)
  {
    num_assump_clauses_ = 0;
    msat_reset_env(env->get());
    // re-add actual assertions
    for (const auto & ba : base_assertions_)
    {
      msat_assert_formula(env->get(), ba);
    }
  }
}

std::size_t MsatSolver::max_assump_clauses() const
{
  return max_assump_clauses_;
}

void MsatSolver::set_max_assump_clauses(std::size_t m)
{
  max_assump_clauses_ = m;
}

}  // namespace smt
