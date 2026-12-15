/*!
 * \file interpolator.cpp
 * \brief Abstract interface for interpolating solvers
 * \author Áron Ricardo Perez-Lopez
 * \date 2026
 * \copyright See the LICENSE file in the top-level source directory.
 */
#include "smt-switch/interpolator.h"

#include <algorithm>
#include <cstddef>
#include <format>
#include <memory>
#include <string>
#include <vector>

#include "smt-switch/exceptions.h"
#include "smt-switch/ops.h"
#include "smt-switch/option_utils.h"
#include "smt-switch/solver_enums.h"
#include "smt-switch/sort.h"
#include "smt-switch/term.h"

namespace smt {

AbsSmtInterpolator::AbsSmtInterpolator(interpolators::Kind kind)
    : interpolator_kind(kind)
{
}

interpolators::Kind AbsSmtInterpolator::get_kind() const
{
  return interpolator_kind;
}

// ------------------------------ Configuration ------------------------------

void AbsSmtInterpolator::set_opt(const std::string & option,
                                 const std::string & value)
{
  if (option != "incremental")
  {
    do_set_opt(option, value);
    return;
  }
  // no interpolator passes it on to its regular solver
  incremental_mode = backend::options::to_bool(option, value);
}

// ------------------------------ Interpolation ------------------------------

Result AbsSmtInterpolator::get_interpolant(const Term & A,
                                           const Term & B,
                                           Term & out_I) const
{
  if (!A || !B || !A->get_sort()->is_boolean() || !B->get_sort()->is_boolean())
  {
    throw IncorrectUsageException("get_interpolant requires boolean terms");
  }
  return compute_interpolant(A, B, out_I);
}

// Every formula is checked before the backend sees any, as a backend may
// change its state for the ones before a refused one.
Result AbsSmtInterpolator::get_sequence_interpolants(const TermVec & formulae,
                                                     TermVec & out_I) const
{
  if (formulae.size() < 2)
  {
    throw IncorrectUsageException(
        "Sequence interpolation requires at least 2 formulae.");
  }
  if (!out_I.empty())
  {
    throw IncorrectUsageException(
        "Argument out_I should be empty before calling "
        "get_sequence_interpolants.");
  }
  if (std::ranges::find(formulae, Term{}) != formulae.end()
      || !std::ranges::all_of(
          formulae, &AbsSort::is_boolean, &AbsTerm::get_sort))
  {
    throw IncorrectUsageException(
        "get_sequence_interpolants requires boolean terms");
  }
  return compute_seq_interpolants(formulae, out_I);
}

// --------------------------------- Resets ----------------------------------

void AbsSmtInterpolator::reset()
{
  // first, as what is kept can be terms that the reset destroys
  last_itp_query_formulae.clear();
  last_itp_query_interpolants.clear();
  do_reset();
  incremental_mode = true;
  initialize();
}

void AbsSmtInterpolator::reset_assertions()
{
  last_itp_query_formulae.clear();
  last_itp_query_interpolants.clear();
  do_reset_assertions();
}

// -------------------------------- Optional ---------------------------------

void AbsSmtInterpolator::initialize() {}

Result AbsSmtInterpolator::refute_model(const Term & /* A */,
                                        const Term & /* B */,
                                        SmtSolver & /* solver_a */,
                                        SmtSolver & /* solver_b */,
                                        TermsPairVec & /* model */,
                                        Term & /* model_interpolant */) const
{
  throw NotImplementedException(
      std::format("The {} interpolator does not interpolate by refuting models",
                  interpolator_kind));
}

// ------------------------- Helpers for subclasses --------------------------

Result AbsSmtInterpolator::interpolant_from_sequence(const Term & A,
                                                     const Term & B,
                                                     Term & out_I) const
{
  TermVec formulas{ A, B };
  TermVec itp_seq;
  Result res = compute_seq_interpolants(formulas, itp_seq);
  if (itp_seq.size() == 1)
  {
    out_I = itp_seq.front();
  }
  return res;
}

Result AbsSmtInterpolator::sequence_from_interpolants(const TermVec & formulae,
                                                      TermVec & out_I) const
{
  if (!incremental_mode)
  {
    last_itp_query_formulae.clear();
    last_itp_query_interpolants.clear();
  }

  // A query that starts with all of an unsat last one only strengthens the
  // B side of the splits they share, so their interpolants still hold, and
  // the chain goes on from the last of them.
  std::size_t first_split = 0;
  std::size_t last_size = last_itp_query_formulae.size();
  if (!last_itp_query_interpolants.empty() && last_size <= formulae.size()
      && std::equal(last_itp_query_formulae.begin(),
                    last_itp_query_formulae.end(),
                    formulae.begin()))
  {
    out_I = last_itp_query_interpolants;
    first_split = last_size - 1;
  }

  // a split after a failed one has no interpolant to start from, so it
  // fails too, and the first failure explains the result
  bool any_fails = false;
  std::string failure;
  for (std::size_t i = first_split; i + 1 < formulae.size(); ++i)
  {
    if (any_fails)
    {
      out_I.push_back(Term());
      continue;
    }
    TermVec rest(formulae.begin() + static_cast<std::ptrdiff_t>(i + 1),
                 formulae.end());
    Term B = rest.size() == 1 ? rest.front() : make_term(Op::And, rest);
    Term A =
        i == 0 ? formulae[i] : make_term(Op::And, out_I[i - 1], formulae[i]);
    Term I;
    Result r = compute_interpolant(A, B, I);
    // only the first split can be satisfiable: each later one is unsat by
    // the interpolant before it
    if (i == 0 && r.is_sat())
    {
      last_itp_query_formulae.clear();
      last_itp_query_interpolants.clear();
      return r;
    }
    if (!r.is_unsat() || !I)
    {
      any_fails = true;
      if (r.is_unknown())
      {
        failure = r.get_explanation();
      }
      out_I.push_back(Term());
    }
    else
    {
      out_I.push_back(I);
    }
  }

  if (any_fails)
  {
    last_itp_query_formulae.clear();
    last_itp_query_interpolants.clear();
    std::string explanation =
        "Had at least one interpolation failure in get_sequence_interpolants";
    if (!failure.empty())
    {
      explanation += ": " + failure;
    }
    return Result::unknown(explanation);
  }
  last_itp_query_formulae = formulae;
  last_itp_query_interpolants = out_I;
  return Result::unsat();
}

}  // namespace smt
