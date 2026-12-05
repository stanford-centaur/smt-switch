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
#include <cstdint>
#include <memory>
#include <string>
#include <utility>
#include <vector>

#include "smt-switch/exceptions.h"
#include "smt-switch/ops.h"
#include "smt-switch/option_utils.h"
#include "smt-switch/solver.h"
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

void AbsSmtInterpolator::set_opt(const std::string option,
                                 const std::string value)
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
  for (const Term & f : formulae)
  {
    if (!f || !f->get_sort()->is_boolean())
    {
      throw IncorrectUsageException(
          "get_sequence_interpolants requires boolean terms");
    }
  }
  return compute_seq_interpolants(formulae, out_I);
}

// --------------------------------- Resets ----------------------------------

void AbsSmtInterpolator::reset()
{
  // first, as what is kept can be terms that the reset destroys
  last_itp_query_formulae.clear();
  last_itp_query_interpolants.clear();
  forget_queries();
  reset_backend();
  incremental_mode = true;
  initialize();
}

void AbsSmtInterpolator::reset_assertions()
{
  last_itp_query_formulae.clear();
  last_itp_query_interpolants.clear();
  forget_queries();
  reset_backend_assertions();
}

// ------------------------------ Handled here -------------------------------

void AbsSmtInterpolator::forget_queries() {}

void AbsSmtInterpolator::initialize() {}

// -------------------------------- Optional ---------------------------------

Result AbsSmtInterpolator::refute_model(const Term & /* A */,
                                        const Term & /* B */,
                                        SmtSolver & /* solver_a */,
                                        SmtSolver & /* solver_b */,
                                        TermsPairVec & /* model */,
                                        Term & /* model_interpolant */) const
{
  throw NotImplementedException(
      "The " + to_string(interpolator_kind)
      + " interpolator does not interpolate by refuting models");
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

// -------------------------- ForwardingInterpolator --------------------------

ForwardingInterpolator::ForwardingInterpolator(interpolators::Kind kind,
                                               SmtSolver backend)
    : AbsSmtInterpolator(kind), backend_solver(std::move(backend))
{
}

void ForwardingInterpolator::set_logic(const std::string logic)
{
  backend_solver->set_logic(logic);
}

Sort ForwardingInterpolator::make_sort(const SortKind sk) const
{
  return backend_solver->make_sort(sk);
}

Sort ForwardingInterpolator::make_sort(const SortKind sk,
                                       std::uint64_t size) const
{
  return backend_solver->make_sort(sk, size);
}

Sort ForwardingInterpolator::make_sort(const SortKind sk,
                                       const SortVec & sorts) const
{
  return backend_solver->make_sort(sk, sorts);
}

Sort ForwardingInterpolator::make_sort(const std::string name,
                                       std::uint64_t arity) const
{
  return backend_solver->make_sort(name, arity);
}

Sort ForwardingInterpolator::make_sort(const Sort & sort_con,
                                       const SortVec & sorts) const
{
  return backend_solver->make_sort(sort_con, sorts);
}

Term ForwardingInterpolator::make_term(bool b) const
{
  return backend_solver->make_term(b);
}

Term ForwardingInterpolator::make_term(std::int64_t i, const Sort & sort) const
{
  return backend_solver->make_term(i, sort);
}

Term ForwardingInterpolator::make_term(const std::string val,
                                       const Sort & sort,
                                       std::uint64_t base) const
{
  return backend_solver->make_term(val, sort, base);
}

Term ForwardingInterpolator::make_term(const std::string & s,
                                       bool useEscSequences,
                                       const Sort & sort) const
{
  return backend_solver->make_term(s, useEscSequences, sort);
}

Term ForwardingInterpolator::make_term(const std::wstring & s,
                                       const Sort & sort) const
{
  return backend_solver->make_term(s, sort);
}

Term ForwardingInterpolator::make_term(const Term & val,
                                       const Sort & sort) const
{
  return backend_solver->make_term(val, sort);
}

Term ForwardingInterpolator::make_symbol(const std::string name,
                                         const Sort & sort) const
{
  return backend_solver->make_symbol(name, sort);
}

Term ForwardingInterpolator::get_symbol(const std::string & name) const
{
  return backend_solver->get_symbol(name);
}

Term ForwardingInterpolator::make_param(const std::string name,
                                        const Sort & sort) const
{
  return backend_solver->make_param(name, sort);
}

Term ForwardingInterpolator::make_term(const Op op, const TermVec & terms) const
{
  return backend_solver->make_term(op, terms);
}

DatatypeDecl ForwardingInterpolator::make_datatype_decl(
    const std::string & s) const
{
  return backend_solver->make_datatype_decl(s);
}

DatatypeConstructorDecl ForwardingInterpolator::make_datatype_constructor_decl(
    const std::string s) const
{
  return backend_solver->make_datatype_constructor_decl(s);
}

void ForwardingInterpolator::add_constructor(
    DatatypeDecl & dt, const DatatypeConstructorDecl & con) const
{
  backend_solver->add_constructor(dt, con);
}

void ForwardingInterpolator::add_selector(DatatypeConstructorDecl & dt,
                                          const std::string & name,
                                          const Sort & s) const
{
  backend_solver->add_selector(dt, name, s);
}

void ForwardingInterpolator::add_selector_self(DatatypeConstructorDecl & dt,
                                               const std::string & name) const
{
  backend_solver->add_selector_self(dt, name);
}

Sort ForwardingInterpolator::make_sort(const DatatypeDecl & d) const
{
  return backend_solver->make_sort(d);
}

SortVec ForwardingInterpolator::make_datatype_sorts(
    const std::vector<DatatypeDecl> & decls) const
{
  return backend_solver->make_datatype_sorts(decls);
}

Term ForwardingInterpolator::get_constructor(const Sort & s,
                                             std::string name) const
{
  return backend_solver->get_constructor(s, name);
}

Term ForwardingInterpolator::get_tester(const Sort & s, std::string name) const
{
  return backend_solver->get_tester(s, name);
}

Term ForwardingInterpolator::get_selector(const Sort & s,
                                          std::string con,
                                          std::string name) const
{
  return backend_solver->get_selector(s, con, name);
}

Term ForwardingInterpolator::substitute(
    const Term term, const UnorderedTermMap & substitution_map) const
{
  return backend_solver->substitute(term, substitution_map);
}

TermVec ForwardingInterpolator::substitute_terms(
    const TermVec & terms, const UnorderedTermMap & substitution_map) const
{
  return backend_solver->substitute_terms(terms, substitution_map);
}

void ForwardingInterpolator::reset_backend() { backend_solver->reset(); }

void ForwardingInterpolator::reset_backend_assertions()
{
  backend_solver->reset_assertions();
}

}  // namespace smt
