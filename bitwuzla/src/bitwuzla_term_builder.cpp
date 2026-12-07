/*!
 * \file bitwuzla_term_builder.cpp
 * \brief Bitwuzla implementation of AbsTermBuilder
 * \author Makai Mann
 * \author Áron Ricardo Perez-Lopez
 * \author Samantha Archer
 * \date 2021
 * \copyright See the LICENSE file in the top-level source directory.
 */
#include "smt-switch/bitwuzla_term_builder.h"

#include <bitwuzla/cpp/bitwuzla.h>

#include <cstddef>
#include <cstdint>
#include <memory>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

#include "smt-switch/bitwuzla_sort.h"
#include "smt-switch/bitwuzla_term.h"
#include "smt-switch/exceptions.h"
#include "smt-switch/name_utils.h"
#include "smt-switch/ops.h"
#include "smt-switch/solver_utils.h"
#include "smt-switch/sort.h"
#include "smt-switch/term.h"
#include "smt-switch/text_utils.h"

namespace smt {

BzlaTermBuilder::BzlaTermBuilder() : tm(std::make_shared<BzlaTermManager>()) {}

bitwuzla::Term BzlaTermBuilder::bzla_term(const Term & t) const
{
  std::shared_ptr<BzlaTerm> bterm = backend::pointer_cast<BzlaTerm>(t);
  if (bterm->tm != tm)
  {
    throw IncorrectUsageException("Term " + t->to_string()
                                  + " was made by another solver");
  }
  return bterm->term;
}

bitwuzla::Sort BzlaTermBuilder::bzla_sort(const Sort & s) const
{
  std::shared_ptr<BzlaSort> bsort = backend::pointer_cast<BzlaSort>(s);
  if (bsort->tm != tm)
  {
    throw IncorrectUsageException("Sort " + s->to_string()
                                  + " was made by another solver");
  }
  return bsort->get_bitwuzla_sort();
}

Sort BzlaTermBuilder::make_sort(const std::string & name,
                                std::uint64_t arity) const
{
  backend::check_internal_name(name);
  if (arity)
  {
    return std::make_shared<BzlaSort>(tm->add_constructor(name, arity), tm);
  }
  try
  {
    return std::make_shared<BzlaSort>(tm->mk_uninterpreted_sort(name), tm);
  }
  catch (bitwuzla::Exception & e)
  {
    throw IncorrectUsageException(e.what());
  }
}

Sort BzlaTermBuilder::make_sort(const Sort & sort_con,
                                const SortVec & sorts) const
{
  std::shared_ptr<BzlaSort> bcon = backend::pointer_cast<BzlaSort>(sort_con);
  if (bcon->tm != tm)
  {
    throw IncorrectUsageException("Sort " + sort_con->to_string()
                                  + " was made by another solver");
  }
  if (bcon->get_kind() != SortKind::UNINTERPRETED_CONS)
  {
    throw IncorrectUsageException("Sort " + sort_con->to_string()
                                  + " is not a sort constructor");
  }
  std::size_t arity = bcon->get_arity();
  if (sorts.size() != arity)
  {
    throw IncorrectUsageException(
        "Expected " + std::to_string(arity) + " sort arguments to "
        + sort_con->to_string() + " but got " + std::to_string(sorts.size()));
  }
  // Bitwuzla prints a sort's symbol as is, so it is the applied sort's
  // SMT-LIB text
  std::string symbol =
      "(" + smtlib::quote_symbol(bcon->get_uninterpreted_name());
  std::vector<bitwuzla::Sort> params;
  params.reserve(sorts.size());
  for (const Sort & s : sorts)
  {
    params.push_back(bzla_sort(s));
    symbol += " " + s->to_string();
  }
  symbol += ")";
  return std::make_shared<BzlaSort>(
      tm->add_instance(bcon->constructor_id, params, symbol), tm);
}

Sort BzlaTermBuilder::make_sort(SortKind sk) const
{
  if (sk == SortKind::BOOL)
  {
    return std::make_shared<BzlaSort>(tm->mk_bool_sort(), tm);
  }
  else if (sk == SortKind::INT || sk == SortKind::REAL
           || sk == SortKind::STRING)
  {
    throw NotImplementedException("Bitwuzla does not support sort "
                                  + to_string(sk));
  }
  else
  {
    throw IncorrectUsageException("Can't make a sort of kind " + to_string(sk)
                                  + " without arguments");
  }
}

Sort BzlaTermBuilder::make_sort(SortKind sk, std::uint64_t size) const
try
{
  if (sk == SortKind::BV)
  {
    return std::make_shared<BzlaSort>(tm->mk_bv_sort(size), tm);
  }
  else
  {
    throw IncorrectUsageException("Can't make a sort of kind " + to_string(sk)
                                  + " from an integer");
  }
}
catch (const bitwuzla::Exception & e)
{
  throw IncorrectUsageException(e.what());
}

Sort BzlaTermBuilder::make_sort(SortKind sk, const SortVec & sorts) const
{
  if (sk == SortKind::FUNCTION)
  {
    if (sorts.size() < 2)
    {
      throw IncorrectUsageException("A function sort needs at least two sorts");
    }

    bitwuzla::Sort bzla_return_sort = bzla_sort(sorts.back());

    // arity is one less, because last sort is return sort
    std::size_t arity = sorts.size() - 1;
    std::vector<bitwuzla::Sort> bzla_sorts;
    bzla_sorts.reserve(arity);
    for (std::size_t i = 0; i < arity; i++)
    {
      bzla_sorts.push_back(bzla_sort(sorts[i]));
    }

    return std::make_shared<BzlaSort>(
        tm->mk_fun_sort(bzla_sorts, { bzla_return_sort }), tm);
  }
  else if (sk == SortKind::ARRAY && sorts.size() == 2)
  {
    return std::make_shared<BzlaSort>(
        tm->mk_array_sort(bzla_sort(sorts[0]), bzla_sort(sorts[1])), tm);
  }
  else
  {
    throw IncorrectUsageException("Can't make a sort of kind " + to_string(sk)
                                  + " from " + std::to_string(sorts.size())
                                  + " sorts");
  }
}

Term BzlaTermBuilder::make_term(bool b) const
{
  if (b)
  {
    return std::make_shared<BzlaTerm>(tm, tm->mk_true());
  }
  else
  {
    return std::make_shared<BzlaTerm>(tm, tm->mk_false());
  }
}

Term BzlaTermBuilder::make_term(std::int64_t i, const Sort & sort) const
try
{
  SortKind sk = sort->get_kind();
  if (sk == SortKind::INT || sk == SortKind::REAL)
  {
    throw NotImplementedException(
        "Bitwuzla does not support values of sort kind " + to_string(sk));
  }
  if (sk != SortKind::BV)
  {
    throw IncorrectUsageException("Can't create value " + std::to_string(i)
                                  + " with sort " + sort->to_string());
  }

  return std::make_shared<BzlaTerm>(tm,
                                    tm->mk_bv_value_int64(bzla_sort(sort), i));
}
catch (const bitwuzla::Exception & e)
{
  throw IncorrectUsageException(e.what());
}

Term BzlaTermBuilder::make_term(const std::string & val,
                                const Sort & sort,
                                std::uint64_t base) const
{
  SortKind sk = sort->get_kind();
  if (sk == SortKind::INT || sk == SortKind::REAL)
  {
    throw NotImplementedException(
        "Bitwuzla does not support values of sort kind " + to_string(sk));
  }
  if (sk != SortKind::BV)
  {
    throw IncorrectUsageException("Can't create value " + val + " with sort "
                                  + sort->to_string());
  }

  bitwuzla::Sort bsort = bzla_sort(sort);
  std::uint64_t width = sort->get_width();
  try
  {
    return std::make_shared<BzlaTerm>(
        tm,
        width <= 64
            ? tm->mk_bv_value_uint64(bsort,
                                     bv_value_to_uint64(val, base, width))
            : tm->mk_bv_value(bsort, bv_value_to_bits(val, base, sort), 2));
  }
  catch (bitwuzla::Exception & e)
  {
    throw IncorrectUsageException(e.what());
  }
}

Term BzlaTermBuilder::make_term(const Term & val, const Sort & sort) const
{
  bitwuzla::Sort bsort = bzla_sort(sort);
  bitwuzla::Term bterm = bzla_term(val);
  SortKind sk = sort->get_kind();
  if (sk != SortKind::ARRAY)
  {
    throw IncorrectUsageException("Can't make a constant array of sort "
                                  + sort->to_string()
                                  + ", which is not an array sort");
  }
  else if (val->get_sort() != sort->get_elemsort())
  {
    throw IncorrectUsageException(
        "The value of a constant array must have the array's element sort");
  }

  return std::make_shared<BzlaTerm>(tm, tm->mk_const_array(bsort, bterm));
}

Term BzlaTermBuilder::make_symbol(const std::string & name,
                                  const Sort & sort) const
try
{
  if (symbol_table.find(name) != symbol_table.end())
  {
    throw IncorrectUsageException("Symbol " + name + " has already been used");
  }
  Term sym =
      std::make_shared<BzlaTerm>(tm, tm->mk_const(bzla_sort(sort), name));
  symbol_table[name] = sym;
  return sym;
}
catch (const bitwuzla::Exception & e)
{
  throw IncorrectUsageException(e.what());
}

Term BzlaTermBuilder::get_symbol(const std::string & name) const
{
  auto it = symbol_table.find(name);
  if (it == symbol_table.end())
  {
    throw IncorrectUsageException("Symbol named " + name + " does not exist");
  }
  return it->second;
}

Term BzlaTermBuilder::make_param(const std::string & name,
                                 const Sort & sort) const
try
{
  return std::make_shared<BzlaTerm>(tm, tm->mk_var(bzla_sort(sort), name));
}
catch (const bitwuzla::Exception & e)
{
  throw IncorrectUsageException(e.what());
}

Term BzlaTermBuilder::make_term(Op op, const TermVec & terms) const
{
  if (op.kind() == Op::Forall || op.kind() == Op::Exists)
  {
    check_quantifier_binders(op, terms);
  }
  // Bitwuzla 0.9.1 and older make a term of width 0 instead of refusing.
  if (op.kind() == Op::Repeat && op.indices[0] == 0)
  {
    throw IncorrectUsageException("Repeat needs a count of at least 1");
  }

  std::vector<bitwuzla::Term> bitwuzla_terms;
  for (auto && t : terms)
  {
    bitwuzla_terms.push_back(bzla_term(t));
  }

  // Bitwuzla rejects an application for, e.g., the number or the sorts of
  // its arguments
  try
  {
    return std::make_shared<BzlaTerm>(tm, op, bitwuzla_terms);
  }
  catch (const bitwuzla::Exception & e)
  {
    throw IncorrectUsageException(e.what());
  }
}

Term BzlaTermBuilder::substitute(
    const Term & term, const UnorderedTermMap & substitution_map) const
try
{
  bitwuzla::Term bterm = bzla_term(term);
  std::unordered_map<bitwuzla::Term, bitwuzla::Term> substitution_bterms_map;
  substitution_bterms_map.reserve(substitution_map.size());
  for (auto && elem : substitution_map)
  {
    substitution_bterms_map.insert(
        { bzla_term(elem.first), bzla_term(elem.second) });
  }
  return std::make_shared<BzlaTerm>(
      tm, tm->substitute_term(bterm, substitution_bterms_map));
}
catch (const bitwuzla::Exception & e)
{
  throw IncorrectUsageException(e.what());
}

TermVec BzlaTermBuilder::substitute_terms(
    const TermVec & terms, const UnorderedTermMap & substitution_map) const
try
{
  std::vector<bitwuzla::Term> bterms;
  std::size_t terms_size = terms.size();
  bterms.reserve(terms_size);
  for (auto && t : terms)
  {
    bterms.push_back(bzla_term(t));
  }
  std::unordered_map<bitwuzla::Term, bitwuzla::Term> substitution_bterms_map;
  substitution_bterms_map.reserve(substitution_map.size());
  for (auto && elem : substitution_map)
  {
    substitution_bterms_map.insert(
        { bzla_term(elem.first), bzla_term(elem.second) });
  }
  tm->substitute_terms(bterms, substitution_bterms_map);

  TermVec res;
  res.reserve(terms_size);
  for (auto && t : bterms)
  {
    res.push_back(std::make_shared<BzlaTerm>(tm, t));
  }
  return res;
}
catch (const bitwuzla::Exception & e)
{
  throw IncorrectUsageException(e.what());
}

std::shared_ptr<bitwuzla::TermManager> BzlaTermBuilder::get_term_manager()
{
  return tm;
}

void BzlaTermBuilder::reset_terms()
{
  symbol_table.clear();
  tm = std::make_shared<BzlaTermManager>();
}

}  // namespace smt
