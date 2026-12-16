/*!
 * \file sort.cpp
 * \brief Abstract interface for SMT sorts
 * \author Makai Mann
 * \author Clark Barrett
 * \date 2019
 * \copyright See the LICENSE file in the top-level source directory.
 */
#include "smt-switch/sort.h"

#include <compare>
#include <cstddef>
#include <format>
#include <ostream>
#include <string>
#include <typeindex>

#include "smt-switch/datatype.h"
#include "smt-switch/exceptions.h"
#include "smt-switch/smt_defs.h"
#include "smt-switch/solver_utils.h"
#include "smt-switch/text_utils.h"

namespace smt {

std::string to_string(SortKind sk)
{
  using enum SortKind;
  switch (sk)
  {
    case ARRAY: return "Array";
    case BOOL: return "Bool";
    case BV: return "BitVec";
    case INT: return "Int";
    case REAL: return "Real";
    case STRING: return "String";
    case FUNCTION: return "Function";
    case UNINTERPRETED: return "Uninterpreted";
    case UNINTERPRETED_CONS: return "UninterpretedSortConstructor";
    case DATATYPE: return "Datatype";
    case CONSTRUCTOR: return "Constructor";
    case SELECTOR: return "Selector";
    case TESTER: return "Tester";
  }
  throw InternalException(std::format(
      "to_string got an out-of-range SortKind {}", static_cast<int>(sk)));
}

std::ostream & operator<<(std::ostream & output, SortKind sk)
{
  return output << to_string(sk);
}

bool AbsSort::is_boolean() const { return get_kind() == SortKind::BOOL; }

// A null sort equals only another null sort
bool operator==(const Sort & s1, const Sort & s2)
{
  if (!s1 || !s2)
  {
    return !s1 && !s2;
  }
  return s1->compare(s2);
}

bool operator!=(const Sort & s1, const Sort & s2) { return !(s1 == s2); }

// Sorts have no id, so they order by the hash, which equal sorts share.
// Equal sorts can differ in kind and print (Boolector's Bool is its
// (_ BitVec 1), and a function sort its array sort), so a tie asks compare
// before the class, the printed sort, the kind and, for a datatype
// component, which prints as its name, its datatype's name, as compare
// checks it.
// Sorts of two solvers of one backend never compare equal, but can tie on
// every key here, so the order is consistent only among the sorts of one
// solver and its wrappers.
bool operator<(const Sort & s1, const Sort & s2)
{
  if (!s1 || !s2)
  {
    return !s1 && s2;
  }
  std::size_t h1 = s1->hash();
  std::size_t h2 = s2->hash();
  if (h1 != h2)
  {
    return h1 < h2;
  }
  if (s1 == s2)
  {
    return false;
  }
  const auto & o1 = *s1;
  const auto & o2 = *s2;
  std::type_index t1 = typeid(o1);
  std::type_index t2 = typeid(o2);
  if (t1 != t2)
  {
    return t1 < t2;
  }
  std::string str1 = s1->to_string();
  std::string str2 = s2->to_string();
  if (str1 != str2)
  {
    return str1 < str2;
  }
  SortKind k1 = s1->get_kind();
  SortKind k2 = s2->get_kind();
  if (k1 != k2)
  {
    return k1 < k2;
  }
  if (k1 != SortKind::CONSTRUCTOR && k1 != SortKind::SELECTOR
      && k1 != SortKind::TESTER)
  {
    return false;
  }
  return s1->get_datatype()->get_name() < s2->get_datatype()->get_name();
}

bool operator>(const Sort & s1, const Sort & s2) { return s2 < s1; }
bool operator<=(const Sort & s1, const Sort & s2) { return !(s2 < s1); }
bool operator>=(const Sort & s1, const Sort & s2) { return !(s1 < s2); }

std::ostream & operator<<(std::ostream & output, const Sort & s)
{
  output << std::format("{}", s);
  return output;
}

std::string AbsSort::to_string() const
{
  SortKind sk = get_kind();
  if (sk == SortKind::BOOL)
  {
    return "Bool";
  }
  else if (sk == SortKind::INT)
  {
    return "Int";
  }
  else if (sk == SortKind::REAL)
  {
    return "Real";
  }
  else if (sk == SortKind::STRING)
  {
    return "String";
  }
  else if (sk == SortKind::BV)
  {
    return std::format("(_ BitVec {})", get_width());
  }
  else if (sk == SortKind::ARRAY)
  {
    return std::format("(Array {} {})", get_indexsort(), get_elemsort());
  }
  else if (sk == SortKind::FUNCTION || sk == SortKind::CONSTRUCTOR
           || sk == SortKind::SELECTOR || sk == SortKind::TESTER)
  {
    // constructors, selectors and testers are functions on the datatype; a
    // constructor of no arguments is a constant of the datatype
    SortVec domain = get_domain_sorts();
    if (domain.empty())
    {
      return get_codomain_sort()->to_string();
    }
    return std::format(
        "(-> {} {})", backend::join(domain, " "), get_codomain_sort());
  }
  else if (sk == SortKind::UNINTERPRETED)
  {
    // an applied sort constructor prints with its parameters
    SortVec param_sorts = get_uninterpreted_param_sorts();
    if (param_sorts.empty())
    {
      return smtlib::quote_symbol(get_uninterpreted_name());
    }
    return std::format("({} {})",
                       smtlib::quote_symbol(get_uninterpreted_name()),
                       backend::join(param_sorts, " "));
  }
  else if (sk == SortKind::UNINTERPRETED_CONS)
  {
    return smtlib::quote_symbol(get_uninterpreted_name());
  }
  else if (sk == SortKind::DATATYPE)
  {
    return smtlib::quote_symbol(get_datatype()->get_name());
  }
  else
  {
    throw NotImplementedException(
        std::format("To string not implemented for SortKind = {}", sk));
  }
}

}  // namespace smt

namespace std {

std::size_t hash<smt::Sort>::operator()(const smt::Sort & s) const
{
  return s ? s->hash() : 0;
}

format_context::iterator formatter<smt::Sort>::format(
    const smt::Sort & s, format_context & ctx) const
{
  return formatter<string_view>::format(s ? s->to_string() : "null", ctx);
}

format_context::iterator formatter<smt::SortKind>::format(
    smt::SortKind sk, format_context & ctx) const
{
  try
  {
    return formatter<string_view>::format(smt::to_string(sk), ctx);
  }
  catch (const smt::InternalException &)
  {
    return formatter<string_view>::format(to_string(static_cast<int>(sk)), ctx);
  }
}

}  // namespace std
