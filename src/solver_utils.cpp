/*!
 * \file solver_utils.cpp
 * \brief Utility functions for solver implementations
 * \author Makai Mann
 * \author Áron Ricardo Perez-Lopez
 * \date 2021
 * \copyright See the LICENSE file in the top-level source directory.
 */
#include "smt-switch/solver_utils.h"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <format>
#include <iterator>
#include <string>
#include <utility>
#include <vector>

#include "smt-switch/datatype.h"
#include "smt-switch/exceptions.h"
#include "smt-switch/ops.h"
#include "smt-switch/sort.h"
#include "smt-switch/term.h"

namespace smt::backend {

std::uint32_t narrow_index(const Op & op, std::uint64_t idx)
{
  if (!fits_in<std::uint32_t>(idx))
  {
    throw IncorrectUsageException(
        std::format("Index {} of {} does not fit in the 32 bits this solver "
                    "accepts",
                    idx,
                    op));
  }
  return static_cast<std::uint32_t>(idx);
}

std::uint32_t narrow_width(std::uint64_t width)
{
  return narrow<std::uint32_t>(width, "a bit-vector width");
}

std::uint32_t narrow_levels(std::uint64_t levels)
{
  return narrow<std::uint32_t>(levels, "a number of levels");
}

std::uint32_t narrow_num_args(std::size_t num_args)
{
  return narrow<std::uint32_t>(num_args, "a number of arguments");
}

void throw_unsupported(const Op & op, std::size_t num_args)
{
  const auto [min_args, max_args] = op.arity();
  if (num_args < min_args || num_args > max_args)
  {
    throw IncorrectUsageException(
        std::format("Can't apply {} to {} {}",
                    op,
                    num_args,
                    num_args == 1 ? "term" : "terms"));
  }
  throw NotImplementedException(
      std::format("This solver does not support the operator {}", op));
}

void throw_bad_pointer(const Term & p)
{
  if (!p)
  {
    throw IncorrectUsageException("Cannot pass a null term to a solver");
  }
  throw IncorrectUsageException(
      std::format("Term {} was made by another solver", p));
}

void throw_bad_pointer(const Sort & p)
{
  if (!p)
  {
    throw IncorrectUsageException("Cannot pass a null sort to a solver");
  }
  throw IncorrectUsageException(
      std::format("Sort {} was made by another solver", p));
}

void throw_bad_pointer(const DatatypeDecl & p)
{
  if (!p)
  {
    throw IncorrectUsageException(
        "Cannot pass a null datatype declaration to a solver");
  }
  throw IncorrectUsageException(std::format(
      "Datatype declaration {} was made by another solver", p->get_name()));
}

void throw_bad_pointer(const DatatypeConstructorDecl & p)
{
  if (!p)
  {
    throw IncorrectUsageException(
        "Cannot pass a null datatype constructor declaration to a solver");
  }
  throw IncorrectUsageException(
      std::format("Datatype constructor declaration {} was made by another "
                  "solver",
                  p->get_name()));
}

void throw_bad_pointer(const Datatype & p)
{
  if (!p)
  {
    throw IncorrectUsageException("Cannot pass a null datatype to a solver");
  }
  throw IncorrectUsageException(
      std::format("Datatype {} was made by another solver", p->get_name()));
}

bool has_sort_kind(SortKind sk, const Term & term)
{
  return term->get_sort()->get_kind() == sk;
}

SortVec component_sorts(const Sort & sort)
{
  SortVec sorts{ sort };
  // each sort's components go after it, so the loop reaches theirs too
  for (std::size_t i = 0; i < sorts.size(); ++i)
  {
    // a copy, as adding to sorts can move its elements
    const Sort s = sorts[i];
    using enum SortKind;
    switch (s->get_kind())
    {
      case ARRAY:
        sorts.push_back(s->get_indexsort());
        sorts.push_back(s->get_elemsort());
        break;
      case FUNCTION:
        std::ranges::copy(s->get_domain_sorts(), std::back_inserter(sorts));
        sorts.push_back(s->get_codomain_sort());
        break;
      case UNINTERPRETED:
        std::ranges::copy(s->get_uninterpreted_param_sorts(),
                          std::back_inserter(sorts));
        break;
      // builtin sorts have no components; a sort constructor, a datatype
      // and its components are not built from other sorts in the way a
      // sort expression is
      default: break;
    }
  }
  return sorts;
}

namespace {

// Joins the elements with a separator, each written by text or, where text
// is empty, as it prints
template <class T>
std::string join_text(const std::vector<T> & elements,
                      std::string_view separator,
                      const std::function<std::string(const T &)> & text)
{
  std::string res;
  for (std::size_t i = 0; i < elements.size(); ++i)
  {
    if (i > 0)
    {
      res += separator;
    }
    res += text ? text(elements[i]) : elements[i]->to_string();
  }
  return res;
}

}  // namespace

std::string join(const SortVec & sorts,
                 std::string_view separator,
                 const std::function<std::string(const Sort &)> & text)
{
  return join_text(sorts, separator, text);
}

std::string join(const TermVec & terms,
                 std::string_view separator,
                 const std::function<std::string(const Term &)> & text)
{
  return join_text(terms, separator, text);
}

}  // namespace smt::backend
