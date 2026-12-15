/*!
 * \file solver_utils.cpp
 * \brief Utility functions for solver implementations
 * \author Makai Mann
 * \author Áron Ricardo Perez-Lopez
 * \date 2021
 * \copyright See the LICENSE file in the top-level source directory.
 */
#include "smt-switch/solver_utils.h"

#include <cstddef>
#include <cstdint>
#include <format>
#include <string>

#include "smt-switch/datatype.h"
#include "smt-switch/exceptions.h"
#include "smt-switch/ops.h"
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

}  // namespace smt::backend
