/*!
 * \file solver_utils.h
 * \brief Utility functions for solver implementations
 * \author Makai Mann
 * \author Áron Ricardo Perez-Lopez
 * \date 2021
 * \copyright See the LICENSE file in the top-level source directory.
 */
#ifndef SMT_SWITCH_SOLVER_UTILS_H
#define SMT_SWITCH_SOLVER_UTILS_H

#include <cstddef>
#include <cstdint>
#include <functional>
#include <limits>
#include <memory>
#include <string>
#include <string_view>
#include <type_traits>

#include "smt-switch/exceptions.h"
#include "smt-switch/ops.h"
#include "smt-switch/smt_defs.h"
#include "smt-switch/sort.h"

namespace smt::backend {

/** Narrow an operator index to the 32 bits that most solver APIs take.
 *  Op stores indices as 64-bit, so without this the conversion is silent and
 *  a too-large index reaches the solver as an unrelated value.
 *  @param op the operator the index belongs to, used in the error message
 *  @param idx the index to narrow
 *  @return idx as a 32-bit value
 *  @throws IncorrectUsageException if idx does not fit
 */
std::uint32_t narrow_index(const Op & op, std::uint64_t idx);

/** Narrow a bit-vector width to the 32 bits that solver APIs take
 *  @param width the width to narrow
 *  @return width as a 32-bit value
 *  @throws IncorrectUsageException if width does not fit
 */
std::uint32_t narrow_width(std::uint64_t width);

/** Narrow a number of levels to push or pop to the 32 bits that solver APIs
 *  take
 *  @param levels the number of levels to narrow
 *  @return levels as a 32-bit value
 *  @throws IncorrectUsageException if levels does not fit
 */
std::uint32_t narrow_levels(std::uint64_t levels);

/** Narrow a number of arguments, such as of an application or a function
 *  sort, to the 32 bits that solver APIs take
 *  @param num_args the number of arguments to narrow
 *  @return num_args as a 32-bit value
 *  @throws IncorrectUsageException if num_args does not fit
 */
std::uint32_t narrow_num_args(std::size_t num_args);

// The general forms of the checks above, for the kinds no wrapper covers
/** Whether an integer of any type has the same value as a T
 *  @param value the value to check
 *  @return true iff value is in T's range
 */
template <typename T, typename U>
constexpr bool fits_in(U value)
{
  static_assert(std::is_integral_v<T> && std::is_integral_v<U>,
                "only integers are compared");
  using To = std::numeric_limits<T>;
  using From = std::numeric_limits<U>;
  // Each comparison is left out where every U fits, so none is tautological.
  if constexpr (std::is_unsigned_v<U>)
  {
    // T's maximum is positive, so it compares with value as unsigned.
    constexpr auto max = static_cast<std::make_unsigned_t<T>>(To::max());
    if constexpr (From::max() > max)
    {
      return value <= max;
    }
    else
    {
      return true;
    }
  }
  else if constexpr (std::is_signed_v<T>)
  {
    if constexpr (From::min() < To::min() || From::max() > To::max())
    {
      return value >= To::min() && value <= To::max();
    }
    else
    {
      return true;
    }
  }
  else if constexpr (static_cast<std::make_unsigned_t<U>>(From::max())
                     > To::max())
  {
    return value >= 0
           && static_cast<std::make_unsigned_t<U>>(value) <= To::max();
  }
  else
  {
    return value >= 0;
  }
}

/** Narrow an integer to the type a solver API takes it as, such as the
 *  number of arguments of an application or a bit-vector width.
 *  Without this the conversion is silent and a value outside T's range
 *  reaches the solver as an unrelated one.
 *  @param value the value to narrow, of any integer type
 *  @param what what value is, as "a bit-vector width", used in the error
 *         message
 *  @return value as a T
 *  @throws IncorrectUsageException if value does not fit
 */
template <typename T, typename U>
T narrow(U value, const char * what)
{
  if (!fits_in<T>(value))
  {
    using To = std::numeric_limits<T>;
    throw IncorrectUsageException("This solver takes " + std::string(what)
                                  + " from " + std::to_string(To::min())
                                  + " to " + std::to_string(To::max())
                                  + ", not " + std::to_string(value));
  }
  return static_cast<T>(value);
}

/** Convert an integer a solver API returned, such as a count or an index,
 *  to the type smt-switch keeps it as. Without this a solver that breaks
 *  its own contract, with a negative count for instance, passes on an
 *  unrelated value.
 *  @param value the value the solver returned, of any integer type
 *  @param what what value is, as "a number of children", used in the error
 *         message
 *  @return value as a T
 *  @throws SolverException if value does not fit
 */
template <typename T, typename U>
T from_solver(U value, const char * what)
{
  if (!fits_in<T>(value))
  {
    throw SolverException("The solver returned " + std::string(what) + " of "
                          + std::to_string(value) + ", which is out of range");
  }
  return static_cast<T>(value);
}

/** Refuses op applied to num_args arguments, which the solver has no
 *  operator for
 *  @param op the operator, named in the message
 *  @param num_args the number of arguments op was applied to
 *  @throws IncorrectUsageException where SMT-LIB does not allow that many
 *          arguments
 *  @throws NotImplementedException otherwise
 */
[[noreturn]] void throw_unsupported(const Op & op, std::size_t num_args);

/** Throws the IncorrectUsageException that pointer_cast raises for
 *  a null pointer or one made by another solver
 *  @param p the pointer, named in the message unless null
 */
[[noreturn]] void throw_bad_pointer(const Term & p);
[[noreturn]] void throw_bad_pointer(const Sort & p);
[[noreturn]] void throw_bad_pointer(const DatatypeDecl & p);
[[noreturn]] void throw_bad_pointer(const DatatypeConstructorDecl & p);
[[noreturn]] void throw_bad_pointer(const Datatype & p);

/** Casts a pointer to the class the solver made it as
 *  @param p the pointer a caller passed to the solver
 *  @return p as a T
 *  @throws IncorrectUsageException if p is null, or was made by another
 *          solver or by a wrapper around this one
 */
template <class T, class Base>
std::shared_ptr<T> pointer_cast(const std::shared_ptr<Base> & p)
{
  std::shared_ptr<T> cast = std::dynamic_pointer_cast<T>(p);
  if (!cast)
  {
    throw_bad_pointer(p);
  }
  return cast;
}

/** @return a predicate that is true for sorts whose kind is one of sks */
template <class... SortKinds,
          std::enable_if_t<sizeof...(SortKinds) != 0
                               && (std::is_same_v<SortKinds, SortKind> && ...),
                           int> = 0>
auto has_kind(SortKinds... sks)
{
  return [=](const Sort & sort) {
    const SortKind sk = sort->get_kind();
    return ((sk == sks) || ...);
  };
}

/** @return whether the sort of term has kind sk */
bool has_sort_kind(SortKind sk, const Term & term);

/** @return a predicate that is true for terms whose sort has kind sk */
inline auto has_sort_kind(SortKind sk)
{
  return [sk](const Term & term) { return has_sort_kind(sk, term); };
}

/** @return sort, then every sort it is built from at any depth: the index
 *          and element sorts of an array, the domain and codomain sorts of
 *          a function, and the arguments of an applied sort constructor
 */
SortVec component_sorts(const Sort & sort);

/** Joins the text of sorts with a separator
 *  @param sorts the sorts
 *  @param separator the text between two sorts
 *  @param text how a sort is written, or as it prints where empty
 *  @return the joined text, empty for no sorts
 */
std::string join(const SortVec & sorts,
                 std::string_view separator,
                 const std::function<std::string(const Sort &)> & text = {});

/** Joins the text of terms with a separator
 *  @param terms the terms
 *  @param separator the text between two terms
 *  @param text how a term is written, or as it prints where empty
 *  @return the joined text, empty for no terms
 */
std::string join(const TermVec & terms,
                 std::string_view separator,
                 const std::function<std::string(const Term &)> & text = {});

}  // namespace smt::backend

#endif  // SMT_SWITCH_SOLVER_UTILS_H
