/*!
 * \file yices2_sort.cpp
 * \brief Yices2 implementation of AbsSort
 * \author Amalee Wilson
 * \date 2020
 * \copyright See the LICENSE file in the top-level source directory.
 */
#include "smt-switch/yices2_sort.h"

#include <gmp.h>  // IWYU pragma: keep (required by yices.h)
#include <yices.h>

#include <cstddef>
#include <cstdint>
#include <functional>
#include <memory>
#include <string>
#include <vector>

#include "smt-switch/exceptions.h"
#include "smt-switch/solver_utils.h"
#include "smt-switch/yices2_instance_ref.h"

namespace smt {

// Yices2Sort implementation

Yices2Sort::Yices2Sort(type_t y_type, bool is_fun, std::int32_t constructor)
    : type(y_type), is_function(is_fun), constructor_id(constructor)
{
}

std::size_t Yices2Sort::hash() const
{
  // type_t is a unique id, see Yices2 docs, and so is a constructor's macro
  // id, which a constructor has in place of a type
  return constructor_id < 0 ? std::hash<type_t>{}(type)
                            : ~std::hash<std::int32_t>{}(constructor_id);
}

std::uint64_t Yices2Sort::get_width() const
{
  if (!yices_type_is_bitvector(type))
  {
    throw IncorrectUsageException("Sort of kind " + smt::to_string(get_kind())
                                  + " has no width");
  }
  return yices_bvtype_size(type);
}

Sort Yices2Sort::get_indexsort() const
{
  if (get_kind() != SortKind::ARRAY)
  {
    throw IncorrectUsageException("Sort of kind " + smt::to_string(get_kind())
                                  + " has no index sort");
  }
  return Sort(new Yices2Sort(yices_type_child(type, 0)));
}

Sort Yices2Sort::get_elemsort() const
{
  if (get_kind() != SortKind::ARRAY)
  {
    throw IncorrectUsageException("Sort of kind " + smt::to_string(get_kind())
                                  + " has no element sort");
  }
  return Sort(new Yices2Sort(yices_type_child(type, 1)));
}

SortVec Yices2Sort::get_domain_sorts() const
{
  if (get_kind() != SortKind::FUNCTION)
  {
    throw IncorrectUsageException("Sort of kind " + smt::to_string(get_kind())
                                  + " has no domain sorts");
  }
  // one less because last is return sort.
  std::int32_t s_arity = yices_type_num_children(type) - 1;
  SortVec sorts;
  sorts.reserve(
      backend::from_solver<std::size_t>(s_arity, "a number of domain sorts"));

  for (std::int32_t i = 0; i < s_arity; i++)
  {
    sorts.push_back(Sort(new Yices2Sort(yices_type_child(type, i))));
  }

  return sorts;
}

Sort Yices2Sort::get_codomain_sort() const
{
  if (get_kind() != SortKind::FUNCTION)
  {
    throw IncorrectUsageException("Sort of kind " + smt::to_string(get_kind())
                                  + " has no codomain sort");
  }
  // The last element of the result of num_children is the range/codomain
  // type.
  return Sort(new Yices2Sort(
      yices_type_child(type, yices_type_num_children(type) - 1)));
}

std::string Yices2Sort::get_uninterpreted_name() const
{
  SortKind sk = get_kind();
  if (sk == SortKind::UNINTERPRETED_CONS)
  {
    return Yices2InstanceRef::get_constructor_name(constructor_id);
  }
  if (sk == SortKind::UNINTERPRETED)
  {
    // an applied sort is named after its constructor
    std::int32_t applied = Yices2InstanceRef::get_instance_constructor(type);
    if (applied >= 0)
    {
      return Yices2InstanceRef::get_constructor_name(applied);
    }
    const char * res = yices_get_type_name(type);
    if (res == NULL)
    {
      throw SolverException("Failed to get the name of an uninterpreted sort");
    }
    return res;
  }
  throw IncorrectUsageException("Sort of kind " + smt::to_string(sk)
                                + " has no uninterpreted name");
}

std::size_t Yices2Sort::get_arity() const
{
  SortKind sk = get_kind();
  if (sk == SortKind::UNINTERPRETED_CONS)
  {
    return Yices2InstanceRef::get_constructor_arity(constructor_id);
  }
  if (sk == SortKind::UNINTERPRETED)
  {
    return 0;
  }
  throw IncorrectUsageException("Sort of kind " + smt::to_string(sk)
                                + " has no arity");
}

Sort Yices2Sort::get_uninterpreted_constructor() const
{
  std::int32_t id = Yices2InstanceRef::get_instance_constructor(type);
  if (id < 0)
  {
    throw IncorrectUsageException("Sort " + to_string()
                                  + " was not made by applying a sort "
                                    "constructor");
  }
  return std::make_shared<Yices2Sort>(NULL_TYPE, false, id);
}

SortVec Yices2Sort::get_uninterpreted_param_sorts() const
{
  if (get_kind() != SortKind::UNINTERPRETED)
  {
    throw IncorrectUsageException("Sort of kind " + smt::to_string(get_kind())
                                  + " has no uninterpreted param sorts");
  }
  SortVec params;
  if (Yices2InstanceRef::get_instance_constructor(type) >= 0)
  {
    for (type_t p : Yices2InstanceRef::get_instance_params(type))
    {
      params.push_back(std::make_shared<Yices2Sort>(p));
    }
  }
  return params;
}

Datatype Yices2Sort::get_datatype() const
{
  // Yices2 has no datatypes, so no sort has a datatype
  throw IncorrectUsageException("Sort of kind " + smt::to_string(get_kind())
                                + " has no datatype");
}

bool Yices2Sort::compare(const Sort & s) const
{
  std::shared_ptr<Yices2Sort> ys = std::dynamic_pointer_cast<Yices2Sort>(s);
  return ys && type == ys->type && constructor_id == ys->constructor_id;
}

SortKind Yices2Sort::get_kind() const
{
  if (constructor_id >= 0)
  {
    return SortKind::UNINTERPRETED_CONS;
  }
  if (yices_type_is_int(type))
  {
    return SortKind::INT;
  }
  else if (yices_type_is_real(type))
  {
    return SortKind::REAL;
  }
  else if (yices_type_is_bool(type))
  {
    return SortKind::BOOL;
  }
  else if (yices_type_is_bitvector(type))
  {
    return SortKind::BV;
  }
  else if (yices_type_is_function(type))
  {
    // Test if array or actually function.
    // This may not be the most effective way to do this.
    if (!is_function)
    {
      return SortKind::ARRAY;
    }
    else
    {
      return SortKind::FUNCTION;
    }
  }
  else if (yices_type_is_uninterpreted(type)
           || Yices2InstanceRef::get_instance_constructor(type) >= 0)
  {
    // Yices does not count an applied sort constructor as an uninterpreted
    // type; only the record knows it is one
    return SortKind::UNINTERPRETED;
  }
  else
  {
    char * text = yices_type_to_string(type, 120, 1, 0);
    if (!text)
    {
      Yices2InstanceRef::throw_error();
    }
    std::string msg("smt-switch has no SortKind for the Yices2 sort ");
    msg += text;
    yices_free_string(text);
    throw NotImplementedException(msg);
  }
}

type_t Yices2Sort::get_ytype() const
{
  if (constructor_id >= 0)
  {
    throw IncorrectUsageException("Sort constructor " + get_uninterpreted_name()
                                  + " is not a term sort until it is applied");
  }
  return type;
}

}  // namespace smt
