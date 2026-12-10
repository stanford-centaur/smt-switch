/*!
 * \file name_utils.cpp
 * \brief Helpers for the names smt-switch makes up for its own use
 * \author Áron Ricardo Perez-Lopez
 * \date 2026
 * \copyright See the LICENSE file in the top-level source directory.
 */
#include "smt-switch/name_utils.h"

#include <cstdint>
#include <format>
#include <string>
#include <string_view>

#include "smt-switch/exceptions.h"

namespace smt::backend {

namespace {

/** The start of every name internal_name makes. A solver that makes such
 *  names refuses a user name with this start, so the two never meet.
 */
constexpr std::string_view INTERNAL_NAME_PREFIX = "smt_switch_internal_";

}  // namespace

std::string internal_name(const std::string & kind, std::uint64_t index)
{
  return std::format("{}{}_{}", INTERNAL_NAME_PREFIX, kind, index);
}

void check_internal_name(const std::string & name)
{
  if (name.starts_with(INTERNAL_NAME_PREFIX))
  {
    throw IncorrectUsageException("Name " + name
                                  + " is reserved for internal use");
  }
}

}  // namespace smt::backend
