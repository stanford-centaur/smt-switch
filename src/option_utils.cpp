/*!
 * \file option_utils.cpp
 * \brief Parsers for the values of options that smt-switch interprets
 * \author Áron Ricardo Perez-Lopez
 * \date 2026
 * \copyright See the LICENSE file in the top-level source directory.
 */
#include "smt-switch/option_utils.h"

#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <stdexcept>
#include <string>

#include "smt-switch/exceptions.h"
#include "smt-switch/numeral_utils.h"

namespace smt::backend::options {

bool to_bool(const std::string & option, const std::string & value)
{
  if (value != "true" && value != "false")
  {
    throw IncorrectUsageException("The option " + option
                                  + " takes true or false, not " + value);
  }
  return value == "true";
}

std::uint64_t to_nat(const std::string & option, const std::string & value)
{
  std::uint64_t number = 0;
  if (!decimal_to_uint64(value, number))
  {
    throw IncorrectUsageException("The option " + option
                                  + " takes a natural number below 2^64, not "
                                  + value);
  }
  return number;
}

std::chrono::duration<double> to_time_limit(const std::string & value)
{
  double seconds = 0;
  std::size_t end = 0;
  try
  {
    seconds = std::stod(value, &end);
  }
  catch (const std::logic_error &)
  {
    // std::stod failed, so end is still zero
  }
  if (end == 0 || end != value.size() || !std::isfinite(seconds) || seconds < 0)
  {
    throw IncorrectUsageException(
        "The option time-limit takes a nonnegative number of seconds, not "
        + value);
  }
  // Half of what a clock counting nanoseconds in 64 bits holds, so that a
  // solver adding the limit to the time now cannot overflow; a longer limit
  // is as good as none.
  constexpr double longest =
      std::chrono::duration<double>(std::chrono::nanoseconds::max()).count()
      / 2;
  return std::chrono::duration<double>(std::min(seconds, longest));
}

}  // namespace smt::backend::options
