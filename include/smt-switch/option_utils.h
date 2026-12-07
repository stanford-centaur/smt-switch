/*!
 * \file option_utils.h
 * \brief Parsers for the values of options that smt-switch interprets
 * \author Áron Ricardo Perez-Lopez
 * \date 2026
 * \copyright See the LICENSE file in the top-level source directory.
 */
#ifndef SMT_SWITCH_OPTION_UTILS_H
#define SMT_SWITCH_OPTION_UTILS_H

#include <chrono>
#include <cstdint>
#include <string>

namespace smt::backend::options {

/** The value of a Boolean option, such as produce-models or incremental
 *  @param option the option, used in the error message
 *  @param value the value given for it
 *  @return whether value is true
 *  @throws IncorrectUsageException for a value other than true or false
 */
bool to_bool(const std::string & option, const std::string & value);

/** The value of an option that takes a natural number
 *  @param option the option, used in the error message
 *  @param value the value given for it
 *  @return the number
 *  @throws IncorrectUsageException for a value that is not a decimal
 *  numeral below 2^64
 */
std::uint64_t to_nat(const std::string & option, const std::string & value);

/** A time limit, in the steady clock's ticks so that it adds to a time of
 *  that clock without a cast; zero means no limit
 */
using TimeLimit = std::chrono::steady_clock::duration;

/** The value of the time-limit option
 *  @param value the value given for it, in seconds
 *  @return the limit, rounded to the clock's tick
 *  @throws IncorrectUsageException for a value that is not a nonnegative
 *  number
 */
TimeLimit to_time_limit(const std::string & value);

}  // namespace smt::backend::options

#endif  // SMT_SWITCH_OPTION_UTILS_H
