/*!
 * \file name_utils.h
 * \brief Helpers for the names smt-switch makes up for its own use
 * \author Áron Ricardo Perez-Lopez
 * \date 2026
 * \copyright See the LICENSE file in the top-level source directory.
 */
#ifndef SMT_SWITCH_NAME_UTILS_H
#define SMT_SWITCH_NAME_UTILS_H

#include <cstdint>
#include <string>

namespace smt::backend {

/** A name smt-switch makes up for its own use, such as
 *  `smt_switch_internal_assump_3`
 *  @param kind what the name is for, which keeps names of different kinds
 *  apart
 *  @param index which name of that kind it is
 *  @return a prefix kept for these names, then `kind`, an underscore and
 *  `index`
 */
std::string internal_name(const std::string & kind, std::uint64_t index);

/** Refuses a name a user chose that starts as internal_name's names do
 *  @param name the name chosen
 *  @throws IncorrectUsageException if name starts with internal_name's
 *  prefix
 */
void check_internal_name(const std::string & name);

}  // namespace smt::backend

#endif  // SMT_SWITCH_NAME_UTILS_H
