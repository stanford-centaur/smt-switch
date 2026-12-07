/*!
 * \file hash_utils.h
 * \brief Helpers for hashing values made of several parts
 * \author Áron Ricardo Perez-Lopez
 * \date 2026
 * \copyright See the LICENSE file in the top-level source directory.
 */
#ifndef SMT_SWITCH_HASH_UTILS_H
#define SMT_SWITCH_HASH_UTILS_H

#include <cstddef>
#include <functional>

namespace smt::backend {

/** Mixes a part's hash into one being built up, as Boost's hash_combine
 *  does: 0x9e3779b9 is 2^32 / golden ratio, whose irregular bits spread
 *  the value, and the shifts mix in the hash so far, so the order of the
 *  parts matters and equal parts don't cancel out
 *  @param h the hash so far, updated in place
 *  @param v the next part, hashed with std::hash
 */
template <class T>
void hash_combine(std::size_t & h, const T & v)
{
  h ^= std::hash<T>{}(v) + 0x9e3779b9 + (h << 6U) + (h >> 2U);
}

}  // namespace smt::backend

#endif  // SMT_SWITCH_HASH_UTILS_H
