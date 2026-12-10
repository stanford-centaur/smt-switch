/*!
 * \file disjoint_set.h
 * \brief Disjoint sets of terms
 * \author Ahmed Irfan
 * \date 2020
 * \copyright See the LICENSE file in the top-level source directory.
 */
#ifndef SMT_SWITCH_DISJOINT_SET_H
#define SMT_SWITCH_DISJOINT_SET_H

#include <functional>
#include <unordered_map>

#include "smt-switch/smt_defs.h"

namespace smt {

/** A generic implementation of Disjoint Sets for smt-switch terms.
 *  Supports a comparator for ranking of terms.
 */
class DisjointSet
{
 public:
  explicit DisjointSet(std::function<bool(const Term &, const Term &)> c);

  /** Add two terms a and b in the same set.
   * @param a the first term to add
   * @param b the term to add to the set of a
   */
  void add(const Term & a, const Term & b);

  /** Find the representative (leader) of the term t.
   * @param t the term whose representative is returned
   * @return the representative term
   * @throws IncorrectUsageException if t was never added
   */
  Term find(const Term & t) const;

  /** Clears the disjoint set
   */
  void clear();

 private:
  // Compare function for ranking
  std::function<bool(const Term &, const Term &)> comp;

  // member to group's leader
  UnorderedTermMap leader_ = {};
  // group leader to group
  std::unordered_map<Term, UnorderedTermSet> group_ = {};
};

}  // namespace smt

#endif  // SMT_SWITCH_DISJOINT_SET_H
