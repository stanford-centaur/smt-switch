/*!
 * \file term_hashtable.cpp
 * \brief A simple hash table of terms, used for hash-consing in LoggingSolver
 * \author Makai Mann
 * \date 2020
 * \copyright See the LICENSE file in the top-level source directory.
 */
#include "smt-switch/term_hashtable.h"

#include <cstddef>
#include <unordered_set>
#include <utility>

#include "smt-switch/term.h"

namespace smt {

/* TermHashTable */

void TermHashTable::insert(const Term & t) { table[t->hash()].insert(t); }

bool TermHashTable::contains(const Term & t) const
{
  std::size_t hashval = t->hash();
  return (table.find(hashval) != table.end()
          && table.at(hashval).find(t) != table.at(hashval).end());
}

bool TermHashTable::lookup(Term & t) const
{
  auto bucket = table.find(t->hash());
  if (bucket == table.end())
  {
    return false;
  }
  auto it = bucket->second.find(t);
  if (it == bucket->second.end())
  {
    return false;
  }
  // reassign t
  // should destroy the previous Term
  // when reference counter goes to zero
  t = *it;
  return true;
}

void TermHashTable::erase(const Term & t)
{
  std::size_t hashval = t->hash();
  if (table.find(hashval) != table.end()
      && table[hashval].find(t) != table[hashval].end())
  {
    table[hashval].erase(t);
  }
}

void TermHashTable::clear() { table.clear(); }

}  // namespace smt
