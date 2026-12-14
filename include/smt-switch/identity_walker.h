/*!
 * \file identity_walker.h
 * \brief Identity walker class that can be inherited and modified for term
 *        traversal and manipulation
 * \author Makai Mann
 * \date 2020
 * \copyright See the LICENSE file in the top-level source directory.
 */
#ifndef SMT_SWITCH_IDENTITY_WALKER_H
#define SMT_SWITCH_IDENTITY_WALKER_H

#include <memory>

#include "smt-switch/smt_defs.h"
#include "smt-switch/term_builder.h"
#include "smt-switch/visit_result.h"

namespace smt {

/** \class
 * IdentityWalker class.
 * To implement your own walker, inherit this class and implement the
 * visit_term method. See substitution_walker.[h/cpp] for an example
 *
 * The cache persists across calls to visit. To start from an empty one, use a
 * new walker.
 *
 * Important Note: The term arguments should belong to the term builder provided
 * to the identity walker, otherwise the behavior is undefined.
 */
class IdentityWalker
{
 public:
  explicit IdentityWalker(std::shared_ptr<const AbsTermBuilder> solver);
  /** Uses cache, which the caller and other walkers can share
   *  @throws IncorrectUsageException if cache is null
   */
  IdentityWalker(std::shared_ptr<const AbsTermBuilder> solver,
                 std::shared_ptr<UnorderedTermMap> cache);

  IdentityWalker(const IdentityWalker & other) = default;
  IdentityWalker(IdentityWalker && other) = default;
  IdentityWalker & operator=(const IdentityWalker & other) = default;
  IdentityWalker & operator=(IdentityWalker && other) = default;
  virtual ~IdentityWalker() = default;

  /** Visit a term and all its subterms in a post-order traversal
   *  the member variable preorder_ is true if it's the first time seeing
   *  a subterm and false if the traversal is in post-order already
   *  @param term the term to visit
   *  @return the term after visiting (returns the value of cache[term]
   *     -- if it has been cached and returns term otherwise)
   */
  Term visit(const Term & term);

 protected:
  /** Visit a single term.
   *  Implement this method in a derived class to change the behavior
   *  of the walker
   *  @param term the term to visit
   *  @return how the visit method proceeds
   */
  virtual VisitResult visit_term(Term & term);

  /** Check if key is in cache
   *  @param key the term to look up
   *  @return true iff the key is in the cache
   */
  bool in_cache(const Term & key) const;

  /** Query the cache.
   *  @param key the term to check in the cache
   *  @param out this term is set to the cache result if there's a hit; it
   *     may be key itself
   *  @return true iff there is a cache hit
   */
  bool query_cache(const Term & key, Term & out) const;

  /** Populate the cache. It will overwrite the existing mapping if the key is
   *  already in the cache
   *  @param key the key term
   *  @param val the value term
   */
  void save_in_cache(const Term & key, const Term & val);

  std::shared_ptr<const AbsTermBuilder>
      solver_;             ///< the term builder for rebuilding terms
  bool preorder_ = false;  ///< true if the term is visited for the first time

 private:
  // derived classes should interact with cache through the methods above only
  std::shared_ptr<UnorderedTermMap> cache_;  ///< cache for updating terms
};

}  // namespace smt

#endif  // SMT_SWITCH_IDENTITY_WALKER_H
