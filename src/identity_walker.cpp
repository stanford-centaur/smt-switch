/*!
 * \file identity_walker.cpp
 * \brief Identity walker class that can be inherited and modified for term
 *        traversal and manipulation
 * \author Makai Mann
 * \date 2020
 * \copyright See the LICENSE file in the top-level source directory.
 */
#include "smt-switch/identity_walker.h"

#include <memory>
#include <unordered_map>
#include <utility>

#include "smt-switch/exceptions.h"
#include "smt-switch/ops.h"
#include "smt-switch/smt_defs.h"
#include "smt-switch/term.h"
#include "smt-switch/visit_result.h"

namespace smt {

IdentityWalker::IdentityWalker(std::shared_ptr<const AbsTermBuilder> solver)
    : solver_(std::move(solver)), cache_(std::make_shared<UnorderedTermMap>())
{
}

IdentityWalker::IdentityWalker(std::shared_ptr<const AbsTermBuilder> solver,
                               std::shared_ptr<UnorderedTermMap> cache)
    : solver_(std::move(solver)), cache_(std::move(cache))
{
  if (!cache_)
  {
    throw IncorrectUsageException("IdentityWalker got a null cache");
  }
}

Term IdentityWalker::visit(const Term & term)
{
  Term out = term;
  if (query_cache(term, out))
  {
    // cache hit
    return out;
  }

  TermVec to_visit({ term });
  // Note: visited is different than cache keys
  //       might want to visit without saving to the cache
  //       and if something is in the cache it wouldn't
  //       visit it again (e.g. in post-order traversal)
  UnorderedTermSet visited;

  while (!to_visit.empty())
  {
    Term t = to_visit.back();
    to_visit.pop_back();

    if (in_cache(t))
    {
      // cache hit
      continue;
    }

    // in preorder if it has not been seen before
    preorder_ = visited.insert(t).second;
    VisitResult res = visit_term(t);

    if (res == VisitResult::Abort)
    {
      // visit_term requested an abort
      break;
    }

    if (preorder_)
    {
      if (res == VisitResult::Continue)
      {
        to_visit.push_back(t);
        for (const Term & c : t)
        {
          to_visit.push_back(c);
        }
      }
    }
  }

  // finished the traversal
  // return the cached term if available
  // otherwise just returns the original term
  query_cache(term, out);
  return out;
}

VisitResult IdentityWalker::visit_term(Term & term)
{
  if (!preorder_)
  {
    TermVec cached_children;
    for (const Term & t : term)
    {
      // TODO: see if we can pass the same term as both arguments
      Term c = t;
      query_cache(t, c);
      cached_children.push_back(c);
    }
    Op op = term->get_op();
    if (!op.is_null())
    {
      save_in_cache(term, solver_->make_term(op, cached_children));
    }
    else if (!cached_children.empty())
    {
      // a constant array, whose one child is its element
      save_in_cache(term,
                    solver_->make_term(cached_children[0], term->get_sort()));
    }
    else
    {
      // just keep the leaves the same
      save_in_cache(term, term);
    }
  }

  return VisitResult::Continue;
}

bool IdentityWalker::in_cache(const Term & key) const
{
  return cache_->contains(key);
}

bool IdentityWalker::query_cache(const Term & key, Term & out) const
{
  auto it = cache_->find(key);
  if (it == cache_->end())
  {
    return false;
  }
  out = it->second;
  return true;
}

void IdentityWalker::save_in_cache(const Term & key, const Term & val)
{
  (*cache_)[key] = val;
}

}  // namespace smt
