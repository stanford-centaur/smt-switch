/*!
 * \file tree_walker.cpp
 * \brief Tree walker class that can be inherited and modified for term
 *        traversal and manipulation
 * \author Allison Guman
 * \date 2021
 * \copyright See the LICENSE file in the top-level source directory.
 */
#include "smt-switch/tree_walker.h"

#include <memory>
#include <utility>
#include <vector>

#include "smt-switch/exceptions.h"
#include "smt-switch/smt_defs.h"
#include "smt-switch/term.h"
#include "smt-switch/visit_result.h"

namespace smt {

TreeWalker::TreeWalker(std::shared_ptr<const AbsTermBuilder> solver)
    : solver_(std::move(solver)),
      cache_(std::make_shared<UnorderedTermPairMap>())
{
}

TreeWalker::TreeWalker(std::shared_ptr<const AbsTermBuilder> solver,
                       std::shared_ptr<UnorderedTermPairMap> cache)
    : solver_(std::move(solver)), cache_(std::move(cache))
{
  if (!cache_)
  {
    throw IncorrectUsageException("TreeWalker got a null cache");
  }
}

std::pair<Term, std::vector<int>> TreeWalker::visit(Term & node)
{
  // path for parts of the formula
  std::vector<int> tree_path;

  // out is meant to store the result of querying the query cache
  // by default, out gives topmost node's occurrence with which to query cache
  // before continuing
  std::pair<Term, std::vector<int>> out{ node, tree_path };
  if (query_cache(node, out))
  {
    // cache hit
    return out;
  }

  // visit top node (tree_path currently empty)
  VisitResult res = visit_term(node, node, tree_path);
  if (res == VisitResult::Abort)
  {
    query_cache(node, out);
    return out;
  }
  /* to_visit is used to store terms left to visit & is a vector of pairs, where
   * the first element is the term we are saving to visit later &
   * the second element is an int serving as either an index for child's number
   * (giving last index in a node's path) or as a marker for when all the
   * children of the node have been visited: If the int is >=0, it indicates the
   * number for which child the term is and If the int is -1, it serves as a
   * flag that all children of the node have been visited and to go up a level
   * We first push back the pair (topmost node, -1) to to_visit, because when we
   * get back to it and pop it off, we know all the children of the topmost node
   * have been visited and the full formula has been traversed. Before entering
   * the loop, we also push back all the topmost node's children, so that they
   * and all their children can be processed before getting back to the topmost
   * node marked with a -1, indicating the traversal is finished.
   * */
  TermPairVec to_visit;
  // push_back topmost node flagged with a -1
  to_visit.emplace_back(node, -1);
  // push_back all of topmost node's children to prepare for the loop
  if (res == VisitResult::Continue)
  {
    int i = 0;
    for (const Term & c : node)
    {
      to_visit.emplace_back(c, i++);
    }
  }

  while (!to_visit.empty())
  {
    // the term we visit in this iteration and its child number or "-1 flag",
    // popped off to_visit
    auto [current_term, child_no] = to_visit.back();
    to_visit.pop_back();

    if (child_no != -1)
    {
      // child_no != -1, so neither it nor its children have been visited
      // child number for a term gives the last index in treepath, which is a
      // list of child numbers creating a numbered path for an occurrence
      tree_path.push_back(child_no);
      // visit current_term
      res = visit_term(node, current_term, tree_path);
      if (res == VisitResult::Abort)
      {
        break;
      }
      // push back new pair with the flag -1 to indicate that it has already
      // been visited
      to_visit.emplace_back(current_term, -1);
      // push back all children of current_term along with their respective
      // child numbers onto to_visit, to visit before popping all the way back
      // to the current, parent term with the -1 flag
      if (res == VisitResult::Continue)
      {
        int i = 0;
        for (const Term & c : current_term)
        {
          to_visit.emplace_back(c, i++);
        }
      }
    }
    else
    {
      // child_no = -1, so this term and all the terms below it in the formula
      // have been visited pop off last index on tree_path to reflect that we
      // are moving up a level in the formula now that all nodes below this have
      // already been traversed
      if (!tree_path.empty())
      {
        tree_path.pop_back();
      }
    }
  }

  // finished the traversal
  // return the cached pair if available
  // otherwise just returns the pair of the original term with its empty path
  query_cache(node, out);
  return out;
}

VisitResult TreeWalker::visit_term(Term & formula,
                                   Term & term,
                                   std::vector<int> & path)
{
  // default implementation of visit_term builds up cache to map from a term in
  // the formula to a pair giving the full formula in which it occurs and the
  // path indicating its place in the formula

  // occurrence of the term represented by the formula in which it is found and
  // the path indicating its placement in the formula
  std::pair<Term, std::vector<int>> occ;
  occ.first = formula;
  occ.second = path;
  // save mapping from term we're visiting to the pair containing the formula it
  // occurs in and its path indicating its place in the formula
  save_in_cache(term, occ);

  return VisitResult::Continue;
}

bool TreeWalker::in_cache(const Term & key) const
{
  return cache_->contains(key);
}

bool TreeWalker::query_cache(const Term & key,
                             std::pair<Term, std::vector<int>> & out) const
{
  auto it = cache_->find(key);
  if (it == cache_->end())
  {
    return false;
  }
  out = it->second;
  return true;
}

void TreeWalker::save_in_cache(const Term & key,
                               const std::pair<Term, std::vector<int>> & val)
{
  (*cache_)[key] = val;
}
}  // namespace smt
