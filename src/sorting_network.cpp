/*!
 * \file sorting_network.cpp
 * \brief Implements a symbolic sorting network for boolean-sorted variables
 * \author Makai Mann
 * \date 2021
 * \copyright See the LICENSE file in the top-level source directory.
 */
#include "smt-switch/sorting_network.h"

#include <algorithm>
#include <cstddef>
#include <format>
#include <iterator>
#include <memory>
#include <string>
#include <vector>

#include "smt-switch/exceptions.h"
#include "smt-switch/ops.h"
#include "smt-switch/smt_defs.h"
#include "smt-switch/solver.h"
#include "smt-switch/sort.h"
#include "smt-switch/term.h"

namespace smt {

namespace {

/** The elements of v at first, first + 2 and so on */
TermVec every_other(const TermVec & v, std::size_t first)
{
  TermVec res;
  for (std::size_t i = first; i < v.size(); i += 2)
  {
    res.push_back(v[i]);
  }
  return res;
}

}  // namespace

// implementation based on SortingNetwork in the predecessor, CoSA:
// https://github.com/cristian-mattarei/CoSA/blob/141be4b23f4012c6ad5676907d7c211ae2b6614a/cosa/utils/formula_mngm.py#L198

SortingNetwork::SortingNetwork(const SmtSolver & solver) : solver_(solver) {}

TermVec SortingNetwork::sorting_network(const TermVec & unsorted) const
{
  if (unsorted.empty())
  {
    return {};
  }

  // check that all the terms in unsorted are boolean sorted
  const auto non_bool = std::ranges::find_if_not(
      unsorted, &AbsSort::is_boolean, &AbsTerm::get_sort);
  if (non_bool != unsorted.end())
  {
    throw IncorrectUsageException(
        std::format("Expected all boolean sorts but got {}:{}",
                    *non_bool,
                    (*non_bool)->get_sort()));
  }

  return sorting_network_rec(unsorted);
}

TermVec SortingNetwork::sort_two(const Term & t1, const Term & t2) const
{
  return { solver_->make_term(Op::Or, t1, t2),
           solver_->make_term(Op::And, t1, t2) };
}

TermVec SortingNetwork::merge(const TermVec & sorted1,
                              const TermVec & sorted2) const
{
  std::size_t len1 = sorted1.size();
  std::size_t len2 = sorted2.size();

  if (len1 == 0)
  {
    return sorted2;
  }
  else if (len2 == 0)
  {
    return sorted1;
  }
  else if (len1 == 1 && len2 == 1)
  {
    return sort_two(sorted1[0], sorted2[0]);
  }

  if (len1 % 2 == 1 && len2 % 2 == 0)
  {
    // normalize so we don't have to do all cases
    return merge(sorted2, sorted1);
  }

  // Batcher's odd-even merge, counting positions from one: the elements at
  // odd positions merge, those at even positions merge, and combine
  // interleaves the two
  TermVec merged_even = merge(every_other(sorted1, 1), every_other(sorted2, 1));
  TermVec merged_odd = merge(every_other(sorted1, 0), every_other(sorted2, 0));
  return combine(merged_odd, merged_even);
}

TermVec SortingNetwork::combine(const TermVec & merged_odd,
                                const TermVec & merged_even) const
{
  // The first odd element is already in place, and each later one is sorted
  // with the even element before it. What is left after the pairs, at most
  // one element, goes last: the last even one if both inputs were even, the
  // last odd one if both were odd.
  TermVec res;
  res.reserve(merged_odd.size() + merged_even.size());
  res.push_back(merged_odd[0]);
  std::size_t i = 0;
  for (; i + 1 < merged_odd.size() && i < merged_even.size(); ++i)
  {
    const TermVec & two_sorted = sort_two(merged_odd[i + 1], merged_even[i]);
    res.push_back(two_sorted[0]);
    res.push_back(two_sorted[1]);
  }
  if (i + 1 < merged_odd.size())
  {
    res.push_back(merged_odd.back());
  }
  if (i < merged_even.size())
  {
    res.push_back(merged_even.back());
  }
  return res;
}

// protected methods

TermVec SortingNetwork::sorting_network_rec(const TermVec & unsorted) const
{
  std::size_t len = unsorted.size();
  if (len == 1)
  {
    return unsorted;
  }
  else if (len == 2)
  {
    return sort_two(unsorted[0], unsorted[1]);
  }

  auto middle =
      std::next(unsorted.begin(), static_cast<std::ptrdiff_t>(len / 2));
  TermVec left_vec(unsorted.begin(), middle);
  TermVec right_vec(middle, unsorted.end());

  TermVec left_res = sorting_network_rec(left_vec);
  TermVec right_res = sorting_network_rec(right_vec);

  return merge(left_res, right_res);
}

}  // namespace smt
