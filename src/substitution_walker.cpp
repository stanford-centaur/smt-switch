/*!
 * \file substitution_walker.cpp
 * \brief Substitution walker for doing substitutions with a persistent cache
 * \author Makai Mann
 * \date 2020
 * \copyright See the LICENSE file in the top-level source directory.
 */
#include "smt-switch/substitution_walker.h"

#include <format>
#include <string>
#include <utility>

#include "smt-switch/exceptions.h"
#include "smt-switch/term.h"

namespace smt {

SubstitutionWalker::SubstitutionWalker(
    const std::shared_ptr<const AbsTermBuilder> & solver,
    const UnorderedTermMap & substitution_map)
    : IdentityWalker(solver)
{
  // pre-populate the cache with substitutions
  for (const auto & [from, to] : substitution_map)
  {
    if (from->get_sort() != to->get_sort())
    {
      throw IncorrectUsageException(
          std::format("Got mismatch in sorts for substitution: {}:{} {}:{}",
                      from,
                      from->get_sort(),
                      to,
                      to->get_sort()));
    }
    save_in_cache(from, to);
  }
}

SubstitutionWalker::~SubstitutionWalker() = default;
}  // namespace smt
