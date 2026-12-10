/*!
 * \file unit-hash-utils.cpp
 * \brief Tests that hash_combine mixes parts as its contract states
 * \author Áron Ricardo Perez-Lopez
 * \date 2026
 * \copyright See the LICENSE file in the top-level source directory.
 */
#include <gtest/gtest.h>

#include <cstddef>
#include <string>

#include "smt-switch/hash_utils.h"

namespace smt::tests {

namespace {

TEST(HashCombine, SamePartsGiveSameHash)
{
  std::size_t h1 = 0;
  backend::hash_combine(h1, 1);
  backend::hash_combine(h1, 2);
  std::size_t h2 = 0;
  backend::hash_combine(h2, 1);
  backend::hash_combine(h2, 2);
  EXPECT_EQ(h1, h2);
}

TEST(HashCombine, OrderOfPartsMatters)
{
  std::size_t h1 = 0;
  backend::hash_combine(h1, 1);
  backend::hash_combine(h1, 2);
  std::size_t h2 = 0;
  backend::hash_combine(h2, 2);
  backend::hash_combine(h2, 1);
  EXPECT_NE(h1, h2);
}

TEST(HashCombine, EqualPartsDoNotCancelOut)
{
  std::size_t h = 0;
  backend::hash_combine(h, 7);
  backend::hash_combine(h, 7);
  EXPECT_NE(h, 0U);
}

}  // namespace

}  // namespace smt::tests
