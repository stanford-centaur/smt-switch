/*!
 * \file unit-enum-formatters.cpp
 * \brief Tests that std::format writes the kinds' names, built as C++20
 * \author Áron Ricardo Perez-Lopez
 * \date 2026
 * \copyright See the LICENSE file in the top-level source directory.
 */
#include <gtest/gtest.h>

#include <cstddef>
#include <format>
#include <string>

#include "smt-switch/ops.h"
#include "smt-switch/solver_enums.h"
#include "smt-switch/sort.h"

namespace smt::tests {

namespace {

TEST(EnumFormatters, SolverKindWritesItsName)
{
  for (const auto kind : { solvers::BTOR,
                           solvers::BZLA,
                           solvers::CVC5,
                           solvers::GENERIC,
                           solvers::MSAT,
                           solvers::YICES2,
                           solvers::Z3 })
  {
    EXPECT_EQ(std::format("{}", kind), to_string(kind));
  }
}

TEST(EnumFormatters, InterpolatorKindWritesItsName)
{
  for (const auto kind : { interpolators::BZLA,
                           interpolators::CVC5,
                           interpolators::MSAT,
                           interpolators::YICES2 })
  {
    EXPECT_EQ(std::format("{}", kind), to_string(kind));
  }
}

TEST(EnumFormatters, SortKindWritesItsName)
{
  for (const auto sk : { SortKind::ARRAY,
                         SortKind::BOOL,
                         SortKind::BV,
                         SortKind::INT,
                         SortKind::REAL,
                         SortKind::STRING,
                         SortKind::FUNCTION,
                         SortKind::UNINTERPRETED,
                         SortKind::UNINTERPRETED_CONS,
                         SortKind::DATATYPE,
                         SortKind::CONSTRUCTOR,
                         SortKind::SELECTOR,
                         SortKind::TESTER })
  {
    EXPECT_EQ(std::format("{}", sk), to_string(sk));
  }
}

TEST(EnumFormatters, OpKindWritesItsName)
{
  for (std::size_t i = 0; i < Op::num_kinds; ++i)
  {
    const auto kind = static_cast<Op::Kind>(i);
    EXPECT_EQ(std::format("{}", kind), to_string(kind));
  }
}

TEST(EnumFormatters, KindWithoutNameWritesItsNumber)
{
  EXPECT_EQ(std::format("{}", static_cast<solvers::Kind>(7)), "7");
  EXPECT_EQ(std::format("{}", static_cast<SortKind>(99)), "99");
}

TEST(EnumFormatters, WidthAndAlignmentApplyToTheName)
{
  EXPECT_EQ(std::format("[{:>6}]", SortKind::INT), "[   Int]");
  EXPECT_EQ(std::format("[{:<4}]", solvers::Z3), "[Z3  ]");
}

}  // namespace

}  // namespace smt::tests
