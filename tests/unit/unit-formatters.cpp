/*!
 * \file unit-formatters.cpp
 * \brief Tests that std::format writes the kinds' names and the text of
 *        operators, results, sorts and terms, built as C++20
 * \author Áron Ricardo Perez-Lopez
 * \date 2026
 * \copyright See the LICENSE file in the top-level source directory.
 */
#include <gtest/gtest.h>

#include <cstddef>
#include <format>
#include <string>
#include <vector>

#include "available_solvers.h"
#include "smt-switch/ops.h"
#include "smt-switch/result.h"
#include "smt-switch/smt_defs.h"
#include "smt-switch/solver.h"
#include "smt-switch/solver_enums.h"
#include "smt-switch/sort.h"
#include "smt-switch/term.h"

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

TEST(TextFormatters, OpWritesItsText)
{
  for (const Op op : { Op(Op::And), Op(Op::Extract, 3, 0) })
  {
    EXPECT_EQ(std::format("{}", op), op.to_string());
  }
}

TEST(TextFormatters, ResultWritesItsText)
{
  for (const Result & r :
       { Result(), Result::sat(), Result::unsat(), Result::unknown("timeout") })
  {
    EXPECT_EQ(std::format("{}", r), r.to_string());
  }
}

TEST(TextFormatters, NullSortAndTermWriteNull)
{
  EXPECT_EQ(std::format("{}", Sort()), "null");
  EXPECT_EQ(std::format("{}", Term()), "null");
}

TEST(TextFormatters, WidthAndAlignmentApplyToTheText)
{
  EXPECT_EQ(std::format("[{:>6}]", Result::sat()), "[   sat]");
}

GTEST_ALLOW_UNINSTANTIATED_PARAMETERIZED_TEST(SortAndTermFormatters);
class SortAndTermFormatters : public testing::TestWithParam<SolverConfiguration>
{
};

TEST_P(SortAndTermFormatters, WriteTheirText)
{
  const SmtSolver s = create_solver(GetParam());
  const Sort bvsort = s->make_sort(SortKind::BV, 4);
  const Term x = s->make_symbol("x", bvsort);
  EXPECT_EQ(std::format("{}", bvsort), bvsort->to_string());
  EXPECT_EQ(std::format("{}", x), x->to_string());
}

INSTANTIATE_TEST_SUITE_P(
    ,
    SortAndTermFormatters,
    testing::ValuesIn(available_solver_configurations_with_generic()),
    ConfigName());

}  // namespace

}  // namespace smt::tests
