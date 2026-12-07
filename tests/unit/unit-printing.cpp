/*!
 * \file unit-printing.cpp
 * \brief Unit tests for printing
 * \author Makai Mann
 * \date 2020
 * \copyright See the LICENSE file in the top-level source directory.
 */
#include <gtest/gtest.h>

#include <memory>
#include <string>
#include <vector>

#include "available_solvers.h"
#include "smt-switch/ops.h"
#include "smt-switch/result.h"
#include "smt-switch/smt_defs.h"
#include "smt-switch/solver.h"
#include "smt-switch/sort.h"

namespace smt::tests {

namespace {

GTEST_ALLOW_UNINSTANTIATED_PARAMETERIZED_TEST(UnitPrintTests);
class UnitPrintTests : public testing::Test,
                       public testing::WithParamInterface<SolverConfiguration>
{
 protected:
  void SetUp() override
  {
    s = create_solver(GetParam());

    boolsort = s->make_sort(SortKind::BOOL);
    bvsort4 = s->make_sort(SortKind::BV, 4);
    funsort = s->make_sort(SortKind::FUNCTION, SortVec{ bvsort4, bvsort4 });
  }
  SmtSolver s;
  Sort boolsort, bvsort4, funsort;
};

TEST_P(UnitPrintTests, SortKind)
{
  EXPECT_EQ(smt::to_string(SortKind::ARRAY), "Array");
  EXPECT_EQ(smt::to_string(SortKind::BOOL), "Bool");
  EXPECT_EQ(smt::to_string(SortKind::BV), "BitVec");
  EXPECT_EQ(smt::to_string(SortKind::INT), "Int");
  EXPECT_EQ(smt::to_string(SortKind::REAL), "Real");
  EXPECT_EQ(smt::to_string(SortKind::FUNCTION), "Function");
  EXPECT_EQ(smt::to_string(SortKind::CONSTRUCTOR), "Constructor");
  EXPECT_EQ(smt::to_string(SortKind::SELECTOR), "Selector");
  EXPECT_EQ(smt::to_string(SortKind::TESTER), "Tester");
}

TEST_P(UnitPrintTests, Sort)
{
  ASSERT_EQ(bvsort4->to_string(), "(_ BitVec 4)");
}

TEST_P(UnitPrintTests, Result)
{
  Result sat = Result::sat();
  Result unsat = Result::unsat();
  Result unknown = Result::unknown();
  ASSERT_EQ(sat.to_string(), "sat");
  ASSERT_EQ(unsat.to_string(), "unsat");
  ASSERT_EQ(unknown.to_string(), "unknown");
}

TEST_P(UnitPrintTests, Op)
{
  ASSERT_EQ(smt::to_string(Op::BVAdd), "bvadd");
  ASSERT_EQ(smt::to_string(Op::Implies), "=>");
  ASSERT_EQ(smt::to_string(Op::Plus), "+");
  ASSERT_EQ(Op(Op::Extract, 4, 0).to_string(), "(_ extract 4 0)");
}

INSTANTIATE_TEST_SUITE_P(
    ParameterizedSolverPringUnit,
    UnitPrintTests,
    testing::ValuesIn(available_solver_configurations_with_generic()));

}  // namespace

}  // namespace smt::tests
