/*!
 * \file test-sorting-network.cpp
 * \brief Tests for SortingNetwork
 * \author Makai Mann
 * \date 2021
 * \copyright See the LICENSE file in the top-level source directory.
 */
#include <gtest/gtest.h>

#include <cstddef>
#include <memory>
#include <string>
#include <tuple>
#include <vector>

#include "available_solvers.h"
#include "smt-switch/ops.h"
#include "smt-switch/smt_defs.h"
#include "smt-switch/solver.h"
#include "smt-switch/sort.h"
#include "smt-switch/sorting_network.h"
#include "smt-switch/term.h"

namespace smt::tests {

namespace {

GTEST_ALLOW_UNINSTANTIATED_PARAMETERIZED_TEST(SortingNetworkTest);
class SortingNetworkTest : public testing::Test,
                           public testing::WithParamInterface<
                               std::tuple<SolverConfiguration, std::size_t>>
{
 protected:
  void SetUp() override
  {
    auto params = GetParam();
    solver = create_solver(std::get<0>(params));
    NUM_VARS = std::get<1>(params);
    solver->set_opt("produce-models", "true");
    solver->set_opt("incremental", "true");
    boolsort = solver->make_sort(SortKind::BOOL);
    for (std::size_t i = 0; i < NUM_VARS; ++i)
    {
      boolvec.push_back(solver->make_symbol("b" + std::to_string(i), boolsort));
    }
  }
  SmtSolver solver;
  Sort boolsort;
  TermVec boolvec;
  std::size_t NUM_VARS;
};

TEST_P(SortingNetworkTest, CountsTrueInputs)
{
  SortingNetwork sn(solver);
  TermVec sorted = sn.sorting_network(boolvec);

  // Test each possible return value
  for (std::size_t num_true = 0; num_true <= NUM_VARS; ++num_true)
  {
    solver->push();
    if (num_true)
    {
      // ensure there are at least num_true set to true
      solver->assert_formula(sorted[num_true - 1]);
    }

    if (num_true < NUM_VARS)
    {
      // ensure there aren't more than num_true set to true
      solver->assert_formula(solver->make_term(Op::Not, sorted[num_true]));
    }

    solver->check_sat();

    std::size_t counted_true = 0;
    std::string model = "\n";
    Term val;
    for (const auto & bb : boolvec)
    {
      val = solver->get_value(bb);
      if (val->to_bool())
      {
        counted_true++;
      }
      model += "\t" + bb->to_string() + " := " + val->to_string() + "\n";
    }

    EXPECT_EQ(num_true, counted_true)
        << "Incorrect sorting network for model " + model;

    solver->pop();
  }
}

TEST_P(SortingNetworkTest, KeepsOwnSolverPointer)
{
  SortingNetwork sn{ SmtSolver(solver) };
  TermVec sorted = sn.sorting_network(boolvec);
  EXPECT_EQ(NUM_VARS, sorted.size());
}

/** Names a case after its configuration and its number of inputs, e.g.
 *  CVC5_6
 */
std::string config_and_count_name(
    const testing::TestParamInfo<std::tuple<SolverConfiguration, std::size_t>> &
        info)
{
  return config_name(std::get<0>(info.param)) + "_"
         + std::to_string(std::get<1>(info.param));
}

INSTANTIATE_TEST_SUITE_P(
    ,
    SortingNetworkTest,
    testing::Combine(testing::ValuesIn(available_solver_configurations()),
                     testing::Values(3, 6, 8)),
    config_and_count_name);

}  // namespace

}  // namespace smt::tests
