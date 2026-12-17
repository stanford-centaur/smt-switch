/*!
 * \file unit-term-hashtable.cpp
 * \brief Unit tests for term hashtable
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
#include "smt-switch/smt_defs.h"
#include "smt-switch/solver.h"
#include "smt-switch/solver_enums.h"
#include "smt-switch/solver_factory.h"
#include "smt-switch/sort.h"
#include "smt-switch/term_hashtable.h"

namespace smt::tests {

namespace {

GTEST_ALLOW_UNINSTANTIATED_PARAMETERIZED_TEST(TermHashTableTest);
class TermHashTableTest : public testing::Test,
                          public testing::WithParamInterface<solvers::Kind>
{
 protected:
  void SetUp() override
  {
    // need to make sure we're not using a LoggingSolver
    // otherwise the reference counts of terms will be influenced
    // thus, use the "lite" solvers
    solvers::Kind kind = GetParam();
    SolverConfiguration sc(kind, false);
    s = create_solver(sc);

    bvsort = s->make_sort(SortKind::BV, 4);
    funsort = s->make_sort(SortKind::FUNCTION, SortVec{ bvsort, bvsort });
    arrsort = s->make_sort(SortKind::ARRAY, bvsort, bvsort);
  }
  SmtSolver s;
  Sort bvsort, funsort, arrsort;
  TermHashTable table;
};

TEST_P(TermHashTableTest, SharesTerm)
{
  Term x = s->make_symbol("x", bvsort);
  Term one = s->make_term(1, bvsort);
  Term xp1 = s->make_term(Op::BVAdd, x, one);
  Term f = s->make_symbol("f", funsort);
  Term fx = s->make_term(Op::Apply, f, x);
  Term fxeqxp1 = s->make_term(Op::Equal, fx, xp1);

  Term xp1_2 = s->make_term(Op::BVAdd, x, one);
  Term cp_xp1_2 = xp1_2;
  ASSERT_EQ(xp1_2.use_count(), 2);
  ASSERT_EQ(cp_xp1_2.use_count(), 2);
  ASSERT_NE(xp1.get(), xp1_2.get());
  ASSERT_FALSE(table.lookup(xp1));

  table.insert(xp1);
  ASSERT_TRUE(table.lookup(xp1_2));
  ASSERT_EQ(xp1.get(), xp1_2.get());
  ASSERT_EQ(xp1_2.use_count(),
            3);  // two references here and one in the hash table
  ASSERT_EQ(cp_xp1_2.use_count(), 1);
}

// similarly to logging solvers, generic solvers
// increase the usage count and so we ignore
// them in this test
INSTANTIATE_TEST_SUITE_P(,
                         TermHashTableTest,
                         testing::ValuesIn(solvers::available()),
                         testing::PrintToStringParamName());

}  // namespace

}  // namespace smt::tests
