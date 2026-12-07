/*!
 * \file test-unsat-core-reducer.cpp
 * \brief Tests for unsat-assumption-based reducer
 * \author Ahmed Irfan
 * \author Makai Mann
 * \date 2020
 * \copyright See the LICENSE file in the top-level source directory.
 */
#include <gtest/gtest.h>

#include <memory>
#include <string>
#include <unordered_set>
#include <vector>

#include "available_solvers.h"
#include "smt-switch/exceptions.h"
#include "smt-switch/logging_solver.h"
#include "smt-switch/ops.h"
#include "smt-switch/result.h"
#include "smt-switch/smt_defs.h"
#include "smt-switch/solver.h"
#include "smt-switch/sort.h"
#include "smt-switch/term_builder.h"
#include "smt-switch/unsat_core_reducer.h"

namespace smt::tests {

namespace {

GTEST_ALLOW_UNINSTANTIATED_PARAMETERIZED_TEST(UnsatCoreReducerTests);
class UnsatCoreReducerTests
    : public testing::Test,
      public testing::WithParamInterface<SolverConfiguration>
{
 protected:
  void SetUp() override
  {
    s = create_solver(GetParam());
    s->set_opt("incremental", "true");
    boolsort = s->make_sort(SortKind::BOOL);
    bvsort32 = s->make_sort(SortKind::BV, 32);

    r = create_solver(GetParam());
  }
  SmtSolver s;
  Sort boolsort, bvsort32;
  SmtSolver r;
};

TEST_P(UnsatCoreReducerTests, UnsatCoreReducer)
{
  UnsatCoreReducer uscr(r);

  Term a = s->make_symbol("a", boolsort);
  Term b = s->make_symbol("b", boolsort);
  Term formula = s->make_term(Op::And, a, b);
  TermVec assump({ s->make_term(Op::Not, a), s->make_term(Op::Not, b) });
  TermVec red, rem;

  uscr.reduce_assump_unsatcore(formula, assump, red, rem);
  EXPECT_TRUE(red.size() == 1);
  EXPECT_TRUE(rem.size() == 1);
  EXPECT_TRUE(rem[0] != red[0]);
}

TEST_P(UnsatCoreReducerTests, UnsatCoreReducerSingle)
{
  UnsatCoreReducer uscr(r, /* iter_limit */ 1U);

  Term a = s->make_symbol("a", bvsort32);
  Term b = s->make_symbol("b", bvsort32);

  Op ext = Op(Op::Extract, 15, 0);
  Term a0 = s->make_term(ext, a);
  Term b0 = s->make_term(ext, b);

  Term ab = s->make_term(Op::BVAnd, a, b);
  Term t1 = s->make_term(Op::BVUge, a0, b0);
  Term t2 = s->make_term(Op::BVUge, ab, a);
  Term t3 = s->make_term(Op::BVUge, ab, b);

  Term formula = s->make_term(Op::Distinct, a, b);
  TermVec assumps({ t1, t2, t3 });
  TermVec red, rem;

  uscr.reduce_assump_unsatcore(formula, assumps, red, rem);

  s->assert_formula(formula);
  Result rbefore = s->check_sat();
  EXPECT_TRUE(rbefore.is_sat());
  for (const auto & tt : assumps)
  {
    s->assert_formula(tt);
  }
  Result rafter = s->check_sat();
  EXPECT_TRUE(rafter.is_unsat());
}

TEST_P(UnsatCoreReducerTests, UnsatCoreReducerLinear)
{
  UnsatCoreReducer uscr(r);

  Term a = s->make_symbol("a", boolsort);
  Term b = s->make_symbol("b", boolsort);
  Term formula = s->make_term(Op::And, a, b);
  TermVec assump({ s->make_term(Op::Not, a), s->make_term(Op::Not, b) });
  TermVec red, rem;

  uscr.linear_reduce_assump_unsatcore(formula, assump, red, rem);
  EXPECT_EQ(red.size(), 1);
  EXPECT_EQ(rem.size(), 1);
  EXPECT_NE(rem[0], red[0]);
}

TEST_P(UnsatCoreReducerTests, LinearRefusesRepeatedAssumption)
{
  UnsatCoreReducer uscr(r);

  Term a = s->make_symbol("a", boolsort);
  Term not_a = s->make_term(Op::Not, a);
  TermVec red;
  EXPECT_THROW(uscr.linear_reduce_assump_unsatcore(a, { not_a, not_a }, red),
               IncorrectUsageException);
}

/** A solver that answers unknown to every query with assumptions */
class UnknownAssumingSolver : public LoggingSolver
{
 public:
  using LoggingSolver::LoggingSolver;

 protected:
  Result do_check_sat_assuming(const TermVec & /* assumptions */) override
  {
    return Result::unknown();
  }
};

TEST_P(UnsatCoreReducerTests, ReducersRefuseUnknown)
{
  SolverConfiguration sc(GetParam().solver_kind, false);
  UnsatCoreReducer uscr(
      std::make_shared<UnknownAssumingSolver>(create_solver(sc)));

  Term a = s->make_symbol("a", boolsort);
  Term b = s->make_symbol("b", boolsort);
  Term formula = s->make_term(Op::And, a, b);
  TermVec assump({ s->make_term(Op::Not, a), s->make_term(Op::Not, b) });
  TermVec red;
  EXPECT_THROW(uscr.reduce_assump_unsatcore(formula, assump, red),
               SolverException);
  EXPECT_THROW(uscr.linear_reduce_assump_unsatcore(formula, assump, red),
               SolverException);
}

// The unsat cores reducer module requires the
// underlying solver to support both unsat cores
// and term translation.
INSTANTIATE_TEST_SUITE_P(ParameterizedSolverUnsatCoreReducerTests,
                         UnsatCoreReducerTests,
                         testing::ValuesIn(filter_solver_configurations(
                             { SolverAttribute::UNSAT_CORE,
                               SolverAttribute::FULL_TRANSFER })));

}  // namespace

}  // namespace smt::tests
