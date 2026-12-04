/*!
 * \file msat-zero-width.cpp
 * \brief Tests MathSAT's bit-vectors of width 0, whose one value is the
 *        empty bit string
 * \author Áron Ricardo Perez-Lopez
 * \date 2026
 * \copyright See the LICENSE file in the top-level source directory.
 */
#include <gtest/gtest.h>

#include <cstdint>
#include <string>

#include "smt-switch/exceptions.h"
#include "smt-switch/msat_factory.h"
#include "smt-switch/ops.h"
#include "smt-switch/result.h"
#include "smt-switch/smt_defs.h"
#include "smt-switch/solver.h"
#include "smt-switch/sort.h"
#include "smt-switch/term.h"

namespace smt::tests {

namespace {

class MsatZeroWidth : public testing::Test
{
 protected:
  void SetUp() override
  {
    s = MsatSolverFactory::create(false);
    s->set_opt("produce-models", "true");
    bv0 = s->make_sort(SortKind::BV, 0);
    zero = s->make_term(0, bv0);
  }
  SmtSolver s;
  Sort bv0;
  Term zero;
};

TEST_F(MsatZeroWidth, EveryValueIsZero)
{
  for (std::uint64_t base : { 2u, 10u, 16u })
  {
    SCOPED_TRACE("base " + std::to_string(base));
    EXPECT_EQ(s->make_term("0", bv0, base), zero);
  }
  EXPECT_EQ(s->make_term("-0", bv0, 10), zero);
  EXPECT_THROW(s->make_term(1, bv0), IncorrectUsageException);
  EXPECT_THROW(s->make_term(-1, bv0), IncorrectUsageException);
}

TEST_F(MsatZeroWidth, ZeroReadsBack)
{
  EXPECT_EQ(zero->to_bits(), "");
  EXPECT_EQ(zero->to_int(), 0u);
  EXPECT_EQ(zero->to_signed_int(), 0);
}

TEST_F(MsatZeroWidth, SignedRemainder)
{
  Term x = s->make_symbol("x", bv0);
  Term y = s->make_symbol("y", bv0);
  Term r = s->make_term(Op::BVSmod, x, y);
  ASSERT_TRUE(s->check_sat().is_sat());
  EXPECT_EQ(s->get_value(r), zero);
}

}  // namespace

}  // namespace smt::tests
