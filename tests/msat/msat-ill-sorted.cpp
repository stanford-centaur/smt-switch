/*!
 * \file msat-ill-sorted.cpp
 * \brief Tests that MathSAT refuses ill-sorted terms instead of crashing
 * \author Po-Chun Chien
 * \date 2026
 * \copyright See the LICENSE file in the top-level source directory.
 *
 * MathSAT answers an ill-sorted call with an error term, and crashes on a
 * call that is given one.
 */
#include <gtest/gtest.h>

#include <memory>
#include <string>

#include "smt-switch/exceptions.h"
#include "smt-switch/msat_factory.h"
#include "smt-switch/ops.h"
#include "smt-switch/smt_defs.h"
#include "smt-switch/solver.h"
#include "smt-switch/sort.h"
#include "smt-switch/term.h"

namespace smt::tests {

namespace {

class MsatIllSorted : public testing::Test
{
 protected:
  void SetUp() override
  {
    s = MsatSolverFactory::create(false);
    b = s->make_symbol("b", s->make_sort(SortKind::BOOL));
    i = s->make_symbol("i", s->make_sort(SortKind::INT));
    v4 = s->make_symbol("v4", s->make_sort(SortKind::BV, 4));
    v8 = s->make_symbol("v8", s->make_sort(SortKind::BV, 8));
  }
  /** Expects op to be refused on x and y, in either order */
  void expect_refused(Op::Kind op, const Term & x, const Term & y)
  {
    SCOPED_TRACE(to_string(op));
    EXPECT_THROW(s->make_term(op, x, y), IncorrectUsageException);
    EXPECT_THROW(s->make_term(op, y, x), IncorrectUsageException);
  }
  SmtSolver s;
  Term b;
  Term i;
  Term v4;
  Term v8;
};

// MathSAT has none of the operators below, so each is built from several
// calls, the first of which already fails.

TEST_F(MsatIllSorted, CoreOperators)
{
  for (Op::Kind op : { Op::Xor, Op::Implies, Op::Distinct })
  {
    expect_refused(op, b, v4);
  }
}

TEST_F(MsatIllSorted, ArithmeticOperators)
{
  for (Op::Kind op : { Op::Minus, Op::Lt, Op::Gt, Op::IntDiv, Op::Mod })
  {
    expect_refused(op, i, v4);
    expect_refused(op, i, b);
  }
  for (Op::Kind op : { Op::Abs, Op::Is_Int })
  {
    SCOPED_TRACE(to_string(op));
    EXPECT_THROW(s->make_term(op, v4), IncorrectUsageException);
    EXPECT_THROW(s->make_term(op, b), IncorrectUsageException);
  }
}

TEST_F(MsatIllSorted, BitVectorOperators)
{
  for (Op::Kind op : { Op::BVNand,
                       Op::BVNor,
                       Op::BVXnor,
                       Op::BVSmod,
                       Op::BVUgt,
                       Op::BVUge,
                       Op::BVSgt,
                       Op::BVSge })
  {
    expect_refused(op, v4, v8);
    expect_refused(op, v4, b);
    expect_refused(op, v4, i);
  }
}

TEST_F(MsatIllSorted, FunctionAsArgument)
{
  Sort boolsort = b->get_sort();
  Term f = s->make_symbol(
      "f", s->make_sort(SortKind::FUNCTION, SortVec{ boolsort, boolsort }));
  EXPECT_THROW(s->make_term(Op::Not, f), IncorrectUsageException);
  EXPECT_THROW(s->make_term(Op::Apply, f, f), IncorrectUsageException);
  EXPECT_THROW(s->make_term(Op::Ite, b, f, f), IncorrectUsageException);
  expect_refused(Op::And, b, f);
  expect_refused(Op::Equal, b, f);
}

TEST_F(MsatIllSorted, FunctionAppliedToWrongNumberOfArguments)
{
  Sort bv4 = v4->get_sort();
  Term f = s->make_symbol(
      "f", s->make_sort(SortKind::FUNCTION, SortVec{ bv4, bv4, bv4 }));
  EXPECT_THROW(s->make_term(Op::Apply, f, v4), IncorrectUsageException);
  EXPECT_NO_THROW(s->make_term(Op::Apply, f, v4, v4));
  EXPECT_THROW(s->make_term(Op::Apply, TermVec{ f, v4, v4, v4 }),
               IncorrectUsageException);
}

TEST_F(MsatIllSorted, ConstantArrayOfWrongElement)
{
  Sort bv4 = v4->get_sort();
  Sort arrsort = s->make_sort(SortKind::ARRAY, bv4, bv4);
  Term f = s->make_symbol(
      "f", s->make_sort(SortKind::FUNCTION, SortVec{ bv4, bv4 }));
  EXPECT_THROW(s->make_term(v8, arrsort), IncorrectUsageException);
  EXPECT_THROW(s->make_term(b, arrsort), IncorrectUsageException);
  EXPECT_THROW(s->make_term(f, arrsort), IncorrectUsageException);
}

}  // namespace

}  // namespace smt::tests
