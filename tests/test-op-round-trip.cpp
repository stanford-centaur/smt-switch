/*!
 * \file test-op-round-trip.cpp
 * \brief Checks that a term can be rebuilt from its op and children
 * \author Áron Ricardo Perez-Lopez
 * \date 2026
 * \copyright See the LICENSE file in the top-level source directory.
 *
 * Walkers and the term translator take a term apart with get_op() and its
 * children, and build it again with make_term. Each check builds one
 * operator's term and expects that to give back the same term.
 */
#include <gtest/gtest.h>

#include <memory>
#include <string>
#include <unordered_set>
#include <vector>

#include "available_solvers.h"
#include "smt-switch/ops.h"
#include "smt-switch/smt_defs.h"
#include "smt-switch/solver.h"
#include "smt-switch/solver_enums.h"
#include "smt-switch/sort.h"
#include "smt-switch/term.h"
#include "solver_test.h"

namespace smt::tests {

namespace {

class OpRoundTripTest : public SolverTest
{
 protected:
  void SetUp() override
  {
    SolverTest::SetUp();
    boolsort = s->make_sort(SortKind::BOOL);
    p = s->make_symbol("p", boolsort);
    q = s->make_symbol("q", boolsort);
    r = s->make_symbol("r", boolsort);
  }

  /** Expects t to be rebuilt from its op and children, none of them t. */
  void expect_round_trip(const Term & t)
  {
    Op op = t->get_op();
    ASSERT_FALSE(op.is_null()) << t;
    const TermVec children = t->get_children();
    ASSERT_FALSE(children.empty()) << t;
    for (const Term & child : children)
    {
      EXPECT_NE(child, t) << t << " is its own child";
    }
    Term rebuilt = s->make_term(op, children);
    EXPECT_EQ(rebuilt, t) << t << " read back as " << op << " over "
                          << children.size() << " children, giving " << rebuilt;
  }

  Sort boolsort;
  Term p, q, r;
};

GTEST_ALLOW_UNINSTANTIATED_PARAMETERIZED_TEST(BoolRoundTripTest);
class BoolRoundTripTest : public OpRoundTripTest
{
};

GTEST_ALLOW_UNINSTANTIATED_PARAMETERIZED_TEST(BVRoundTripTest);
class BVRoundTripTest : public OpRoundTripTest
{
 protected:
  void SetUp() override
  {
    OpRoundTripTest::SetUp();
    bvsort = s->make_sort(SortKind::BV, 4);
    x = s->make_symbol("x", bvsort);
    y = s->make_symbol("y", bvsort);
  }
  Sort bvsort;
  Term x, y;
};

GTEST_ALLOW_UNINSTANTIATED_PARAMETERIZED_TEST(IntRoundTripTest);
class IntRoundTripTest : public OpRoundTripTest
{
 protected:
  void SetUp() override
  {
    OpRoundTripTest::SetUp();
    intsort = s->make_sort(SortKind::INT);
    a = s->make_symbol("a", intsort);
    b = s->make_symbol("b", intsort);
  }
  Sort intsort;
  Term a, b;
};

GTEST_ALLOW_UNINSTANTIATED_PARAMETERIZED_TEST(RealRoundTripTest);
class RealRoundTripTest : public OpRoundTripTest
{
 protected:
  void SetUp() override
  {
    OpRoundTripTest::SetUp();
    intsort = s->make_sort(SortKind::INT);
    a = s->make_symbol("a", intsort);
    Sort realsort = s->make_sort(SortKind::REAL);
    u = s->make_symbol("u", realsort);
    v = s->make_symbol("v", realsort);
  }
  Sort intsort;
  Term a, u, v;
};

GTEST_ALLOW_UNINSTANTIATED_PARAMETERIZED_TEST(IntBVRoundTripTest);
class IntBVRoundTripTest : public OpRoundTripTest
{
 protected:
  void SetUp() override
  {
    OpRoundTripTest::SetUp();
    if (GetParam().solver_kind == solvers::YICES2)
    {
      GTEST_SKIP() << "Yices2 has no conversion between Int and bit-vectors, "
                      "so it can only apply one to a value";
    }
    intsort = s->make_sort(SortKind::INT);
    a = s->make_symbol("a", intsort);
    bvsort = s->make_sort(SortKind::BV, 4);
    x = s->make_symbol("x", bvsort);
  }
  Sort intsort, bvsort;
  Term a, x;
};

GTEST_ALLOW_UNINSTANTIATED_PARAMETERIZED_TEST(ArrayRoundTripTest);
class ArrayRoundTripTest : public OpRoundTripTest
{
 protected:
  void SetUp() override
  {
    OpRoundTripTest::SetUp();
    bvsort = s->make_sort(SortKind::BV, 4);
    x = s->make_symbol("x", bvsort);
    y = s->make_symbol("y", bvsort);
    arr = s->make_symbol("arr", s->make_sort(SortKind::ARRAY, bvsort, bvsort));
  }
  Sort bvsort;
  Term x, y, arr;
};

GTEST_ALLOW_UNINSTANTIATED_PARAMETERIZED_TEST(FunRoundTripTest);
class FunRoundTripTest : public OpRoundTripTest
{
 protected:
  void SetUp() override
  {
    OpRoundTripTest::SetUp();
    bvsort = s->make_sort(SortKind::BV, 4);
    x = s->make_symbol("x", bvsort);
    y = s->make_symbol("y", bvsort);
    f = s->make_symbol(
        "f", s->make_sort(SortKind::FUNCTION, SortVec{ bvsort, bvsort }));
    g = s->make_symbol(
        "g",
        s->make_sort(SortKind::FUNCTION, SortVec{ bvsort, bvsort, boolsort }));
  }
  Sort bvsort;
  Term x, y, f, g;
};

GTEST_ALLOW_UNINSTANTIATED_PARAMETERIZED_TEST(QuantifierRoundTripTest);
class QuantifierRoundTripTest : public OpRoundTripTest
{
 protected:
  void SetUp() override
  {
    OpRoundTripTest::SetUp();
    bvsort = s->make_sort(SortKind::BV, 4);
    x = s->make_symbol("x", bvsort);
    i = s->make_param("i", bvsort);
    j = s->make_param("j", bvsort);
  }
  Sort bvsort;
  Term x, i, j;
};

TEST_P(BoolRoundTripTest, Equal)
{
  expect_round_trip(s->make_term(Op::Equal, p, q));
}

TEST_P(BoolRoundTripTest, And)
{
  expect_round_trip(s->make_term(Op::And, p, q));
}

TEST_P(BoolRoundTripTest, Or) { expect_round_trip(s->make_term(Op::Or, p, q)); }

TEST_P(BoolRoundTripTest, Xor)
{
  expect_round_trip(s->make_term(Op::Xor, p, q));
}

TEST_P(BoolRoundTripTest, Not) { expect_round_trip(s->make_term(Op::Not, p)); }

TEST_P(BoolRoundTripTest, Implies)
{
  expect_round_trip(s->make_term(Op::Implies, p, q));
}

TEST_P(BoolRoundTripTest, Ite)
{
  expect_round_trip(s->make_term(Op::Ite, p, q, r));
}

TEST_P(BoolRoundTripTest, Distinct)
{
  expect_round_trip(s->make_term(Op::Distinct, p, q));
}

TEST_P(BVRoundTripTest, BVNot)
{
  expect_round_trip(s->make_term(Op::BVNot, x));
}

TEST_P(BVRoundTripTest, BVNeg)
{
  expect_round_trip(s->make_term(Op::BVNeg, x));
}

TEST_P(BVRoundTripTest, BVAnd)
{
  expect_round_trip(s->make_term(Op::BVAnd, x, y));
}

TEST_P(BVRoundTripTest, BVOr)
{
  expect_round_trip(s->make_term(Op::BVOr, x, y));
}

TEST_P(BVRoundTripTest, BVXor)
{
  expect_round_trip(s->make_term(Op::BVXor, x, y));
}

TEST_P(BVRoundTripTest, BVNand)
{
  expect_round_trip(s->make_term(Op::BVNand, x, y));
}

TEST_P(BVRoundTripTest, BVNor)
{
  expect_round_trip(s->make_term(Op::BVNor, x, y));
}

TEST_P(BVRoundTripTest, BVXnor)
{
  expect_round_trip(s->make_term(Op::BVXnor, x, y));
}

TEST_P(BVRoundTripTest, BVComp)
{
  expect_round_trip(s->make_term(Op::BVComp, x, y));
}

TEST_P(BVRoundTripTest, BVAdd)
{
  expect_round_trip(s->make_term(Op::BVAdd, x, y));
}

TEST_P(BVRoundTripTest, BVSub)
{
  expect_round_trip(s->make_term(Op::BVSub, x, y));
}

TEST_P(BVRoundTripTest, BVMul)
{
  expect_round_trip(s->make_term(Op::BVMul, x, y));
}

TEST_P(BVRoundTripTest, BVUdiv)
{
  expect_round_trip(s->make_term(Op::BVUdiv, x, y));
}

TEST_P(BVRoundTripTest, BVSdiv)
{
  expect_round_trip(s->make_term(Op::BVSdiv, x, y));
}

TEST_P(BVRoundTripTest, BVUrem)
{
  expect_round_trip(s->make_term(Op::BVUrem, x, y));
}

TEST_P(BVRoundTripTest, BVSrem)
{
  expect_round_trip(s->make_term(Op::BVSrem, x, y));
}

TEST_P(BVRoundTripTest, BVSmod)
{
  expect_round_trip(s->make_term(Op::BVSmod, x, y));
}

TEST_P(BVRoundTripTest, BVShl)
{
  expect_round_trip(s->make_term(Op::BVShl, x, y));
}

TEST_P(BVRoundTripTest, BVAshr)
{
  expect_round_trip(s->make_term(Op::BVAshr, x, y));
}

TEST_P(BVRoundTripTest, BVLshr)
{
  expect_round_trip(s->make_term(Op::BVLshr, x, y));
}

TEST_P(BVRoundTripTest, BVUlt)
{
  expect_round_trip(s->make_term(Op::BVUlt, x, y));
}

TEST_P(BVRoundTripTest, BVUle)
{
  expect_round_trip(s->make_term(Op::BVUle, x, y));
}

TEST_P(BVRoundTripTest, BVUgt)
{
  expect_round_trip(s->make_term(Op::BVUgt, x, y));
}

TEST_P(BVRoundTripTest, BVUge)
{
  expect_round_trip(s->make_term(Op::BVUge, x, y));
}

TEST_P(BVRoundTripTest, BVSlt)
{
  expect_round_trip(s->make_term(Op::BVSlt, x, y));
}

TEST_P(BVRoundTripTest, BVSle)
{
  expect_round_trip(s->make_term(Op::BVSle, x, y));
}

TEST_P(BVRoundTripTest, BVSgt)
{
  expect_round_trip(s->make_term(Op::BVSgt, x, y));
}

TEST_P(BVRoundTripTest, BVSge)
{
  expect_round_trip(s->make_term(Op::BVSge, x, y));
}

TEST_P(BVRoundTripTest, Concat)
{
  expect_round_trip(s->make_term(Op::Concat, x, y));
}

TEST_P(BVRoundTripTest, Extract)
{
  expect_round_trip(s->make_term(Op(Op::Extract, 2, 1), x));
}

TEST_P(BVRoundTripTest, ZeroExtend)
{
  expect_round_trip(s->make_term(Op(Op::Zero_Extend, 2), x));
}

TEST_P(BVRoundTripTest, SignExtend)
{
  expect_round_trip(s->make_term(Op(Op::Sign_Extend, 2), x));
}

TEST_P(BVRoundTripTest, Repeat)
{
  expect_round_trip(s->make_term(Op(Op::Repeat, 2), x));
}

TEST_P(BVRoundTripTest, RotateLeft)
{
  expect_round_trip(s->make_term(Op(Op::Rotate_Left, 2), x));
}

TEST_P(BVRoundTripTest, RotateRight)
{
  expect_round_trip(s->make_term(Op(Op::Rotate_Right, 2), x));
}

TEST_P(BVRoundTripTest, SumOfProduct)
{
  expect_round_trip(s->make_term(Op::BVAdd, x, s->make_term(Op::BVMul, y, x)));
}

TEST_P(BVRoundTripTest, Square)
{
  expect_round_trip(s->make_term(Op::BVMul, x, x));
}

TEST_P(BVRoundTripTest, Cube)
{
  expect_round_trip(s->make_term(Op::BVMul, x, s->make_term(Op::BVMul, x, x)));
}

TEST_P(BVRoundTripTest, ProductOfSquare)
{
  expect_round_trip(s->make_term(Op::BVMul, y, s->make_term(Op::BVMul, x, x)));
}

TEST_P(IntRoundTripTest, Plus)
{
  expect_round_trip(s->make_term(Op::Plus, a, b));
}

TEST_P(IntRoundTripTest, Minus)
{
  expect_round_trip(s->make_term(Op::Minus, a, b));
}

TEST_P(IntRoundTripTest, Negate)
{
  expect_round_trip(s->make_term(Op::Negate, a));
}

TEST_P(IntRoundTripTest, Mult)
{
  expect_round_trip(s->make_term(Op::Mult, a, b));
}

TEST_P(IntRoundTripTest, IntDiv)
{
  expect_round_trip(s->make_term(Op::IntDiv, a, b));
}

TEST_P(IntRoundTripTest, Mod)
{
  expect_round_trip(s->make_term(Op::Mod, a, b));
}

TEST_P(IntRoundTripTest, Divisible)
{
  expect_round_trip(s->make_term(Op(Op::Divisible, 3), a));
}

TEST_P(IntRoundTripTest, DivisibleWithConstant)
{
  // MathSAT keeps the constant apart, as the congruence a = 2 mod 3
  expect_round_trip(
      s->make_term(Op(Op::Divisible, 3),
                   s->make_term(Op::Minus, a, s->make_term(2, intsort))));
}

TEST_P(IntRoundTripTest, Abs) { expect_round_trip(s->make_term(Op::Abs, a)); }

TEST_P(IntRoundTripTest, Pow)
{
  expect_round_trip(s->make_term(Op::Pow, a, s->make_term(4, intsort)));
}

TEST_P(IntRoundTripTest, Lt) { expect_round_trip(s->make_term(Op::Lt, a, b)); }

TEST_P(IntRoundTripTest, Le) { expect_round_trip(s->make_term(Op::Le, a, b)); }

TEST_P(IntRoundTripTest, Gt) { expect_round_trip(s->make_term(Op::Gt, a, b)); }

TEST_P(IntRoundTripTest, Ge) { expect_round_trip(s->make_term(Op::Ge, a, b)); }

TEST_P(IntRoundTripTest, ScaledSum)
{
  expect_round_trip(s->make_term(
      Op::Plus, s->make_term(Op::Mult, s->make_term(2, intsort), a), b));
}

TEST_P(IntRoundTripTest, ScaledTerm)
{
  expect_round_trip(s->make_term(Op::Mult, s->make_term(-1, intsort), b));
}

TEST_P(IntRoundTripTest, ConstantSummand)
{
  expect_round_trip(s->make_term(Op::Plus, a, s->make_term(2, intsort)));
}

TEST_P(RealRoundTripTest, Div)
{
  expect_round_trip(s->make_term(Op::Div, u, v));
}

TEST_P(RealRoundTripTest, ToReal)
{
  Term t = s->make_term(Op::To_Real, a);
  if (t == a)
  {
    GTEST_SKIP() << "the solver treats Int as a subtype of Real, so " << t
                 << " is its own argument";
  }
  expect_round_trip(t);
}

TEST_P(RealRoundTripTest, ToInt)
{
  expect_round_trip(s->make_term(Op::To_Int, u));
}

TEST_P(RealRoundTripTest, IsInt)
{
  expect_round_trip(s->make_term(Op::Is_Int, u));
}

TEST_P(IntBVRoundTripTest, UBVToInt)
{
  expect_round_trip(s->make_term(Op::UBV_To_Int, x));
}

TEST_P(IntBVRoundTripTest, SBVToInt)
{
  expect_round_trip(s->make_term(Op::SBV_To_Int, x));
}

TEST_P(IntBVRoundTripTest, IntToBV)
{
  expect_round_trip(s->make_term(Op(Op::Int_To_BV, 4), a));
}

TEST_P(ArrayRoundTripTest, Select)
{
  expect_round_trip(s->make_term(Op::Select, arr, x));
}

TEST_P(ArrayRoundTripTest, Store)
{
  expect_round_trip(s->make_term(Op::Store, arr, x, y));
}

TEST_P(FunRoundTripTest, ApplyUnary)
{
  expect_round_trip(s->make_term(Op::Apply, f, x));
}

TEST_P(FunRoundTripTest, ApplyBinary)
{
  expect_round_trip(s->make_term(Op::Apply, g, x, y));
}

TEST_P(QuantifierRoundTripTest, Forall)
{
  expect_round_trip(s->make_term(Op::Forall, i, s->make_term(Op::BVUle, i, x)));
}

TEST_P(QuantifierRoundTripTest, Exists)
{
  expect_round_trip(s->make_term(Op::Exists, i, s->make_term(Op::BVUle, i, x)));
}

TEST_P(QuantifierRoundTripTest, ForallTwoParams)
{
  Term body = s->make_term(Op::BVUle, s->make_term(Op::BVAdd, i, j), x);
  expect_round_trip(s->make_term(Op::Forall, { i, j, body }));
}

INSTANTIATE_TEST_SUITE_P(
    ,
    BoolRoundTripTest,
    testing::ValuesIn(filter_solver_configurations_with_generic(
        { SolverAttribute::TERMITER })),
    ConfigName());

INSTANTIATE_TEST_SUITE_P(
    ,
    BVRoundTripTest,
    testing::ValuesIn(filter_solver_configurations_with_generic(
        { SolverAttribute::TERMITER, SolverAttribute::THEORY_BV })),
    ConfigName());

INSTANTIATE_TEST_SUITE_P(
    ,
    IntRoundTripTest,
    testing::ValuesIn(filter_solver_configurations_with_generic(
        { SolverAttribute::TERMITER, SolverAttribute::THEORY_INT })),
    ConfigName());

INSTANTIATE_TEST_SUITE_P(
    ,
    RealRoundTripTest,
    testing::ValuesIn(filter_solver_configurations_with_generic(
        { SolverAttribute::TERMITER,
          SolverAttribute::THEORY_INT,
          SolverAttribute::THEORY_REAL })),
    ConfigName());

INSTANTIATE_TEST_SUITE_P(
    ,
    IntBVRoundTripTest,
    testing::ValuesIn(filter_solver_configurations_with_generic(
        { SolverAttribute::TERMITER,
          SolverAttribute::THEORY_INT,
          SolverAttribute::THEORY_BV })),
    ConfigName());

INSTANTIATE_TEST_SUITE_P(
    ,
    ArrayRoundTripTest,
    testing::ValuesIn(filter_solver_configurations_with_generic(
        { SolverAttribute::TERMITER, SolverAttribute::THEORY_BV })),
    ConfigName());

INSTANTIATE_TEST_SUITE_P(
    ,
    FunRoundTripTest,
    testing::ValuesIn(filter_solver_configurations_with_generic(
        { SolverAttribute::TERMITER, SolverAttribute::THEORY_BV })),
    ConfigName());

INSTANTIATE_TEST_SUITE_P(
    ,
    QuantifierRoundTripTest,
    testing::ValuesIn(filter_solver_configurations_with_generic(
        { SolverAttribute::TERMITER,
          SolverAttribute::THEORY_BV,
          SolverAttribute::QUANTIFIERS })),
    ConfigName());

}  // namespace

}  // namespace smt::tests
