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

namespace smt::tests {

namespace {

class OpRoundTripTests : public testing::Test,
                         public testing::WithParamInterface<SolverConfiguration>
{
 protected:
  void SetUp() override
  {
    s = create_solver(GetParam());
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

  SmtSolver s;
  Sort boolsort;
  Term p, q, r;
};

GTEST_ALLOW_UNINSTANTIATED_PARAMETERIZED_TEST(BoolRoundTripTests);
class BoolRoundTripTests : public OpRoundTripTests
{
};

GTEST_ALLOW_UNINSTANTIATED_PARAMETERIZED_TEST(BVRoundTripTests);
class BVRoundTripTests : public OpRoundTripTests
{
 protected:
  void SetUp() override
  {
    OpRoundTripTests::SetUp();
    bvsort = s->make_sort(SortKind::BV, 4);
    x = s->make_symbol("x", bvsort);
    y = s->make_symbol("y", bvsort);
  }
  Sort bvsort;
  Term x, y;
};

GTEST_ALLOW_UNINSTANTIATED_PARAMETERIZED_TEST(IntRoundTripTests);
class IntRoundTripTests : public OpRoundTripTests
{
 protected:
  void SetUp() override
  {
    OpRoundTripTests::SetUp();
    intsort = s->make_sort(SortKind::INT);
    a = s->make_symbol("a", intsort);
    b = s->make_symbol("b", intsort);
  }
  Sort intsort;
  Term a, b;
};

GTEST_ALLOW_UNINSTANTIATED_PARAMETERIZED_TEST(RealRoundTripTests);
class RealRoundTripTests : public OpRoundTripTests
{
 protected:
  void SetUp() override
  {
    OpRoundTripTests::SetUp();
    intsort = s->make_sort(SortKind::INT);
    a = s->make_symbol("a", intsort);
    Sort realsort = s->make_sort(SortKind::REAL);
    u = s->make_symbol("u", realsort);
    v = s->make_symbol("v", realsort);
  }
  Sort intsort;
  Term a, u, v;
};

GTEST_ALLOW_UNINSTANTIATED_PARAMETERIZED_TEST(IntBVRoundTripTests);
class IntBVRoundTripTests : public OpRoundTripTests
{
 protected:
  void SetUp() override
  {
    OpRoundTripTests::SetUp();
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

GTEST_ALLOW_UNINSTANTIATED_PARAMETERIZED_TEST(ArrayRoundTripTests);
class ArrayRoundTripTests : public OpRoundTripTests
{
 protected:
  void SetUp() override
  {
    OpRoundTripTests::SetUp();
    bvsort = s->make_sort(SortKind::BV, 4);
    x = s->make_symbol("x", bvsort);
    y = s->make_symbol("y", bvsort);
    arr = s->make_symbol("arr", s->make_sort(SortKind::ARRAY, bvsort, bvsort));
  }
  Sort bvsort;
  Term x, y, arr;
};

GTEST_ALLOW_UNINSTANTIATED_PARAMETERIZED_TEST(FunRoundTripTests);
class FunRoundTripTests : public OpRoundTripTests
{
 protected:
  void SetUp() override
  {
    OpRoundTripTests::SetUp();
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

GTEST_ALLOW_UNINSTANTIATED_PARAMETERIZED_TEST(QuantifierRoundTripTests);
class QuantifierRoundTripTests : public OpRoundTripTests
{
 protected:
  void SetUp() override
  {
    OpRoundTripTests::SetUp();
    bvsort = s->make_sort(SortKind::BV, 4);
    x = s->make_symbol("x", bvsort);
    i = s->make_param("i", bvsort);
    j = s->make_param("j", bvsort);
  }
  Sort bvsort;
  Term x, i, j;
};

TEST_P(BoolRoundTripTests, Equal)
{
  expect_round_trip(s->make_term(Op::Equal, p, q));
}

TEST_P(BoolRoundTripTests, And)
{
  expect_round_trip(s->make_term(Op::And, p, q));
}

TEST_P(BoolRoundTripTests, Or)
{
  expect_round_trip(s->make_term(Op::Or, p, q));
}

TEST_P(BoolRoundTripTests, Xor)
{
  expect_round_trip(s->make_term(Op::Xor, p, q));
}

TEST_P(BoolRoundTripTests, Not) { expect_round_trip(s->make_term(Op::Not, p)); }

TEST_P(BoolRoundTripTests, Implies)
{
  expect_round_trip(s->make_term(Op::Implies, p, q));
}

TEST_P(BoolRoundTripTests, Ite)
{
  expect_round_trip(s->make_term(Op::Ite, p, q, r));
}

TEST_P(BoolRoundTripTests, Distinct)
{
  expect_round_trip(s->make_term(Op::Distinct, p, q));
}

TEST_P(BVRoundTripTests, BVNot)
{
  expect_round_trip(s->make_term(Op::BVNot, x));
}

TEST_P(BVRoundTripTests, BVNeg)
{
  expect_round_trip(s->make_term(Op::BVNeg, x));
}

TEST_P(BVRoundTripTests, BVAnd)
{
  expect_round_trip(s->make_term(Op::BVAnd, x, y));
}

TEST_P(BVRoundTripTests, BVOr)
{
  expect_round_trip(s->make_term(Op::BVOr, x, y));
}

TEST_P(BVRoundTripTests, BVXor)
{
  expect_round_trip(s->make_term(Op::BVXor, x, y));
}

TEST_P(BVRoundTripTests, BVNand)
{
  expect_round_trip(s->make_term(Op::BVNand, x, y));
}

TEST_P(BVRoundTripTests, BVNor)
{
  expect_round_trip(s->make_term(Op::BVNor, x, y));
}

TEST_P(BVRoundTripTests, BVXnor)
{
  expect_round_trip(s->make_term(Op::BVXnor, x, y));
}

TEST_P(BVRoundTripTests, BVComp)
{
  expect_round_trip(s->make_term(Op::BVComp, x, y));
}

TEST_P(BVRoundTripTests, BVAdd)
{
  expect_round_trip(s->make_term(Op::BVAdd, x, y));
}

TEST_P(BVRoundTripTests, BVSub)
{
  expect_round_trip(s->make_term(Op::BVSub, x, y));
}

TEST_P(BVRoundTripTests, BVMul)
{
  expect_round_trip(s->make_term(Op::BVMul, x, y));
}

TEST_P(BVRoundTripTests, BVUdiv)
{
  expect_round_trip(s->make_term(Op::BVUdiv, x, y));
}

TEST_P(BVRoundTripTests, BVSdiv)
{
  expect_round_trip(s->make_term(Op::BVSdiv, x, y));
}

TEST_P(BVRoundTripTests, BVUrem)
{
  expect_round_trip(s->make_term(Op::BVUrem, x, y));
}

TEST_P(BVRoundTripTests, BVSrem)
{
  expect_round_trip(s->make_term(Op::BVSrem, x, y));
}

TEST_P(BVRoundTripTests, BVSmod)
{
  expect_round_trip(s->make_term(Op::BVSmod, x, y));
}

TEST_P(BVRoundTripTests, BVShl)
{
  expect_round_trip(s->make_term(Op::BVShl, x, y));
}

TEST_P(BVRoundTripTests, BVAshr)
{
  expect_round_trip(s->make_term(Op::BVAshr, x, y));
}

TEST_P(BVRoundTripTests, BVLshr)
{
  expect_round_trip(s->make_term(Op::BVLshr, x, y));
}

TEST_P(BVRoundTripTests, BVUlt)
{
  expect_round_trip(s->make_term(Op::BVUlt, x, y));
}

TEST_P(BVRoundTripTests, BVUle)
{
  expect_round_trip(s->make_term(Op::BVUle, x, y));
}

TEST_P(BVRoundTripTests, BVUgt)
{
  expect_round_trip(s->make_term(Op::BVUgt, x, y));
}

TEST_P(BVRoundTripTests, BVUge)
{
  expect_round_trip(s->make_term(Op::BVUge, x, y));
}

TEST_P(BVRoundTripTests, BVSlt)
{
  expect_round_trip(s->make_term(Op::BVSlt, x, y));
}

TEST_P(BVRoundTripTests, BVSle)
{
  expect_round_trip(s->make_term(Op::BVSle, x, y));
}

TEST_P(BVRoundTripTests, BVSgt)
{
  expect_round_trip(s->make_term(Op::BVSgt, x, y));
}

TEST_P(BVRoundTripTests, BVSge)
{
  expect_round_trip(s->make_term(Op::BVSge, x, y));
}

TEST_P(BVRoundTripTests, Concat)
{
  expect_round_trip(s->make_term(Op::Concat, x, y));
}

TEST_P(BVRoundTripTests, Extract)
{
  expect_round_trip(s->make_term(Op(Op::Extract, 2, 1), x));
}

TEST_P(BVRoundTripTests, ZeroExtend)
{
  expect_round_trip(s->make_term(Op(Op::Zero_Extend, 2), x));
}

TEST_P(BVRoundTripTests, SignExtend)
{
  expect_round_trip(s->make_term(Op(Op::Sign_Extend, 2), x));
}

TEST_P(BVRoundTripTests, Repeat)
{
  expect_round_trip(s->make_term(Op(Op::Repeat, 2), x));
}

TEST_P(BVRoundTripTests, RotateLeft)
{
  expect_round_trip(s->make_term(Op(Op::Rotate_Left, 2), x));
}

TEST_P(BVRoundTripTests, RotateRight)
{
  expect_round_trip(s->make_term(Op(Op::Rotate_Right, 2), x));
}

TEST_P(BVRoundTripTests, SumOfProduct)
{
  expect_round_trip(s->make_term(Op::BVAdd, x, s->make_term(Op::BVMul, y, x)));
}

TEST_P(BVRoundTripTests, Square)
{
  expect_round_trip(s->make_term(Op::BVMul, x, x));
}

TEST_P(BVRoundTripTests, Cube)
{
  expect_round_trip(s->make_term(Op::BVMul, x, s->make_term(Op::BVMul, x, x)));
}

TEST_P(BVRoundTripTests, ProductOfSquare)
{
  expect_round_trip(s->make_term(Op::BVMul, y, s->make_term(Op::BVMul, x, x)));
}

TEST_P(IntRoundTripTests, Plus)
{
  expect_round_trip(s->make_term(Op::Plus, a, b));
}

TEST_P(IntRoundTripTests, Minus)
{
  expect_round_trip(s->make_term(Op::Minus, a, b));
}

TEST_P(IntRoundTripTests, Negate)
{
  expect_round_trip(s->make_term(Op::Negate, a));
}

TEST_P(IntRoundTripTests, Mult)
{
  expect_round_trip(s->make_term(Op::Mult, a, b));
}

TEST_P(IntRoundTripTests, IntDiv)
{
  expect_round_trip(s->make_term(Op::IntDiv, a, b));
}

TEST_P(IntRoundTripTests, Mod)
{
  expect_round_trip(s->make_term(Op::Mod, a, b));
}

TEST_P(IntRoundTripTests, Divisible)
{
  expect_round_trip(s->make_term(Op(Op::Divisible, 3), a));
}

TEST_P(IntRoundTripTests, DivisibleWithConstant)
{
  // MathSAT keeps the constant apart, as the congruence a = 2 mod 3
  expect_round_trip(
      s->make_term(Op(Op::Divisible, 3),
                   s->make_term(Op::Minus, a, s->make_term(2, intsort))));
}

TEST_P(IntRoundTripTests, Abs) { expect_round_trip(s->make_term(Op::Abs, a)); }

TEST_P(IntRoundTripTests, Pow)
{
  expect_round_trip(s->make_term(Op::Pow, a, s->make_term(4, intsort)));
}

TEST_P(IntRoundTripTests, Lt) { expect_round_trip(s->make_term(Op::Lt, a, b)); }

TEST_P(IntRoundTripTests, Le) { expect_round_trip(s->make_term(Op::Le, a, b)); }

TEST_P(IntRoundTripTests, Gt) { expect_round_trip(s->make_term(Op::Gt, a, b)); }

TEST_P(IntRoundTripTests, Ge) { expect_round_trip(s->make_term(Op::Ge, a, b)); }

TEST_P(IntRoundTripTests, ScaledSum)
{
  expect_round_trip(s->make_term(
      Op::Plus, s->make_term(Op::Mult, s->make_term(2, intsort), a), b));
}

TEST_P(IntRoundTripTests, ScaledTerm)
{
  expect_round_trip(s->make_term(Op::Mult, s->make_term(-1, intsort), b));
}

TEST_P(IntRoundTripTests, ConstantSummand)
{
  expect_round_trip(s->make_term(Op::Plus, a, s->make_term(2, intsort)));
}

TEST_P(RealRoundTripTests, Div)
{
  expect_round_trip(s->make_term(Op::Div, u, v));
}

TEST_P(RealRoundTripTests, ToReal)
{
  Term t = s->make_term(Op::To_Real, a);
  if (t == a)
  {
    GTEST_SKIP() << "the solver treats Int as a subtype of Real, so " << t
                 << " is its own argument";
  }
  expect_round_trip(t);
}

TEST_P(RealRoundTripTests, ToInt)
{
  expect_round_trip(s->make_term(Op::To_Int, u));
}

TEST_P(RealRoundTripTests, IsInt)
{
  expect_round_trip(s->make_term(Op::Is_Int, u));
}

TEST_P(IntBVRoundTripTests, UBVToInt)
{
  expect_round_trip(s->make_term(Op::UBV_To_Int, x));
}

TEST_P(IntBVRoundTripTests, SBVToInt)
{
  expect_round_trip(s->make_term(Op::SBV_To_Int, x));
}

TEST_P(IntBVRoundTripTests, IntToBV)
{
  expect_round_trip(s->make_term(Op(Op::Int_To_BV, 4), a));
}

TEST_P(ArrayRoundTripTests, Select)
{
  expect_round_trip(s->make_term(Op::Select, arr, x));
}

TEST_P(ArrayRoundTripTests, Store)
{
  expect_round_trip(s->make_term(Op::Store, arr, x, y));
}

TEST_P(FunRoundTripTests, ApplyUnary)
{
  expect_round_trip(s->make_term(Op::Apply, f, x));
}

TEST_P(FunRoundTripTests, ApplyBinary)
{
  expect_round_trip(s->make_term(Op::Apply, g, x, y));
}

TEST_P(QuantifierRoundTripTests, Forall)
{
  expect_round_trip(s->make_term(Op::Forall, i, s->make_term(Op::BVUle, i, x)));
}

TEST_P(QuantifierRoundTripTests, Exists)
{
  expect_round_trip(s->make_term(Op::Exists, i, s->make_term(Op::BVUle, i, x)));
}

TEST_P(QuantifierRoundTripTests, ForallTwoParams)
{
  Term body = s->make_term(Op::BVUle, s->make_term(Op::BVAdd, i, j), x);
  expect_round_trip(s->make_term(Op::Forall, { i, j, body }));
}

INSTANTIATE_TEST_SUITE_P(
    ,
    BoolRoundTripTests,
    testing::ValuesIn(filter_solver_configurations_with_generic(
        { SolverAttribute::TERMITER })),
    ConfigName());

INSTANTIATE_TEST_SUITE_P(
    ,
    BVRoundTripTests,
    testing::ValuesIn(filter_solver_configurations_with_generic(
        { SolverAttribute::TERMITER, SolverAttribute::THEORY_BV })),
    ConfigName());

INSTANTIATE_TEST_SUITE_P(
    ,
    IntRoundTripTests,
    testing::ValuesIn(filter_solver_configurations_with_generic(
        { SolverAttribute::TERMITER, SolverAttribute::THEORY_INT })),
    ConfigName());

INSTANTIATE_TEST_SUITE_P(
    ,
    RealRoundTripTests,
    testing::ValuesIn(filter_solver_configurations_with_generic(
        { SolverAttribute::TERMITER,
          SolverAttribute::THEORY_INT,
          SolverAttribute::THEORY_REAL })),
    ConfigName());

INSTANTIATE_TEST_SUITE_P(
    ,
    IntBVRoundTripTests,
    testing::ValuesIn(filter_solver_configurations_with_generic(
        { SolverAttribute::TERMITER,
          SolverAttribute::THEORY_INT,
          SolverAttribute::THEORY_BV })),
    ConfigName());

INSTANTIATE_TEST_SUITE_P(
    ,
    ArrayRoundTripTests,
    testing::ValuesIn(filter_solver_configurations_with_generic(
        { SolverAttribute::TERMITER, SolverAttribute::THEORY_BV })),
    ConfigName());

INSTANTIATE_TEST_SUITE_P(
    ,
    FunRoundTripTests,
    testing::ValuesIn(filter_solver_configurations_with_generic(
        { SolverAttribute::TERMITER, SolverAttribute::THEORY_BV })),
    ConfigName());

INSTANTIATE_TEST_SUITE_P(
    ,
    QuantifierRoundTripTests,
    testing::ValuesIn(filter_solver_configurations_with_generic(
        { SolverAttribute::TERMITER,
          SolverAttribute::THEORY_BV,
          SolverAttribute::QUANTIFIERS })),
    ConfigName());

}  // namespace

}  // namespace smt::tests
