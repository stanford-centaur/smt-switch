/*!
 * \file test-op-definitions.cpp
 * \brief Checks that operators mean what their definitions say
 * \author Áron Ricardo Perez-Lopez
 * \date 2026
 * \copyright See the LICENSE file in the top-level source directory.
 *
 * Each check asserts that something the operator's definition says can fail,
 * usually its equality with a definition in terms of other operators, and
 * expects that to be unsatisfiable.
 */
#include <gtest/gtest.h>

#include <cstdint>
#include <string>
#include <unordered_set>
#include <vector>

#include "available_solvers.h"
#include "smt-switch/exceptions.h"
#include "smt-switch/ops.h"
#include "smt-switch/result.h"
#include "smt-switch/smt_defs.h"
#include "smt-switch/solver.h"
#include "smt-switch/sort.h"
#include "smt-switch/term.h"

namespace smt::tests {

namespace {

class OpDefinitionTests
    : public testing::Test,
      public testing::WithParamInterface<SolverConfiguration>
{
 protected:
  void SetUp() override
  {
    s = create_solver(GetParam());
    s->set_opt("incremental", "true");
  }

  /** Expects term and definition to be equal in every model */
  void expect_equivalent(const Term & term, const Term & definition)
  {
    // Not and Equal rather than Distinct, which is under test itself
    expect_valid(s->make_term(Op::Equal, term, definition));
  }

  /** Expects formula to hold in every model */
  void expect_valid(const Term & formula)
  {
    s->push();
    s->assert_formula(s->make_term(Op::Not, formula));
    EXPECT_TRUE(s->check_sat().is_unsat()) << formula << " can be false";
    s->pop();
  }

  SmtSolver s;
};

GTEST_ALLOW_UNINSTANTIATED_PARAMETERIZED_TEST(BoolOpDefinitionTests);
class BoolOpDefinitionTests : public OpDefinitionTests
{
 protected:
  void SetUp() override
  {
    OpDefinitionTests::SetUp();
    Sort boolsort = s->make_sort(SortKind::BOOL);
    a = s->make_symbol("a", boolsort);
    b = s->make_symbol("b", boolsort);
    c = s->make_symbol("c", boolsort);
  }
  Term a, b, c;
};

GTEST_ALLOW_UNINSTANTIATED_PARAMETERIZED_TEST(BVOpDefinitionTests);
class BVOpDefinitionTests : public OpDefinitionTests
{
 protected:
  void SetUp() override
  {
    OpDefinitionTests::SetUp();
    Sort bvsort = s->make_sort(SortKind::BV, 4);
    x = s->make_symbol("x", bvsort);
    y = s->make_symbol("y", bvsort);
  }
  Term x, y;
};

GTEST_ALLOW_UNINSTANTIATED_PARAMETERIZED_TEST(IntOpDefinitionTests);
class IntOpDefinitionTests : public OpDefinitionTests
{
 protected:
  void SetUp() override
  {
    OpDefinitionTests::SetUp();
    Sort intsort = s->make_sort(SortKind::INT);
    v = s->make_symbol("v", intsort);
    w = s->make_symbol("w", intsort);
    zero = s->make_term(0, intsort);
  }
  Term v, w, zero;
};

GTEST_ALLOW_UNINSTANTIATED_PARAMETERIZED_TEST(RealOpDefinitionTests);
class RealOpDefinitionTests : public OpDefinitionTests
{
};

TEST_P(BoolOpDefinitionTests, Xor)
{
  expect_equivalent(
      s->make_term(Op::Xor, a, b),
      s->make_term(Op::Or,
                   s->make_term(Op::And, a, s->make_term(Op::Not, b)),
                   s->make_term(Op::And, s->make_term(Op::Not, a), b)));
}

TEST_P(BoolOpDefinitionTests, Implies)
{
  expect_equivalent(
      s->make_term(Op::Implies, a, b),
      s->make_term(Op::Not,
                   s->make_term(Op::And, a, s->make_term(Op::Not, b))));
}

TEST_P(BoolOpDefinitionTests, Distinct)
{
  expect_equivalent(s->make_term(Op::Distinct, a, b),
                    s->make_term(Op::Not, s->make_term(Op::Equal, a, b)));
}

TEST_P(BoolOpDefinitionTests, Ite)
{
  Term ite = s->make_term(Op::Ite, a, b, c);
  expect_valid(s->make_term(
      Op::And,
      s->make_term(Op::Implies, a, s->make_term(Op::Equal, ite, b)),
      s->make_term(Op::Implies,
                   s->make_term(Op::Not, a),
                   s->make_term(Op::Equal, ite, c))));
}

TEST_P(BVOpDefinitionTests, BVNand)
{
  expect_equivalent(s->make_term(Op::BVNand, x, y),
                    s->make_term(Op::BVNot, s->make_term(Op::BVAnd, x, y)));
}

TEST_P(BVOpDefinitionTests, BVNor)
{
  expect_equivalent(s->make_term(Op::BVNor, x, y),
                    s->make_term(Op::BVNot, s->make_term(Op::BVOr, x, y)));
}

TEST_P(BVOpDefinitionTests, BVXnor)
{
  expect_equivalent(s->make_term(Op::BVXnor, x, y),
                    s->make_term(Op::BVNot, s->make_term(Op::BVXor, x, y)));
}

TEST_P(BVOpDefinitionTests, BVSmod)
{
  // the definition of bvsmod in the SMT-LIB logic QF_BV
  std::uint64_t width = x->get_sort()->get_width();
  Term zero_1bit = s->make_term(0, s->make_sort(SortKind::BV, 1));
  Term one_1bit = s->make_term(1, s->make_sort(SortKind::BV, 1));
  Term zero_width = s->make_term(0, s->make_sort(SortKind::BV, width));

  Term msb_x = s->make_term(Op(Op::Extract, width - 1, width - 1), x);
  Term msb_y = s->make_term(Op(Op::Extract, width - 1, width - 1), y);
  Term x_nonneg = s->make_term(Op::Equal, msb_x, zero_1bit);
  Term y_nonneg = s->make_term(Op::Equal, msb_y, zero_1bit);
  Term x_neg = s->make_term(Op::Equal, msb_x, one_1bit);
  Term y_neg = s->make_term(Op::Equal, msb_y, one_1bit);

  Term abs_x = s->make_term(Op::Ite, x_nonneg, x, s->make_term(Op::BVNeg, x));
  Term abs_y = s->make_term(Op::Ite, y_nonneg, y, s->make_term(Op::BVNeg, y));
  Term u = s->make_term(Op::BVUrem, abs_x, abs_y);

  Term smod_def = s->make_term(
      Op::Ite,
      s->make_term(Op::Equal, u, zero_width),
      u,
      s->make_term(
          Op::Ite,
          s->make_term(Op::And, x_nonneg, y_nonneg),
          u,
          s->make_term(Op::Ite,
                       s->make_term(Op::And, x_neg, y_nonneg),
                       s->make_term(Op::BVAdd, s->make_term(Op::BVNeg, u), y),
                       s->make_term(Op::Ite,
                                    s->make_term(Op::And, x_nonneg, y_neg),
                                    s->make_term(Op::BVAdd, u, y),
                                    s->make_term(Op::BVNeg, u)))));

  expect_equivalent(s->make_term(Op::BVSmod, x, y), smod_def);
}

TEST_P(BVOpDefinitionTests, BVUgt)
{
  expect_equivalent(s->make_term(Op::BVUgt, x, y),
                    s->make_term(Op::Not, s->make_term(Op::BVUle, x, y)));
}

TEST_P(BVOpDefinitionTests, BVUge)
{
  expect_equivalent(s->make_term(Op::BVUge, x, y),
                    s->make_term(Op::Not, s->make_term(Op::BVUlt, x, y)));
}

TEST_P(BVOpDefinitionTests, BVSgt)
{
  expect_equivalent(s->make_term(Op::BVSgt, x, y),
                    s->make_term(Op::Not, s->make_term(Op::BVSle, x, y)));
}

TEST_P(BVOpDefinitionTests, BVSge)
{
  expect_equivalent(s->make_term(Op::BVSge, x, y),
                    s->make_term(Op::Not, s->make_term(Op::BVSlt, x, y)));
}

TEST_P(IntOpDefinitionTests, Negate)
{
  expect_equivalent(s->make_term(Op::Plus, w, s->make_term(Op::Negate, w)),
                    zero);
}

TEST_P(IntOpDefinitionTests, Abs)
{
  expect_valid(s->make_term(Op::Ge, s->make_term(Op::Abs, v), zero));
}

TEST_P(IntOpDefinitionTests, Pow)
{
  Sort intsort = v->get_sort();
  Term three = s->make_term(3, intsort);
  EXPECT_EQ(s->make_term(Op::Pow, v, three)->get_sort(), intsort);
  // a constant base keeps these linear
  expect_equivalent(s->make_term(Op::Pow, s->make_term(-2, intsort), three),
                    s->make_term(-8, intsort));
  expect_equivalent(s->make_term(Op::Pow, three, zero),
                    s->make_term(1, intsort));
  expect_equivalent(s->make_term(Op::Pow, zero, zero),
                    s->make_term(1, intsort));
  expect_equivalent(s->make_term(Op::Pow, v, s->make_term(1, intsort)), v);
}

TEST_P(IntOpDefinitionTests, PowByNegativeExponent)
{
  Sort intsort = v->get_sort();
  // an integer only for a base of 1 or -1, and 0 otherwise
  constexpr std::int64_t cases[][3] = {
    { 2, -1, 0 }, { 0, -1, 0 }, { -1, -3, -1 }, { -1, -2, 1 }, { 1, -2, 1 },
  };
  for (const auto & c : cases)
  {
    Term power;
    try
    {
      power = s->make_term(
          Op::Pow, s->make_term(c[0], intsort), s->make_term(c[1], intsort));
    }
    catch (const NotImplementedException & e)
    {
      GTEST_SKIP() << e.what();
    }
    expect_equivalent(power, s->make_term(c[2], intsort));
  }
}

TEST_P(IntOpDefinitionTests, Divisible)
{
  Sort intsort = v->get_sort();
  Term three = s->make_term(3, intsort);
  Term two = s->make_term(2, intsort);
  expect_equivalent(
      s->make_term(Op(Op::Divisible, 3), v),
      s->make_term(Op::Equal, s->make_term(Op::Mod, v, three), zero));
  expect_equivalent(
      s->make_term(Op(Op::Divisible, 3), s->make_term(Op::Minus, v, two)),
      s->make_term(Op::Equal, s->make_term(Op::Mod, v, three), two));
}

TEST_P(IntOpDefinitionTests, Minus)
{
  expect_equivalent(s->make_term(Op::Minus, v, v), zero);
}

TEST_P(IntOpDefinitionTests, Lt)
{
  expect_equivalent(s->make_term(Op::Lt, w, v),
                    s->make_term(Op::Not, s->make_term(Op::Ge, w, v)));
}

TEST_P(IntOpDefinitionTests, Gt)
{
  expect_equivalent(s->make_term(Op::Gt, w, v),
                    s->make_term(Op::Not, s->make_term(Op::Le, w, v)));
}

TEST_P(IntOpDefinitionTests, Ge)
{
  expect_equivalent(s->make_term(Op::Ge, w, v),
                    s->make_term(Op::Not, s->make_term(Op::Lt, w, v)));
}

TEST_P(IntOpDefinitionTests, Ite)
{
  Term cond = s->make_symbol("cond", s->make_sort(SortKind::BOOL));
  Term ite = s->make_term(Op::Ite, cond, v, w);
  expect_valid(s->make_term(
      Op::And,
      s->make_term(Op::Implies, cond, s->make_term(Op::Equal, ite, v)),
      s->make_term(Op::Implies,
                   s->make_term(Op::Not, cond),
                   s->make_term(Op::Equal, ite, w))));
}

TEST_P(RealOpDefinitionTests, ToReal)
{
  Sort realsort = s->make_sort(SortKind::REAL);
  Term two = s->make_term(2, s->make_sort(SortKind::INT));
  // MathSAT and Yices2 give an integer-valued Real the sort Int, so only
  // the value is checked
  Term to_real = s->make_term(Op::To_Real, two);
  expect_valid(s->make_term(Op::Equal, to_real, s->make_term("2.0", realsort)));
}

TEST_P(RealOpDefinitionTests, ToInt)
{
  // To_Int rounds down, so -2.5 becomes -3
  Sort realsort = s->make_sort(SortKind::REAL);
  Sort intsort = s->make_sort(SortKind::INT);
  Term up = s->make_term(Op::To_Int, s->make_term("2.5", realsort));
  Term down = s->make_term(Op::To_Int, s->make_term("-2.5", realsort));
  EXPECT_EQ(up->get_sort(), intsort);
  expect_valid(
      s->make_term(Op::And,
                   s->make_term(Op::Equal, up, s->make_term(2, intsort)),
                   s->make_term(Op::Equal, down, s->make_term(-3, intsort))));
}

TEST_P(RealOpDefinitionTests, AbsOfReal)
{
  Sort realsort = s->make_sort(SortKind::REAL);
  Term abs = s->make_term(Op::Abs, s->make_term("-2.5", realsort));
  EXPECT_EQ(abs->get_sort(), realsort);
  expect_valid(s->make_term(Op::Equal, abs, s->make_term("2.5", realsort)));
}

TEST_P(RealOpDefinitionTests, IsInt)
{
  Term one_point_three = s->make_term("1.3", s->make_sort(SortKind::REAL));
  expect_valid(
      s->make_term(Op::Not, s->make_term(Op::Is_Int, one_point_three)));
}

INSTANTIATE_TEST_SUITE_P(
    ,
    BoolOpDefinitionTests,
    testing::ValuesIn(available_solver_configurations_with_generic()),
    ConfigName());

INSTANTIATE_TEST_SUITE_P(
    ,
    BVOpDefinitionTests,
    testing::ValuesIn(filter_solver_configurations_with_generic(
        { SolverAttribute::THEORY_BV })),
    ConfigName());

INSTANTIATE_TEST_SUITE_P(
    ,
    IntOpDefinitionTests,
    testing::ValuesIn(filter_solver_configurations_with_generic(
        { SolverAttribute::THEORY_INT })),
    ConfigName());

INSTANTIATE_TEST_SUITE_P(
    ,
    RealOpDefinitionTests,
    testing::ValuesIn(filter_solver_configurations_with_generic(
        { SolverAttribute::THEORY_INT, SolverAttribute::THEORY_REAL })),
    ConfigName());

}  // namespace

}  // namespace smt::tests
