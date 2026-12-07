/*!
 * \file test-int.cpp
 * \brief Tests for theory of integers
 * \author Makai Mann
 * \date 2020
 * \copyright See the LICENSE file in the top-level source directory.
 */
#include <gtest/gtest.h>

#include <array>
#include <cstddef>
#include <cstdint>
#include <iterator>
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

GTEST_ALLOW_UNINSTANTIATED_PARAMETERIZED_TEST(IntTests);
class IntTests : public testing::Test,
                 public testing::WithParamInterface<SolverConfiguration>
{
 protected:
  void SetUp() override
  {
    s = create_solver(GetParam());
    s->set_opt("produce-models", "true");
    intsort = s->make_sort(SortKind::INT);
  }
  SmtSolver s;
  Sort intsort;
};

// a dividend t and a divisor c with (div t c) and (mod t c), as SMT-LIB
// defines them: t = c * (div t c) + (mod t c), with 0 <= (mod t c) < |c|
struct DivModCase
{
  std::int64_t t, c, div, mod;
};

/** Checks div and mod for every sign of t and c, with a remainder and
 *  without
 *  @param s the solver
 *  @param by_symbol whether to divide by a symbol equal to c rather than by c
 */
void check_div_mod_cases(const SmtSolver & s, bool by_symbol)
{
  constexpr std::array<DivModCase, 8> cases = { {
      { 7, 3, 2, 1 },
      { -7, 3, -3, 2 },
      { 7, -3, -2, 1 },
      { -7, -3, 3, 2 },
      { 6, 3, 2, 0 },
      { -6, 3, -2, 0 },
      { 6, -3, -2, 0 },
      { -6, -3, 2, 0 },
  } };
  Sort intsort = s->make_sort(SortKind::INT);
  TermVec divs, mods;
  for (std::size_t i = 0; i < std::size(cases); ++i)
  {
    const DivModCase & k = cases[i];
    Term t = s->make_symbol("t" + std::to_string(i), intsort);
    s->assert_formula(s->make_term(Op::Equal, t, s->make_term(k.t, intsort)));
    Term c = s->make_term(k.c, intsort);
    if (by_symbol)
    {
      Term sym = s->make_symbol("c" + std::to_string(i), intsort);
      s->assert_formula(s->make_term(Op::Equal, sym, c));
      c = sym;
    }
    divs.push_back(s->make_term(Op::IntDiv, t, c));
    mods.push_back(s->make_term(Op::Mod, t, c));
  }
  ASSERT_TRUE(s->check_sat().is_sat());
  for (std::size_t i = 0; i < std::size(cases); ++i)
  {
    const DivModCase & k = cases[i];
    SCOPED_TRACE("t = " + std::to_string(k.t) + ", c = " + std::to_string(k.c));
    EXPECT_EQ(s->get_value(divs[i])->to_signed_int(), k.div);
    EXPECT_EQ(s->get_value(mods[i])->to_signed_int(), k.mod);
  }
}

TEST_P(IntTests, IntDiv)
{
  Term five = s->make_term(5, intsort);
  Term two = s->make_term(2, intsort);
  Term res = s->make_symbol("res", intsort);
  Term div = s->make_term(Op::IntDiv, five, two);
  s->assert_formula(s->make_term(Op::Equal, res, div));
  s->check_sat();
  Term resval = s->get_value(res);
  ASSERT_EQ(resval, two);
}

TEST_P(IntTests, Divisible)
{
  Term x = s->make_symbol("x", intsort);
  Term divisible = s->make_term(Op(Op::Divisible, 3), x);
  EXPECT_EQ(divisible->get_sort(), s->make_sort(SortKind::BOOL));
  EXPECT_EQ(divisible->get_op(), Op(Op::Divisible, 3));
  // SMT-LIB requires a positive index
  EXPECT_THROW(s->make_term(Op(Op::Divisible, 0), x), IncorrectUsageException);
  // an index too large for a solver's API is refused rather than changed,
  // e.g. to its low 32 bits, the valid divisor 3
  Op large(Op::Divisible, (std::uint64_t{ 1 } << 40) + 3);
  try
  {
    EXPECT_EQ(s->make_term(large, x)->get_op(), large);
  }
  catch (IncorrectUsageException &)
  {
  }
}

TEST_P(IntTests, DivAndModSigns) { check_div_mod_cases(s, false); }

TEST_P(IntTests, BvToNatIsInt)
{
  Sort bvsort = s->make_sort(SortKind::BV, 8);
  Term bvx = s->make_symbol("bvx", bvsort);
  Term natx;
  try
  {
    natx = s->make_term(Op::UBV_To_Int, bvx);
  }
  catch (const Exception & e)
  {
    GTEST_SKIP() << e.what();
  }
  EXPECT_EQ(natx->get_sort(), intsort);
}

TEST_P(IntTests, Bv2Int)
{
  Sort bvsort = s->make_sort(SortKind::BV, 8);
  Term bvx = s->make_symbol("bvx", bvsort);

  Term intx;
  try
  {
    intx = s->make_term(Op::UBV_To_Int, bvx);
  }
  catch (const Exception & e)
  {
    GTEST_SKIP() << e.what();
  }

  ASSERT_TRUE(intx);
  EXPECT_EQ(intx->get_sort(), intsort);
  EXPECT_EQ(intx->get_op(), Op::UBV_To_Int);

  Term inty = s->make_symbol("inty", intsort);
  Term bvy = s->make_term(Op(Op::Int_To_BV, 8), inty);
  EXPECT_EQ(bvy->get_sort(), bvsort);
  EXPECT_EQ(bvy->get_op(), Op(Op::Int_To_BV, 8));

  Term intz;
  try
  {
    intz = s->make_term(Op::SBV_To_Int, bvx);
  }
  catch (const Exception & e)
  {
    GTEST_SKIP() << e.what();
  }

  ASSERT_TRUE(intz);
  EXPECT_EQ(intz->get_sort(), intsort);
  // The op is not checked: some solvers (e.g., Z3) have different
  // implementations that predate SMT-LIB support for this operation.
}

INSTANTIATE_TEST_SUITE_P(
    ParameterizedSolverIntTests,
    IntTests,
    testing::ValuesIn(filter_solver_configurations_with_generic(
        { SolverAttribute::THEORY_INT })));

GTEST_ALLOW_UNINSTANTIATED_PARAMETERIZED_TEST(IntArithmeticTests);
class IntArithmeticTests
    : public testing::Test,
      public testing::WithParamInterface<SolverConfiguration>
{
 protected:
  void SetUp() override
  {
    s = create_solver(GetParam());
    s->set_opt("produce-models", "true");
    intsort = s->make_sort(SortKind::INT);
  }
  SmtSolver s;
  Sort intsort;
};

TEST_P(IntArithmeticTests, NonlinearConstraints)
{
  // whether a solver handles nonlinear arithmetic can depend on how it was
  // built: Yices2 needs MCSAT for it
  try
  {
    s->set_logic("QF_NIA");
  }
  catch (const IncorrectUsageException & e)
  {
    GTEST_SKIP() << e.what();
  }
  catch (const NotImplementedException & e)
  {
    GTEST_SKIP() << e.what();
  }
  Term x = s->make_symbol("x", intsort);
  Term y = s->make_symbol("y", intsort);
  Term z = s->make_symbol("z", intsort);

  s->assert_formula(s->make_term(Op::Ge, x, y));
  s->assert_formula(s->make_term(Op::Le, z, s->make_term(Op::Plus, x, y)));
  s->assert_formula(s->make_term(
      Op::Lt, s->make_term(Op::Negate, z), s->make_term(Op::Minus, x, y)));
  s->assert_formula(s->make_term(
      Op::Gt, s->make_term(Op::Minus, x, y), s->make_term(Op::Mult, x, y)));

  Result r = s->check_sat();
  ASSERT_TRUE(r.is_sat());

  // the model is not unique, so check that it satisfies each constraint
  std::int64_t xv = s->get_value(x)->to_signed_int();
  std::int64_t yv = s->get_value(y)->to_signed_int();
  std::int64_t zv = s->get_value(z)->to_signed_int();
  EXPECT_GE(xv, yv);
  EXPECT_LE(zv, xv + yv);
  EXPECT_LT(-zv, xv - yv);
  EXPECT_GT(xv - yv, xv * yv);
}

TEST_P(IntArithmeticTests, PowerOfSymbol)
{
  // as in NonlinearConstraints
  try
  {
    s->set_logic("QF_NIA");
  }
  catch (const IncorrectUsageException & e)
  {
    GTEST_SKIP() << e.what();
  }
  catch (const NotImplementedException & e)
  {
    GTEST_SKIP() << e.what();
  }
  Term u = s->make_symbol("u", intsort);
  s->assert_formula(s->make_term(Op::Gt, u, s->make_term(0, intsort)));
  s->assert_formula(
      s->make_term(Op::Equal,
                   s->make_term(Op::Pow, u, s->make_term(4, intsort)),
                   s->make_term(81, intsort)));

  ASSERT_TRUE(s->check_sat().is_sat());
  EXPECT_EQ(s->get_value(u)->to_signed_int(), 3);
}

TEST_P(IntArithmeticTests, PowerBySymbol)
{
  Term n = s->make_symbol("n", intsort);
  Term power;
  try
  {
    power = s->make_term(Op::Pow, s->make_term(2, intsort), n);
  }
  catch (const NotImplementedException & e)
  {
    GTEST_SKIP() << e.what();
  }
  s->assert_formula(s->make_term(Op::Equal, power, s->make_term(8, intsort)));

  ASSERT_TRUE(s->check_sat().is_sat());
  EXPECT_EQ(s->get_value(n)->to_signed_int(), 3);
}

TEST_P(IntArithmeticTests, DivAndModBySymbol)
{
  // a solver of its own, as MathSAT takes a logic only before the first sort;
  // Yices2 needs MCSAT for nonlinear arithmetic, as in NonlinearConstraints
  SmtSolver fresh = create_solver(GetParam());
  fresh->set_opt("produce-models", "true");
  try
  {
    fresh->set_logic("QF_NIA");
  }
  catch (const IncorrectUsageException & e)
  {
    GTEST_SKIP() << e.what();
  }
  catch (const NotImplementedException & e)
  {
    GTEST_SKIP() << e.what();
  }
  check_div_mod_cases(fresh, true);
}

INSTANTIATE_TEST_SUITE_P(
    ,
    IntArithmeticTests,
    testing::ValuesIn(filter_solver_configurations_with_generic(
        { SolverAttribute::THEORY_INT })),
    ConfigName());

GTEST_ALLOW_UNINSTANTIATED_PARAMETERIZED_TEST(IntBVArithmeticTests);
class IntBVArithmeticTests
    : public testing::Test,
      public testing::WithParamInterface<SolverConfiguration>
{
 protected:
  void SetUp() override
  {
    s = create_solver(GetParam());
    s->set_opt("produce-models", "true");
    s->set_opt("incremental", "true");
    intsort = s->make_sort(SortKind::INT);
    bvsort = s->make_sort(SortKind::BV, 8);
  }

  /** Expects constraint to be satisfiable */
  void expect_sat(const Term & constraint)
  {
    s->push();
    s->assert_formula(constraint);
    EXPECT_TRUE(s->check_sat().is_sat()) << constraint;
    s->pop();
  }

  SmtSolver s;
  Sort intsort, bvsort;
};

TEST_P(IntBVArithmeticTests, PolynomialConstraints)
{
  Term x = s->make_symbol("x", bvsort);
  Term y = s->make_symbol("y", bvsort);
  Term z = s->make_symbol("z", bvsort);
  Term a = s->make_symbol("a", intsort);
  Term b = s->make_symbol("b", intsort);
  Term c = s->make_symbol("c", intsort);
  Term d = s->make_symbol("d", intsort);
  Term three = s->make_term(3, intsort);
  Term four = s->make_term(4, intsort);
  Term a_lt_b = s->make_term(Op::Lt, a, b);
  Term bv_sum = s->make_term(Op::BVAdd, x, s->make_term(Op::BVMul, y, z));
  EXPECT_EQ(bv_sum->get_sort(), bvsort);

  // every constraint is satisfiable: the bit-vectors and b can be zero with
  // a = -1 or 0, or b = 12 and d = 88
  expect_sat(
      s->make_term(Op::And,
                   s->make_term(Op::Equal, c, s->make_term(Op::Pow, b, four)),
                   a_lt_b));
  expect_sat(
      s->make_term(Op::And,
                   s->make_term(Op::Equal, z, s->make_term(Op::BVMul, x, y)),
                   a_lt_b));
  expect_sat(
      s->make_term(Op::And,
                   s->make_term(Op::Equal, z, s->make_term(Op::BVAdd, x, y)),
                   a_lt_b));
  expect_sat(s->make_term(Op::And, s->make_term(Op::Equal, z, bv_sum), a_lt_b));
  expect_sat(
      s->make_term(Op::And,
                   s->make_term(Op::Equal, z, bv_sum),
                   s->make_term(Op::Equal, a, s->make_term(Op::Pow, b, four))));
  expect_sat(s->make_term(
      Op::And,
      s->make_term(Op::Equal, z, bv_sum),
      s->make_term(Op::Equal, a, s->make_term(Op::Pow, b, three))));
  Term twelve = s->make_term(12, intsort);
  Term hundred = s->make_term(100, intsort);
  expect_sat(s->make_term(
      Op::And,
      s->make_term(Op::Equal, hundred, s->make_term(Op::Plus, b, d)),
      s->make_term(Op::Ge, b, twelve)));

  // and this one forces b = 45
  s->assert_formula(
      s->make_term(Op::Equal,
                   hundred,
                   s->make_term(Op::Plus, b, s->make_term(55, intsort))));
  s->assert_formula(s->make_term(Op::Ge, b, twelve));
  ASSERT_TRUE(s->check_sat().is_sat());
  EXPECT_EQ(s->get_value(b)->to_signed_int(), 45);
}

INSTANTIATE_TEST_SUITE_P(
    ,
    IntBVArithmeticTests,
    testing::ValuesIn(filter_solver_configurations_with_generic(
        { SolverAttribute::THEORY_INT, SolverAttribute::THEORY_BV })),
    ConfigName());

GTEST_ALLOW_UNINSTANTIATED_PARAMETERIZED_TEST(IntRealArithmeticTests);
class IntRealArithmeticTests
    : public testing::Test,
      public testing::WithParamInterface<SolverConfiguration>
{
 protected:
  void SetUp() override
  {
    s = create_solver(GetParam());
    intsort = s->make_sort(SortKind::INT);
    realsort = s->make_sort(SortKind::REAL);
  }
  SmtSolver s;
  Sort intsort, realsort;
};

TEST_P(IntRealArithmeticTests, Sorts)
{
  // every solver makes arithmetic over an Int and a Real a Real, so the
  // logging and generic solvers must report one too
  Term i = s->make_symbol("i", intsort);
  Term x = s->make_symbol("x", realsort);
  for (Op::Kind kind : { Op::Plus, Op::Minus, Op::Mult })
  {
    EXPECT_EQ(s->make_term(kind, i, x)->get_sort(), realsort);
    EXPECT_EQ(s->make_term(kind, x, i)->get_sort(), realsort);
    EXPECT_EQ(s->make_term(kind, i, i)->get_sort(), intsort);
  }
}

TEST_P(IntRealArithmeticTests, Div)
{
  // unlike IntDiv, Div (/) divides Ints as Reals, and an Int by a Real.
  // SMT-LIB declares / only over Reals, but cvc5, MathSAT and Yices2 take
  // Ints as well; to be strict instead, every backend would have to throw an
  // IncorrectUsageException here
  Term two = s->make_term(2, realsort);
  Term quotient =
      s->make_term(Op::Div, s->make_term(7, intsort), s->make_term(2, intsort));
  EXPECT_EQ(quotient->get_sort(), realsort);
  s->assert_formula(s->make_term(Op::Equal,
                                 s->make_term(Op::Mult, two, quotient),
                                 s->make_term(7, realsort)));

  // and an Int by a Real: (/ i 2.0) is 3/2 for i = 3
  Term i = s->make_symbol("i", intsort);
  s->assert_formula(s->make_term(Op::Equal, i, s->make_term(3, intsort)));
  s->assert_formula(
      s->make_term(Op::Equal,
                   s->make_term(Op::Mult, two, s->make_term(Op::Div, i, two)),
                   s->make_term(3, realsort)));

  // with i fixed, nothing is left to choose, so this is sat exactly when both
  // equations hold; dividing as Ints would make them 6 = 7 and 2 = 3
  EXPECT_TRUE(s->check_sat().is_sat());
}

TEST_P(IntRealArithmeticTests, ValueInOtherBase)
{
  // every value equals its decimal counterpart exactly when this is sat
  s->assert_formula(s->make_term(
      Op::Equal, s->make_term("101", intsort, 2), s->make_term(5, intsort)));
  s->assert_formula(s->make_term(Op::Equal,
                                 s->make_term("-fF", intsort, 16),
                                 s->make_term(-255, intsort)));
  s->assert_formula(s->make_term(Op::Equal,
                                 s->make_term("1.8", realsort, 16),
                                 s->make_term("3/2", realsort)));
  s->assert_formula(s->make_term(Op::Equal,
                                 s->make_term("-0.01", realsort, 2),
                                 s->make_term("-1/4", realsort)));
  s->assert_formula(s->make_term(Op::Equal,
                                 s->make_term("1/11", realsort, 2),
                                 s->make_term("1/3", realsort)));
  s->assert_formula(s->make_term(
      Op::Equal, s->make_term("17", intsort, 8), s->make_term(15, intsort)));
  s->assert_formula(s->make_term(
      Op::Equal, s->make_term("+17", intsort, 8), s->make_term(15, intsort)));
  s->assert_formula(s->make_term(Op::Equal,
                                 s->make_term("+1.8", realsort, 16),
                                 s->make_term("3/2", realsort)));
  s->assert_formula(s->make_term(Op::Equal,
                                 s->make_term("0.2", realsort, 3),
                                 s->make_term("2/3", realsort)));
  s->assert_formula(s->make_term(
      Op::Equal, s->make_term("Zz", intsort, 36), s->make_term(1295, intsort)));
  EXPECT_TRUE(s->check_sat().is_sat());

  EXPECT_THROW(s->make_term("102", intsort, 2), IncorrectUsageException);
  EXPECT_THROW(s->make_term("1.1", intsort, 2), IncorrectUsageException);
  EXPECT_THROW(s->make_term("1.", realsort, 16), IncorrectUsageException);
  EXPECT_THROW(s->make_term("-", realsort, 16), IncorrectUsageException);
  EXPECT_THROW(s->make_term("18", intsort, 8), IncorrectUsageException);
  EXPECT_THROW(s->make_term("0", intsort, 1), IncorrectUsageException);
  EXPECT_THROW(s->make_term("h", intsort, 17), IncorrectUsageException);
  EXPECT_THROW(s->make_term("0", intsort, 37), IncorrectUsageException);
}

INSTANTIATE_TEST_SUITE_P(
    ,
    IntRealArithmeticTests,
    testing::ValuesIn(filter_solver_configurations_with_generic(
        { SolverAttribute::THEORY_INT, SolverAttribute::THEORY_REAL })),
    ConfigName());

}  // namespace

}  // namespace smt::tests
