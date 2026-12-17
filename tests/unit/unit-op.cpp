/*!
 * \file unit-op.cpp
 * \brief Unit tests for ops
 * \author Makai Mann
 * \date 2020
 * \copyright See the LICENSE file in the top-level source directory.
 */
#include <gtest/gtest.h>
#include <magic_enum/magic_enum.hpp>

#include <array>
#include <climits>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <memory>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>

#include "available_solvers.h"
#include "smt-switch/exceptions.h"
#include "smt-switch/ops.h"
#include "smt-switch/result.h"
#include "smt-switch/smt_defs.h"
#include "smt-switch/solver.h"
#include "smt-switch/solver_utils.h"
#include "smt-switch/sort.h"
#include "smt-switch/term.h"
#include "solver_test.h"

/** The kinds OpKindTest covers: every one but Op::NONE */
template <>
struct magic_enum::customize::enum_range<smt::Op::Kind>
{
  static constexpr int min = 1;
  static constexpr int max = smt::Op::num_kinds - 1;
};

namespace smt::tests {

namespace {

GTEST_ALLOW_UNINSTANTIATED_PARAMETERIZED_TEST(OpKindTest);
class OpKindTest : public testing::TestWithParam<Op::Kind>
{
 protected:
  /** The Op of the kind under test, with as many indices as it takes */
  Op make_op() const
  {
    const Op::Kind kind = GetParam();
    try
    {
      return Op(kind);
    }
    catch (const IncorrectUsageException &)
    {
    }
    try
    {
      return Op(kind, 1);
    }
    catch (const IncorrectUsageException &)
    {
    }
    return Op(kind, 1, 2);
  }
};

GTEST_ALLOW_UNINSTANTIATED_PARAMETERIZED_TEST(OpTest);
class OpTest : public SolverTest
{
 protected:
  void SetUp() override
  {
    SolverTest::SetUp();

    boolsort = s->make_sort(SortKind::BOOL);
    bvsort = s->make_sort(SortKind::BV, 4);
    funsort = s->make_sort(SortKind::FUNCTION, SortVec{ bvsort, bvsort });
  }
  Sort boolsort, bvsort, funsort;
};

TEST_P(OpKindTest, HasAnArity) { ASSERT_NO_THROW(make_op().arity()); }

TEST_P(OpKindTest, NaryArity)
{
  const Op op = make_op();
  int attributes = op.is_left_assoc() + op.is_right_assoc() + op.is_chainable()
                   + op.is_pairwise();
  // SMT-LIB gives an operator at most one of these
  EXPECT_LE(attributes, 1);
  if (attributes)
  {
    // TermTranslator checks the number of arguments against the arity
    const std::pair<std::size_t, std::size_t> from_two(2, INT_MAX);
    EXPECT_EQ(op.arity(), from_two);
  }
}

TEST_P(OpKindTest, ToString)
{
  const Op::Kind kind = GetParam();
  ASSERT_NO_THROW(smt::to_string(kind));
}

TEST_P(OpKindTest, HasATheory) { ASSERT_NO_THROW(make_op().theory()); }

TEST_P(OpKindTest, OneIndexCount)
{
  const Op::Kind kind = GetParam();
  int accepted = 0;
  try
  {
    const Op op(kind);
    ++accepted;
  }
  catch (const IncorrectUsageException &)
  {
  }
  try
  {
    const Op op(kind, 1);
    ++accepted;
  }
  catch (const IncorrectUsageException &)
  {
  }
  try
  {
    const Op op(kind, 1, 2);
    ++accepted;
  }
  catch (const IncorrectUsageException &)
  {
  }
  EXPECT_EQ(accepted, 1);
}

TEST_P(OpTest, FunOp)
{
  Term x = s->make_symbol("x", bvsort);
  Term f = s->make_symbol("f", funsort);
  Term fx = s->make_term(Op::Apply, f, x);

  ASSERT_EQ(fx->get_op(), Op::Apply);
}

TEST_P(OpTest, IndexedOps)
{
  Term x = s->make_symbol("x", bvsort);
  Op ext = Op(Op::Extract, 2, 0);
  Term ext_x = s->make_term(ext, x);
  ASSERT_EQ(ext_x->get_op(), ext);

  Op rep = Op(Op::Repeat, 2);
  Term rep_x = s->make_term(rep, x);
  // some solvers rewrite -- might be concats
  // but we can check the sort
  ASSERT_EQ(rep_x->get_sort()->get_width(), 8);

  Op se = Op(Op::Sign_Extend, 4);
  Term se_x = s->make_term(se, x);
  ASSERT_EQ(se_x->get_sort()->get_width(), 8);
  Op op = se_x->get_op();
  TermVec children;
  for (auto tt : se_x)
  {
    children.push_back(tt);
  }
  Term se_x_rebuilt = s->make_term(op, children);
  ASSERT_EQ(se_x_rebuilt, se_x);
}

// Not parameterized: neither case involves a solver. The narrowing itself is
// only reached by the backends whose API takes 32-bit indices, so testing it
// through make_term would exercise nothing on mathsat or bitwuzla.
TEST(OpIndexTest, IndicesFollowTheConstructor)
{
  EXPECT_TRUE(Op().indices.empty());
  EXPECT_TRUE(Op(Op::BVAdd).indices.empty());

  const Op extend(Op::Zero_Extend, 5);
  EXPECT_EQ(extend.indices.size(), 1);
  EXPECT_EQ(extend.indices[0], 5);
  EXPECT_THROW(extend.indices[1], IncorrectUsageException);

  const Op extract(Op::Extract, 2, 0);
  EXPECT_EQ(extract.indices.size(), 2);
  EXPECT_EQ(extract.indices[0], 2);
  EXPECT_EQ(extract.indices[1], 0);
}

TEST(OpIndexTest, CountMatchesOp)
{
  EXPECT_THROW(Op{ Op::Extract }, IncorrectUsageException);
  EXPECT_THROW((Op{ Op::Extract, 3 }), IncorrectUsageException);
  EXPECT_THROW((Op{ Op::Repeat, 2, 0 }), IncorrectUsageException);
  EXPECT_THROW((Op{ Op::BVAdd, 1 }), IncorrectUsageException);
}

TEST(OpIndexTest, NarrowIndexRejectsTooLarge)
{
  constexpr std::uint64_t max32 = std::numeric_limits<std::uint32_t>::max();
  Op op = Op(Op::Extract, 2, 0);

  ASSERT_EQ(backend::narrow_index(op, 0), 0);
  ASSERT_EQ(backend::narrow_index(op, max32), max32);
  ASSERT_THROW(backend::narrow_index(op, max32 + 1), IncorrectUsageException);
}

TEST(NarrowTest, UnsignedToNarrowerUnsigned)
{
  constexpr std::uint64_t max = std::numeric_limits<std::uint32_t>::max();
  EXPECT_EQ(backend::narrow<std::uint32_t>(max, "a value"), max);
  EXPECT_THROW(backend::narrow<std::uint32_t>(max + 1, "a value"),
               IncorrectUsageException);
}

TEST(NarrowTest, UnsignedToSigned)
{
  constexpr std::uint64_t max = std::numeric_limits<std::int32_t>::max();
  EXPECT_EQ(backend::narrow<std::int32_t>(max, "a value"), max);
  EXPECT_THROW(backend::narrow<std::int32_t>(max + 1, "a value"),
               IncorrectUsageException);
}

TEST(NarrowTest, SignedToNarrowerSigned)
{
  constexpr std::int64_t min = std::numeric_limits<std::int32_t>::min();
  constexpr std::int64_t max = std::numeric_limits<std::int32_t>::max();
  EXPECT_EQ(backend::narrow<std::int32_t>(min, "a value"), min);
  EXPECT_EQ(backend::narrow<std::int32_t>(max, "a value"), max);
  EXPECT_THROW(backend::narrow<std::int32_t>(min - 1, "a value"),
               IncorrectUsageException);
  EXPECT_THROW(backend::narrow<std::int32_t>(max + 1, "a value"),
               IncorrectUsageException);
}

TEST(NarrowTest, SignedToUnsigned)
{
  constexpr std::int64_t max = std::numeric_limits<std::uint32_t>::max();
  EXPECT_EQ(backend::narrow<std::uint32_t>(std::int64_t{ 0 }, "a value"), 0u);
  EXPECT_EQ(backend::narrow<std::uint32_t>(max, "a value"), max);
  EXPECT_THROW(backend::narrow<std::uint32_t>(std::int64_t{ -1 }, "a value"),
               IncorrectUsageException);
  EXPECT_THROW(backend::narrow<std::uint32_t>(max + 1, "a value"),
               IncorrectUsageException);
}

TEST(NarrowTest, WiderTypeKeepsEveryValue)
{
  constexpr std::uint32_t umax = std::numeric_limits<std::uint32_t>::max();
  constexpr std::int32_t smin = std::numeric_limits<std::int32_t>::min();
  EXPECT_EQ(backend::narrow<std::uint64_t>(umax, "a value"), umax);
  EXPECT_EQ(backend::narrow<std::int64_t>(smin, "a value"), smin);
  EXPECT_EQ(backend::narrow<std::int64_t>(umax, "a value"), umax);
}

TEST(OpKindInfoTest, NullHasNoArity)
{
  EXPECT_THROW(Op().arity(), IncorrectUsageException);
}

TEST(OpKindInfoTest, IsApply)
{
  EXPECT_TRUE(Op(Op::Apply).is_apply());
  EXPECT_TRUE(Op(Op::Apply_Constructor).is_apply());
  EXPECT_TRUE(Op(Op::Apply_Selector).is_apply());
  EXPECT_TRUE(Op(Op::Apply_Tester).is_apply());
  EXPECT_FALSE(Op(Op::BVAdd).is_apply());
  EXPECT_FALSE(Op(Op::Select).is_apply());
  EXPECT_FALSE(Op().is_apply());
}

TEST(OpKindInfoTest, Theory)
{
  EXPECT_EQ(Op(Op::And).theory(), Op::Theory::CORE);
  EXPECT_EQ(Op(Op::Plus).theory(), Op::Theory::ARITH);
  EXPECT_EQ(Op(Op::IntDiv).theory(), Op::Theory::INTS);
  EXPECT_EQ(Op(Op::Divisible, 2).theory(), Op::Theory::INTS);
  EXPECT_EQ(Op(Op::Div).theory(), Op::Theory::REALS);
  EXPECT_EQ(Op(Op::To_Real).theory(), Op::Theory::REALS_INTS);
  EXPECT_EQ(Op(Op::UBV_To_Int).theory(), Op::Theory::BITVECTORS);
  EXPECT_EQ(Op(Op::StrLt).theory(), Op::Theory::STRINGS);
  EXPECT_THROW(Op().theory(), IncorrectUsageException);
}

TEST_P(OpTest, RotateOps)
{
  Term x = s->make_symbol("x", bvsort);
  Term rotate_left = s->make_term(Op(Op::Rotate_Left, 2), x);
  Term rotate_right = s->make_term(Op(Op::Rotate_Right, 2), rotate_left);
  s->assert_formula(s->make_term(Op::Distinct, x, rotate_right));
  Result r = s->check_sat();
  ASSERT_TRUE(r.is_unsat());
}

TEST_P(OpTest, BoolFun)
{
  Term b = s->make_symbol("b", boolsort);
  Sort boolfunsort =
      s->make_sort(SortKind::FUNCTION, SortVec{ boolsort, boolsort });
  Term f = s->make_symbol("f", boolfunsort);
  Term fb = s->make_term(Op::Apply, f, b);
}

TEST_P(OpTest, MultiArgFun)
{
  SortVec argsorts(7, bvsort);
  // return sort
  argsorts.push_back(boolsort);
  Sort multiargsort = s->make_sort(SortKind::FUNCTION, argsorts);
  Term f = s->make_symbol("f", multiargsort);

  TermVec args1{ f };
  TermVec args2{ f };
  for (std::size_t i = 0; i < 7; i++)
  {
    args1.push_back(s->make_symbol("x" + std::to_string(i), bvsort));
    args2.push_back(s->make_symbol("y" + std::to_string(i), bvsort));
  }

  Term res = s->make_term(Op::Apply, args1);
  ASSERT_EQ(res, s->make_term(Op::Apply, args1));

  Term res2 = s->make_term(Op::Apply, args2);
  ASSERT_NE(res, res2);
  ASSERT_EQ(res2, s->make_term(Op::Apply, args2));
}

/** Names a case after its kind's enumerator, e.g. BVAdd */
std::string kind_name(const testing::TestParamInfo<Op::Kind> & info)
{
  return std::string(magic_enum::enum_name(info.param));
}

INSTANTIATE_TEST_SUITE_P(,
                         OpKindTest,
                         testing::ValuesIn(magic_enum::enum_values<Op::Kind>()),
                         kind_name);

INSTANTIATE_TEST_SUITE_P(
    ,
    OpTest,
    testing::ValuesIn(filter_solver_configurations_with_generic(
        { SolverAttribute::TERMITER })),
    ConfigName());

}  // namespace

}  // namespace smt::tests
