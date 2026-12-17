/*!
 * \file unit-substitute.cpp
 * \brief Unit tests for term substitution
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
#include "smt-switch/ops.h"
#include "smt-switch/smt_defs.h"
#include "smt-switch/solver.h"
#include "smt-switch/sort.h"
#include "smt-switch/substitution_walker.h"
#include "smt-switch/term.h"
#include "solver_test.h"

namespace smt::tests {

namespace {

GTEST_ALLOW_UNINSTANTIATED_PARAMETERIZED_TEST(SubstituteTest);
class SubstituteTest : public SolverTest
{
 protected:
  void SetUp() override
  {
    SolverTest::SetUp();
    bvsort = s->make_sort(SortKind::BV, 4);
    x = s->make_symbol("x", bvsort);
    y = s->make_symbol("y", bvsort);
    xpy = s->make_term(Op::BVAdd, x, y);

    a = s->make_symbol("a", bvsort);
    b = s->make_symbol("b", bvsort);
  }
  Sort bvsort;
  Term x, y, xpy, a, b;
};

GTEST_ALLOW_UNINSTANTIATED_PARAMETERIZED_TEST(SubstituteIterTest);
class SubstituteIterTest : public SubstituteTest
{
};

GTEST_ALLOW_UNINSTANTIATED_PARAMETERIZED_TEST(SubstituteConstArrayTest);
class SubstituteConstArrayTest : public SubstituteTest
{
};

TEST_P(SubstituteTest, CheckSubstitution1)
{
  UnorderedTermMap subs_map({ { x, a }, { y, b } });
  Term apb = s->substitute(xpy, subs_map);
  Term apb_expect = s->make_term(Op::BVAdd, a, b);
  EXPECT_EQ(apb, apb_expect);
}

TEST_P(SubstituteTest, CheckSubstitution2)
{
  UnorderedTermMap subs_map({ { x, a } });
  Term apy = s->substitute(xpy, subs_map);
  Term apy_expect = s->make_term(Op::BVAdd, a, y);
  EXPECT_EQ(apy, apy_expect);
}

TEST_P(SubstituteTest, EmptySubstitution)
{
  EXPECT_EQ(s->substitute(xpy, UnorderedTermMap{}), xpy);
}

TEST_P(SubstituteTest, CheckSubstitution3)
{
  Term apb = s->make_term(Op::BVAdd, a, b);
  UnorderedTermMap subs_map({ { x, xpy }, { y, apb } });
  Term result = s->substitute(xpy, subs_map);
  Term expect = s->make_term(Op::BVAdd, xpy, apb);
  EXPECT_EQ(result, expect);
}

TEST_P(SubstituteTest, SubstitutesUnderNestedTerms)
{
  Sort arrsort = s->make_sort(SortKind::ARRAY, bvsort, bvsort);
  Term arr = s->make_symbol("arr", arrsort);
  Term arr0 = s->make_symbol("arr0", arrsort);
  Term idx = s->make_symbol("idx", bvsort);
  Term idx0 = s->make_symbol("idx0", bvsort);
  Term w = s->make_symbol("w", bvsort);
  auto constraint = [&](Term array, Term index, Term u, Term v) {
    return s->make_term(
        Op::Equal,
        s->make_term(Op::Select, array, index),
        s->make_term(Op::BVAdd, u, s->make_term(Op::BVMul, v, w)));
  };
  // w is not in the map, so it stays
  Term result =
      s->substitute(constraint(arr, idx, x, y),
                    { { arr, arr0 }, { idx, idx0 }, { x, a }, { y, b } });
  EXPECT_EQ(result, constraint(arr0, idx0, a, b));
}

TEST_P(SubstituteTest, SubstitutesUnderApplication)
{
  Term g = s->make_symbol(
      "g", s->make_sort(SortKind::FUNCTION, SortVec{ bvsort, bvsort, bvsort }));
  Term result = s->substitute(s->make_term(Op::Apply, g, x, y), { { x, a } });
  EXPECT_EQ(result, s->make_term(Op::Apply, g, a, y));
  EXPECT_EQ(result->get_op(), Op::Apply);
}

TEST_P(SubstituteIterTest, SimpleSubstitution)
{
  UnorderedTermMap subs_map({ { x, a }, { y, b } });
  Term apb = s->substitute(xpy, subs_map);

  UnorderedTermSet free_syms;
  apb->get_free_symbolic_consts(free_syms);
  EXPECT_EQ(free_syms.size(), 2);

  for (auto v : { a, b })
  {
    EXPECT_TRUE(free_syms.find(v) != free_syms.end());
  }
}

TEST_P(SubstituteTest, SubstituteTerms)
{
  UnorderedTermMap subs_map({ { x, a }, { y, b } });
  Term apb = s->substitute(xpy, subs_map);
  TermVec subs = s->substitute_terms({ x, y, xpy }, subs_map);

  ASSERT_EQ(subs.size(), 3);
  EXPECT_EQ(subs[0], a);
  EXPECT_EQ(subs[1], b);
  EXPECT_EQ(subs[2], apb);
}

TEST_P(SubstituteTest, SimpleSubstitutionWalker)
{
  // substitution walker can substitute arbitrary terms
  // not just symbol keys
  Term apb_spec = s->make_term(Op::BVAdd, a, b);
  UnorderedTermMap subs_map({ { xpy, apb_spec } });
  SubstitutionWalker sw(s, subs_map);

  Term apb = sw.visit(xpy);
  EXPECT_EQ(apb, apb_spec);

  // test it again to make sure not corrupted
  apb = sw.visit(xpy);
  EXPECT_EQ(apb, apb_spec);
}

TEST_P(SubstituteTest, SubstitutesCompositeKeyOrNotImplemented)
{
  Term outer = s->make_term(Op::BVMul, xpy, x);
  UnorderedTermMap subs_map({ { xpy, a } });
  Term res;
  try
  {
    res = s->substitute(outer, subs_map);
  }
  catch (const NotImplementedException &)
  {
    // a solver whose terms need not contain the key as built; any other
    // exception escapes and fails the test
    return;
  }
  EXPECT_EQ(res, s->make_term(Op::BVMul, a, x));
  EXPECT_EQ(s->substitute(xpy, subs_map), a);
  TermVec both = s->substitute_terms({ outer, xpy }, subs_map);
  EXPECT_EQ(both[0], s->make_term(Op::BVMul, a, x));
  EXPECT_EQ(both[1], a);
}

TEST_P(SubstituteTest, BadSubstitution)
{
  Sort diff_bvsort = s->make_sort(SortKind::BV, bvsort->get_width() + 1);
  Term newvar = s->make_symbol("newvar", diff_bvsort);

  EXPECT_THROW(SubstitutionWalker(s, { { x, newvar } }),
               IncorrectUsageException);
  EXPECT_THROW(s->substitute(xpy, { { x, newvar } }), IncorrectUsageException);
}

TEST_P(SubstituteConstArrayTest, ReplacesInsideConstArray)
{
  Sort arrsort = s->make_sort(SortKind::ARRAY, bvsort, bvsort);
  Term zero = s->make_term(0, bvsort);
  Term one = s->make_term(1, bvsort);
  Term store = s->make_term(Op::Store, s->make_term(zero, arrsort), x, y);
  Term expected = s->make_term(Op::Store, s->make_term(one, arrsort), x, y);
  UnorderedTermMap subs_map({ { zero, one } });

  EXPECT_EQ(SubstitutionWalker(s, subs_map).visit(store), expected);
  Term res;
  try
  {
    res = s->substitute(store, subs_map);
  }
  catch (const NotImplementedException &)
  {
    // a solver whose terms need not contain a value key as built
    return;
  }
  EXPECT_EQ(res, expected);
}

INSTANTIATE_TEST_SUITE_P(
    ,
    SubstituteTest,
    testing::ValuesIn(available_solver_configurations_with_generic()),
    ConfigName());

INSTANTIATE_TEST_SUITE_P(
    ,
    SubstituteIterTest,
    testing::ValuesIn(filter_solver_configurations_with_generic(
        { SolverAttribute::TERMITER })),
    ConfigName());

INSTANTIATE_TEST_SUITE_P(
    ,
    SubstituteConstArrayTest,
    testing::ValuesIn(filter_solver_configurations_with_generic(
        { SolverAttribute::CONSTARR, SolverAttribute::TERMITER })),
    ConfigName());

}  // namespace

}  // namespace smt::tests
