/*!
 * \file unit-ordering.cpp
 * \brief Tests that the orderings of sorts and datatypes agree with equality
 * \author Áron Ricardo Perez-Lopez
 * \date 2026
 * \copyright See the LICENSE file in the top-level source directory.
 */
#include <gtest/gtest.h>

#include <cstddef>
#include <memory>
#include <set>
#include <string>
#include <unordered_set>
#include <vector>

#include "available_solvers.h"
#include "smt-switch/smt_defs.h"
#include "smt-switch/solver.h"
#include "smt-switch/sort.h"

namespace smt::tests {

namespace {

GTEST_ALLOW_UNINSTANTIATED_PARAMETERIZED_TEST(SortOrderTest);
class SortOrderTest : public testing::Test,
                      public testing::WithParamInterface<SolverConfiguration>
{
 protected:
  void SetUp() override { s = create_solver(GetParam()); }

  // For every pair, neither is less than the other exactly when they are
  // equal, and the two are never each less than the other.
  template <typename T>
  static void expect_consistent(const std::vector<T> & xs)
  {
    for (std::size_t i = 0; i < xs.size(); i++)
    {
      for (std::size_t j = 0; j < xs.size(); j++)
      {
        const T & a = xs[i];
        const T & b = xs[j];
        EXPECT_EQ(!(a < b) && !(b < a), a == b) << i << " and " << j;
        EXPECT_FALSE(a < b && b < a) << i << " and " << j;
      }
    }
  }

  SmtSolver s;
};

GTEST_ALLOW_UNINSTANTIATED_PARAMETERIZED_TEST(DatatypeOrderTest);
class DatatypeOrderTest : public SortOrderTest
{
};

TEST_P(SortOrderTest, AgreesWithEquality)
{
  Sort boolsort = s->make_sort(SortKind::BOOL);
  Sort bvsort = s->make_sort(SortKind::BV, 4);
  expect_consistent(
      SortVec{ boolsort,
               bvsort,
               s->make_sort(SortKind::BV, 4),
               s->make_sort(SortKind::BV, 8),
               s->make_sort(SortKind::FUNCTION, SortVec{ bvsort, bvsort }),
               s->make_sort(SortKind::ARRAY, bvsort, bvsort),
               s->make_sort(SortKind::ARRAY, bvsort, bvsort),
               Sort() });
  std::set<Sort> ordered{ bvsort, s->make_sort(SortKind::BV, 4), boolsort };
  EXPECT_EQ(ordered.size(), 2u);
}

TEST_P(DatatypeOrderTest, AgreesWithEquality)
{
  Sort intsort = s->make_sort(SortKind::INT);
  DatatypeConstructorDecl nothing =
      s->make_datatype_constructor_decl("nothing");
  DatatypeConstructorDecl just = s->make_datatype_constructor_decl("just");
  s->add_selector(just, "value", intsort);
  DatatypeConstructorDecl just_again =
      s->make_datatype_constructor_decl("just");
  s->add_selector(just_again, "value", intsort);

  DatatypeDecl maybedecl = s->make_datatype_decl("maybe");
  s->add_constructor(maybedecl, s->make_datatype_constructor_decl("none"));
  Sort maybesort = s->make_sort(maybedecl);

  DatatypeDecl unitdecl = s->make_datatype_decl("unit");
  s->add_constructor(unitdecl, s->make_datatype_constructor_decl("tt"));
  Sort unitsort = s->make_sort(unitdecl);

  expect_consistent(std::vector<DatatypeConstructorDecl>{
      nothing, just, just_again, DatatypeConstructorDecl() });
  std::set<DatatypeConstructorDecl> ordered{ just, just_again };
  EXPECT_EQ(ordered.size(), 1u);

  std::vector<Datatype> datatypes{ maybesort->get_datatype(),
                                   maybesort->get_datatype(),
                                   unitsort->get_datatype(),
                                   Datatype() };
  expect_consistent(datatypes);
  EXPECT_EQ(std::set<Datatype>(datatypes.begin(), datatypes.end()).size(), 3u);
}

INSTANTIATE_TEST_SUITE_P(
    ,
    SortOrderTest,
    testing::ValuesIn(available_solver_configurations_with_generic()),
    ConfigName());

INSTANTIATE_TEST_SUITE_P(
    ,
    DatatypeOrderTest,
    testing::ValuesIn(filter_solver_configurations_with_generic(
        { SolverAttribute::THEORY_DATATYPE })),
    ConfigName());

}  // namespace

}  // namespace smt::tests
