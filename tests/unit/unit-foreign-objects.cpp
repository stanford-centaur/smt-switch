/*!
 * \file unit-foreign-objects.cpp
 * \brief Tests that a solver refuses terms, sorts and datatype declarations
 *        made by another solver
 * \author Áron Ricardo Perez-Lopez
 * \date 2026
 * \copyright See the LICENSE file in the top-level source directory.
 *
 * Each case pairs a solver with its logging twin: the bare backend when the
 * configuration is a logging solver, and the logging solver around it
 * otherwise. A term, sort or datatype declaration made by one must be
 * refused by the other, and terms of the two never compare equal.
 */
#include <gtest/gtest.h>

#include <string>
#include <unordered_set>
#include <vector>

#include "available_solvers.h"
#include "smt-switch/exceptions.h"
#include "smt-switch/ops.h"
#include "smt-switch/smt_defs.h"
#include "smt-switch/solver.h"
#include "smt-switch/sort.h"

namespace smt::tests {

namespace {

GTEST_ALLOW_UNINSTANTIATED_PARAMETERIZED_TEST(ForeignObjects);
class ForeignObjects : public testing::TestWithParam<SolverConfiguration>
{
 protected:
  void SetUp() override
  {
    const SolverConfiguration & sc = GetParam();
    s = create_solver(sc);
    other = create_solver(
        SolverConfiguration(sc.solver_kind, !sc.is_logging_solver));
    boolsort = s->make_sort(SortKind::BOOL);
    other_boolsort = other->make_sort(SortKind::BOOL);
  }

  SmtSolver s;
  SmtSolver other;
  Sort boolsort;
  Sort other_boolsort;
};

TEST_P(ForeignObjects, ForeignTermRefused)
{
  Term a = s->make_symbol("a", boolsort);
  Term b = other->make_symbol("b", other_boolsort);
  EXPECT_THROW(s->assert_formula(b), IncorrectUsageException);
  EXPECT_THROW(s->make_term(Op::And, a, b), IncorrectUsageException);
}

TEST_P(ForeignObjects, ForeignSortRefused)
{
  EXPECT_THROW(s->make_symbol("x", other_boolsort), IncorrectUsageException);
}

TEST_P(ForeignObjects, ForeignTermNotEqual)
{
  Term a = s->make_symbol("a", boolsort);
  Term b = other->make_symbol("b", other_boolsort);
  EXPECT_NE(a, b);
  EXPECT_NE(b, a);
}

TEST_P(ForeignObjects, ForeignSortNotEqual)
{
  EXPECT_NE(boolsort, other_boolsort);
  EXPECT_NE(other_boolsort, boolsort);
}

TEST_P(ForeignObjects, ForeignSortOrderedApart)
{
  EXPECT_NE(boolsort < other_boolsort, other_boolsort < boolsort);
}

INSTANTIATE_TEST_SUITE_P(
    ,
    ForeignObjects,
    testing::ValuesIn(available_solver_configurations_with_generic()),
    ConfigName());

GTEST_ALLOW_UNINSTANTIATED_PARAMETERIZED_TEST(ForeignDatatypes);
class ForeignDatatypes : public ForeignObjects
{
};

TEST_P(ForeignDatatypes, ForeignConstructorDeclRefused)
{
  DatatypeDecl list = s->make_datatype_decl("list");
  DatatypeConstructorDecl nil = other->make_datatype_constructor_decl("nil");
  EXPECT_THROW(s->add_constructor(list, nil), IncorrectUsageException);
}

TEST_P(ForeignDatatypes, ForeignDatatypeDeclRefused)
{
  DatatypeDecl list = other->make_datatype_decl("list");
  other->add_constructor(list, other->make_datatype_constructor_decl("nil"));
  EXPECT_THROW(s->make_sort(list), IncorrectUsageException);
}

TEST_P(ForeignDatatypes, ForeignDatatypeSortRefused)
{
  DatatypeDecl list = other->make_datatype_decl("list");
  other->add_constructor(list, other->make_datatype_constructor_decl("nil"));
  Sort listsort = other->make_sort(list);
  EXPECT_THROW(s->get_constructor(listsort, "nil"), IncorrectUsageException);
  EXPECT_THROW(s->get_tester(listsort, "nil"), IncorrectUsageException);
}

TEST_P(ForeignDatatypes, ForeignDatatypeNotEqual)
{
  DatatypeDecl list = s->make_datatype_decl("list");
  s->add_constructor(list, s->make_datatype_constructor_decl("nil"));
  DatatypeDecl other_list = other->make_datatype_decl("list");
  other->add_constructor(other_list,
                         other->make_datatype_constructor_decl("nil"));
  Datatype dt = s->make_sort(list)->get_datatype();
  Datatype other_dt = other->make_sort(other_list)->get_datatype();
  EXPECT_NE(dt, other_dt);
  EXPECT_NE(other_dt, dt);
  EXPECT_NE(dt < other_dt, other_dt < dt);
}

INSTANTIATE_TEST_SUITE_P(
    ,
    ForeignDatatypes,
    testing::ValuesIn(filter_solver_configurations_with_generic(
        { SolverAttribute::THEORY_DATATYPE })),
    ConfigName());

}  // namespace

}  // namespace smt::tests
