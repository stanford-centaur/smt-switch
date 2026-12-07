/*!
 * \file test-printing.cpp
 * \brief Tests that the solver's own executable answers what the printing
 *        solver writes the same way the library did
 * \author Yoni Zohar
 * \author Áron Ricardo Perez-Lopez
 * \date 2026
 * \copyright See the LICENSE file in the top-level source directory.
 */
#include <gtest/gtest.h>

#include <cstdint>
#include <exception>
#include <memory>
#include <sstream>
#include <string>
#include <unordered_set>
#include <vector>

#include "available_solvers.h"
#include "exec_utils.h"
#include "smt-switch/exceptions.h"
#include "smt-switch/ops.h"
#include "smt-switch/printing_solver.h"
#include "smt-switch/result.h"
#include "smt-switch/smt_defs.h"
#include "smt-switch/solver.h"
#include "smt-switch/solver_enums.h"
#include "smt-switch/sort.h"

namespace smt::tests {

namespace {

/** The flags that have a solver's executable read a printed session given
 *  as a file
 */
std::string replay_flags(solvers::Kind kind)
{
  switch (kind)
  {
    case solvers::BTOR: return "--incremental";
    case solvers::BZLA: return "";
    case solvers::CVC5: return "--incremental";
    case solvers::MSAT: return "";
    case solvers::YICES2: return "--incremental";
    case solvers::Z3: return "-smt2";
    case solvers::GENERIC: break;
  }
  throw NotImplementedException("No executable for " + to_string(kind));
}

/** The configurations with all the attributes whose solver has an
 *  executable
 */
std::vector<SolverConfiguration> replayable(
    const std::unordered_set<SolverAttribute> & attributes)
{
  std::vector<SolverConfiguration> result;
  for (SolverConfiguration sc :
       filter_solver_configurations_with_generic(attributes))
  {
    if (!solver_binary(sc.solver_kind).empty())
    {
      result.push_back(sc);
    }
  }
  return result;
}

GTEST_ALLOW_UNINSTANTIATED_PARAMETERIZED_TEST(PrintingTests);
class PrintingTests : public testing::Test,
                      public testing::WithParamInterface<SolverConfiguration>
{
 protected:
  void SetUp() override
  {
    SmtSolver wrapped = create_solver(GetParam());
    // Boolector refuses push without this. Set before printing starts, since
    // not every executable accepts it as an option; they get flags instead.
    wrapped->set_opt("incremental", "true");
    s = solvers::printing(wrapped, os);
    s->set_opt("produce-models", "true");
  }

  /** Replays what was printed, and checks that the executable answers with
   *  one of the expected lines for each command that has an answer
   */
  void expect_replay(
      const std::vector<std::unordered_set<std::string>> & expected)
  {
    solvers::Kind kind = GetParam().solver_kind;
    dump_and_run(solver_binary(kind), strbuf, expected, replay_flags(kind));
  }

  std::stringbuf strbuf;
  std::ostream os{ &strbuf };
  SmtSolver s;
};

TEST_P(PrintingTests, RefusedSetLogicIsNotPrinted)
{
  bool accepted = true;
  try
  {
    s->set_logic("NOT_A_LOGIC");
  }
  catch (std::exception &)
  {
    accepted = false;
  }
  // printed exactly when the wrapped solver accepted it
  EXPECT_EQ(strbuf.str().find("NOT_A_LOGIC") != std::string::npos, accepted);
}

GTEST_ALLOW_UNINSTANTIATED_PARAMETERIZED_TEST(PrintingBitVectorTests);
class PrintingBitVectorTests : public PrintingTests
{
 protected:
  void SetUp() override
  {
    PrintingTests::SetUp();
    set_options();
    make_symbols();
  }

  // Sets the options a test needs, which must come before the logic
  virtual void set_options() {}

  void make_symbols()
  {
    s->set_logic("QF_AUFBV");
    bvsort = s->make_sort(SortKind::BV, 8);
    b = s->make_symbol("b", s->make_sort(SortKind::BOOL));
    x = s->make_symbol("x", bvsort);
    y = s->make_symbol("y", bvsort);
  }

  Term make_bv(std::int64_t value) { return s->make_term(value, bvsort); }

  Sort bvsort;
  Term b, x, y;
};

TEST_P(PrintingBitVectorTests, Solving)
{
  Sort funsort = s->make_sort(SortKind::FUNCTION, SortVec{ bvsort, bvsort });
  Sort arrsort = s->make_sort(SortKind::ARRAY, bvsort, bvsort);
  Term f = s->make_symbol("f", funsort);
  Term arr = s->make_symbol("arr", arrsort);

  // Equal indices that read differently from the array, or that the
  // function maps apart, are unsatisfiable. In a pushed context, so that
  // popping it makes room for a satisfiable query.
  Term reads = s->make_term(Op::Equal,
                            s->make_term(Op::Select, arr, x),
                            s->make_term(Op::Select, arr, y));
  Term apps = s->make_term(
      Op::Equal, s->make_term(Op::Apply, f, x), s->make_term(Op::Apply, f, y));
  s->push(1);
  s->assert_formula(
      s->make_term(Op::And,
                   s->make_term(Op::Equal, x, y),
                   s->make_term(Op::Not, s->make_term(Op::And, reads, apps))));
  ASSERT_TRUE(s->check_sat().is_unsat());
  s->pop(1);
  s->assert_formula(s->make_term(Op::Not, b));
  ASSERT_TRUE(s->check_sat().is_sat());
  s->get_value(b);

  // MathSAT pads the parentheses of what it answers with spaces
  expect_replay({ { "unsat" }, { "sat" }, { "((b false))", "( (b false) )" } });
}

TEST_P(PrintingBitVectorTests, BitVectorArithmetic)
{
  s->assert_formula(s->make_term(Op::Equal, x, make_bv(5)));
  s->assert_formula(s->make_term(Op::Equal, y, make_bv(7)));
  // Yices keeps a sum with a coefficient as a polynomial, a square as a power
  // product and slices as arrays of bits, which each print differently
  Term sum = s->make_term(Op::BVAdd, x, s->make_term(Op::BVMul, make_bv(3), y));
  s->assert_formula(
      s->make_term(Op::Equal, s->make_term(Op::BVMul, x, x), make_bv(25)));
  Op low(Op::Extract, 3, 0);
  s->assert_formula(s->make_term(
      Op::Equal,
      s->make_term(Op::Concat, s->make_term(low, x), s->make_term(low, y)),
      make_bv(0x57)));
  s->assert_formula(s->make_term(Op::Distinct,
                                 s->make_term(low, x),
                                 s->make_term(Op(Op::Extract, 7, 4), y)));
  s->assert_formula(
      s->make_term(Op::Equal,
                   s->make_term(Op::Ite, s->make_term(Op::BVUlt, x, y), x, y),
                   x));
  ASSERT_TRUE(s->check_sat().is_sat());
  s->push(1);
  s->assert_formula(s->make_term(Op::Distinct, sum, make_bv(26)));
  ASSERT_TRUE(s->check_sat().is_unsat());
  s->pop(1);

  expect_replay({ { "sat" }, { "unsat" } });
}

GTEST_ALLOW_UNINSTANTIATED_PARAMETERIZED_TEST(PrintingUninterpretedSortTests);
class PrintingUninterpretedSortTests : public PrintingBitVectorTests
{
};

TEST_P(PrintingUninterpretedSortTests, DeclaresSorts)
{
  Sort us = s->make_sort("S", 0);
  Sort funsort = s->make_sort(SortKind::FUNCTION, SortVec{ bvsort, us });
  Term g = s->make_symbol("g", funsort);
  Term u = s->make_symbol("u", us);
  s->assert_formula(s->make_term(Op::Equal, s->make_term(Op::Apply, g, x), u));
  ASSERT_TRUE(s->check_sat().is_sat());

  expect_replay({ { "sat" } });
}

GTEST_ALLOW_UNINSTANTIATED_PARAMETERIZED_TEST(PrintingUnsatCoreTests);
class PrintingUnsatCoreTests : public PrintingBitVectorTests
{
 protected:
  void set_options() override
  {
    s->set_opt("produce-unsat-assumptions", "true");
  }
};

TEST_P(PrintingUnsatCoreTests, UnsatAssumptions)
{
  s->assert_formula(s->make_term(Op::Not, b));
  ASSERT_TRUE(s->check_sat_assuming(TermVec{ b }).is_unsat());
  UnorderedTermSet assumptions;
  s->get_unsat_assumptions(assumptions);

  // MathSAT pads the parentheses of what it answers with spaces
  expect_replay({ { "unsat" }, { "(b)", "( b )" } });
}

GTEST_ALLOW_UNINSTANTIATED_PARAMETERIZED_TEST(PrintingRealTests);
class PrintingRealTests : public PrintingTests
{
 protected:
  void SetUp() override
  {
    PrintingTests::SetUp();
    s->set_logic("QF_LRA");
    realsort = s->make_sort(SortKind::REAL);
    x = s->make_symbol("x", realsort);
    y = s->make_symbol("y", realsort);
  }

  Sort realsort;
  Term x, y;
};

TEST_P(PrintingRealTests, NegativesAndFractions)
{
  // 2x = -1 and y = x - 3, so x is -1/2 and y is -7/2
  s->assert_formula(
      s->make_term(Op::Equal,
                   s->make_term(Op::Mult, s->make_term(2, realsort), x),
                   s->make_term(-1, realsort)));
  s->assert_formula(s->make_term(
      Op::Equal, y, s->make_term(Op::Minus, x, s->make_term(3, realsort))));
  ASSERT_TRUE(s->check_sat().is_sat());
  s->push(1);
  s->assert_formula(
      s->make_term(Op::Distinct, y, s->make_term("-7/2", realsort)));
  ASSERT_TRUE(s->check_sat().is_unsat());
  s->pop(1);

  expect_replay({ { "sat" }, { "unsat" } });
}

GTEST_ALLOW_UNINSTANTIATED_PARAMETERIZED_TEST(PrintingDatatypeTests);
class PrintingDatatypeTests : public PrintingTests
{
};

TEST_P(PrintingDatatypeTests, DeclaresDatatypes)
{
  Sort intsort = s->make_sort(SortKind::INT);
  DatatypeDecl listdecl = s->make_datatype_decl("list");
  DatatypeConstructorDecl nildecl = s->make_datatype_constructor_decl("nil");
  DatatypeConstructorDecl consdecl = s->make_datatype_constructor_decl("cons");
  s->add_selector(consdecl, "head", intsort);
  s->add_selector_self(consdecl, "tail");
  s->add_constructor(listdecl, nildecl);
  s->add_constructor(listdecl, consdecl);
  Sort listsort = s->make_sort(listdecl);

  // a one-element list is not nil
  Term l = s->make_symbol("l", listsort);
  Term nil =
      s->make_term(Op::Apply_Constructor, s->get_constructor(listsort, "nil"));
  s->assert_formula(
      s->make_term(Op::Equal,
                   l,
                   s->make_term(Op::Apply_Constructor,
                                s->get_constructor(listsort, "cons"),
                                s->make_term(5, intsort),
                                nil)));
  s->assert_formula(
      s->make_term(Op::Apply_Tester, s->get_tester(listsort, "nil"), l));
  ASSERT_TRUE(s->check_sat().is_unsat());

  expect_replay({ { "unsat" } });
}

INSTANTIATE_TEST_SUITE_P(,
                         PrintingTests,
                         testing::ValuesIn(replayable({})),
                         ConfigName());

INSTANTIATE_TEST_SUITE_P(
    ,
    PrintingBitVectorTests,
    testing::ValuesIn(replayable({ SolverAttribute::THEORY_BV })),
    ConfigName());

INSTANTIATE_TEST_SUITE_P(
    ,
    PrintingUninterpretedSortTests,
    testing::ValuesIn(replayable({ SolverAttribute::THEORY_BV,
                                   SolverAttribute::UNINTERP_SORT })),
    ConfigName());

INSTANTIATE_TEST_SUITE_P(
    ,
    PrintingUnsatCoreTests,
    testing::ValuesIn(replayable({ SolverAttribute::THEORY_BV,
                                   SolverAttribute::UNSAT_CORE })),
    ConfigName());

INSTANTIATE_TEST_SUITE_P(
    ,
    PrintingRealTests,
    testing::ValuesIn(replayable({ SolverAttribute::THEORY_REAL })),
    ConfigName());

INSTANTIATE_TEST_SUITE_P(
    ,
    PrintingDatatypeTests,
    testing::ValuesIn(replayable({ SolverAttribute::THEORY_DATATYPE })),
    ConfigName());

}  // namespace

}  // namespace smt::tests
