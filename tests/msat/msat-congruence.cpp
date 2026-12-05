/*!
 * \file msat-congruence.cpp
 * \brief Tests that MathSAT's congruences in interpolants read as divisible
 * \author Po-Chun Chien
 * \author Áron Ricardo Perez-Lopez
 * \date 2026
 * \copyright See the LICENSE file in the top-level source directory.
 */
#include <gtest/gtest.h>

#include <memory>
#include <string>
#include <unordered_set>

#include "smt-switch/interpolator.h"
#include "smt-switch/msat_factory.h"
#include "smt-switch/ops.h"
#include "smt-switch/result.h"
#include "smt-switch/smt_defs.h"
#include "smt-switch/solver.h"
#include "smt-switch/sort.h"
#include "smt-switch/term.h"
#include "smt-switch/term_translator.h"

namespace smt::tests {

namespace {

TEST(MsatCongruence, InterpolantReadsAsDivisible)
{
  // A gives x the parity a and B the other one, which MathSAT interpolates
  // with the congruence x = a mod 2, i.e. (_ divisible 2) of x - a. For a = 1,
  // reading x alone would make the interpolant say that x is even.
  for (int a : { 0, 1 })
  {
    SCOPED_TRACE("x = " + std::to_string(a) + " mod 2 in A");
    SmtInterpolator itp = MsatSolverFactory::create_interpolator();
    Sort intsort = itp->make_sort(SortKind::INT);
    Term x = itp->make_symbol("x", intsort);
    Term y = itp->make_symbol("y", intsort);
    Term z = itp->make_symbol("z", intsort);
    Term two = itp->make_term(2, intsort);
    Term A = itp->make_term(Op::Equal,
                            x,
                            itp->make_term(Op::Plus,
                                           itp->make_term(Op::Mult, two, y),
                                           itp->make_term(a, intsort)));
    Term B = itp->make_term(Op::Equal,
                            x,
                            itp->make_term(Op::Plus,
                                           itp->make_term(Op::Mult, two, z),
                                           itp->make_term(1 - a, intsort)));
    Term I;
    ASSERT_TRUE(itp->get_interpolant(A, B, I).is_unsat());
    std::unordered_set<Op> ops;
    I->get_ops(ops);
    EXPECT_EQ(ops.count(Op(Op::Divisible, 2)), 1u) << I;

    // a solver can take the interpolant over, as an engine does, and it is
    // still one there: A implies it and it contradicts B
    SmtSolver s = MsatSolverFactory::create(false);
    TermTranslator to_s(s);
    Term I_s = to_s.transfer_term(I, SortKind::BOOL);
    s->push();
    s->assert_formula(to_s.transfer_term(A, SortKind::BOOL));
    s->assert_formula(s->make_term(Op::Not, I_s));
    EXPECT_TRUE(s->check_sat().is_unsat()) << I;
    s->pop();
    s->push();
    s->assert_formula(I_s);
    s->assert_formula(to_s.transfer_term(B, SortKind::BOOL));
    EXPECT_TRUE(s->check_sat().is_unsat()) << I;
    s->pop();
  }
}

}  // namespace

}  // namespace smt::tests
