/*!
 * \file unit-walker.cpp
 * \brief Unit tests for term walkers
 * \author Makai Mann
 * \author Allison Guman
 * \date 2020
 * \copyright See the LICENSE file in the top-level source directory.
 */
#include <gtest/gtest.h>

#include <cstddef>
#include <map>
#include <memory>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

#include "available_solvers.h"
#include "smt-switch/identity_walker.h"
#include "smt-switch/ops.h"
#include "smt-switch/smt_defs.h"
#include "smt-switch/solver.h"
#include "smt-switch/sort.h"
#include "smt-switch/term.h"
#include "smt-switch/term_builder.h"
#include "smt-switch/tree_walker.h"
#include "smt-switch/visit_result.h"

namespace smt::tests {

namespace {

GTEST_ALLOW_UNINSTANTIATED_PARAMETERIZED_TEST(UnitWalkerTests);
class UnitWalkerTests : public testing::Test,
                        public testing::WithParamInterface<SolverConfiguration>
{
 protected:
  void SetUp() override
  {
    s = create_solver(GetParam());

    bvsort = s->make_sort(SortKind::BV, 4);
    funsort = s->make_sort(SortKind::FUNCTION, SortVec{ bvsort, bvsort });
    fun2sort =
        s->make_sort(SortKind::FUNCTION, SortVec{ bvsort, bvsort, bvsort });
    arrsort = s->make_sort(SortKind::ARRAY, bvsort, bvsort);
    boolsort = s->make_sort(SortKind::BOOL);
  }
  SmtSolver s;
  Sort bvsort, funsort, fun2sort, arrsort, boolsort;
};

/* Custom Tree Walker that builds up a map assigning fresh boolean variables to
 * each occurrence of each term in the formula it visits. One example of
 * overriding visit_term to customize the behavior of the walker.
 * Class gets used in FreshVars test.
 */
GTEST_ALLOW_UNINSTANTIATED_PARAMETERIZED_TEST(IndicatorTreeWalker);
class IndicatorTreeWalker : public TreeWalker
{
  // counter with which to name fresh variables: b0, ..., bn
  int b_iter{};

  using TreeWalker::TreeWalker;

  /* builds up map assigning fresh boolean variables to each occurrence of each
   * term in the formula, where the occurrences are represented as a  pair
   * containing the formula the term appears in and the path indicating the
   * term's location in the formula it appears in. For example, the formula
   * x+2=y traversed with this custom version of visit_term will build the
   * corresponding map containing:
   *   b0 -> <x+2=y, []>, corresponding to the term x+2=y
   *   b1 -> <x+2=y, [1]>, corresponding to the term y
   *   b2 -> <x+2=y, [0]>, corresponding to the term x+2
   *   b3 -> <x+2=y, [0,1]>, corresponding to the term 2
   *   b4 -> <x+2=y, [0,0]>, corresponding to the term x
   * As in this example, each occurrence of each term in the formula should
   * correspond to a fresh variable mapping to its occurrence in the formula
   */
  VisitResult visit_term(smt::Term & formula,
                         smt::Term & term,
                         std::vector<int> & path) override
  {
    /* The walker promises that path locates term within formula. An
     * occurrence map keyed by a fresh variable cannot say so, and the
     * default visit_term, which keys the cache by the term, cannot say so
     * for a term that occurs more than once. So check it on the way past.
     */
    Term at_path = formula;
    bool path_fits = true;
    for (int child_no : path)
    {
      TermVec children(at_path->begin(), at_path->end());
      if (child_no < 0 || static_cast<std::size_t>(child_no) >= children.size())
      {
        path_fits = false;
        break;
      }
      at_path = children[static_cast<std::size_t>(child_no)];
    }
    EXPECT_TRUE(path_fits) << "path leaves " << formula;
    if (path_fits)
    {
      EXPECT_EQ(at_path, term);
    }

    Sort boolsort = solver_->make_sort(SortKind::BOOL);

    /* for each node visited, create a fresh boolean variable, bn, to map to an
     * occurrence of a term in the formula (the formula in which it occurs and
     * the path indicating the term's location in the formula)
     */
    std::string var_name = std::string("b") + std::to_string(b_iter);
    Term b = solver_->make_symbol(var_name, boolsort);
    b_iter++;

    // occurrence of the term represented by the formula in which it is found
    // and the path indicating its placement in the formula
    std::pair<Term, std::vector<int>> occ;
    occ.first = formula;
    occ.second = path;

    // for each node visited in path traversal, saves in cache mapping from
    // fresh boolean variable to the pair giving the full formula in which it
    // occurs and the path indicating its place in the formula
    save_in_cache(b, occ);

    return VisitResult::Continue;
  }
};

/** Records each occurrence it visits, skips the children of skip_at and
 *  aborts at abort_at
 */
class RecordingTreeWalker : public TreeWalker
{
 public:
  using TreeWalker::TreeWalker;

  TermVec visited = {};
  Term skip_at = {};
  Term abort_at = {};

 protected:
  VisitResult visit_term(Term &, Term & term, std::vector<int> &) override
  {
    visited.push_back(term);
    if (term == abort_at)
    {
      return VisitResult::Abort;
    }
    if (term == skip_at)
    {
      return VisitResult::Skip;
    }
    return VisitResult::Continue;
  }
};

GTEST_ALLOW_UNINSTANTIATED_PARAMETERIZED_TEST(TreeWalkerSteps);
class TreeWalkerSteps : public UnitWalkerTests
{
 protected:
  void SetUp() override
  {
    UnitWalkerTests::SetUp();
    if (!GetParam().is_logging_solver)
    {
      GTEST_SKIP() << "only a logging solver keeps the children in the order "
                      "they were built";
    }
    x = s->make_symbol("x", bvsort);
    y = s->make_symbol("y", bvsort);
    z = s->make_symbol("z", bvsort);
    a = s->make_term(Op::BVAdd, x, y);
    b = s->make_term(Op::BVAdd, y, z);
    f = s->make_term(Op::BVMul, a, b);
  }
  Term x, y, z, a, b, f;
};

TEST_P(TreeWalkerSteps, VisitsEveryOccurrenceInPreOrder)
{
  RecordingTreeWalker w(s);
  w.visit(f);
  EXPECT_EQ(w.visited, (TermVec{ f, b, z, y, a, y, x }));
}

TEST_P(TreeWalkerSteps, SkipLeavesOutTheChildren)
{
  RecordingTreeWalker w(s);
  w.skip_at = b;
  w.visit(f);
  EXPECT_EQ(w.visited, (TermVec{ f, b, a, y, x }));
}

TEST_P(TreeWalkerSteps, AbortStopsTheWalk)
{
  RecordingTreeWalker w(s);
  w.abort_at = b;
  w.visit(f);
  EXPECT_EQ(w.visited, (TermVec{ f, b }));
}

TEST_P(TreeWalkerSteps, AbortAtTheTopVisitsNothingElse)
{
  RecordingTreeWalker w(s);
  w.abort_at = f;
  w.visit(f);
  EXPECT_EQ(w.visited, (TermVec{ f }));
}

TEST_P(UnitWalkerTests, Simple)
{
  Term x = s->make_symbol("x", bvsort);
  Term xp1 = s->make_term(Op::BVAdd, x, s->make_term(1, bvsort));
  IdentityWalker iw(s);
  EXPECT_EQ(xp1, iw.visit(xp1));
  // visit a second time
  EXPECT_EQ(xp1, iw.visit(xp1));
}

TEST_P(UnitWalkerTests, SimpleSubstitution)
{
  // using IdentityWalker for substitution
  // no reason to use this over the substitute method
  // only for testing

  Term x = s->make_symbol("x", bvsort);
  Term xp1 = s->make_term(Op::BVAdd, x, s->make_term(1, bvsort));

  Term y = s->make_symbol("y", bvsort);
  Term yp1 = s->make_term(Op::BVAdd, y, s->make_term(1, bvsort));

  auto subs = std::make_shared<UnorderedTermMap>(UnorderedTermMap{ { x, y } });
  IdentityWalker iw(s, subs);
  EXPECT_EQ(yp1, iw.visit(xp1));
  // visit a second time
  EXPECT_EQ(yp1, iw.visit(xp1));
  EXPECT_EQ(subs->size(), 3);  // should contain, x, 1, and x+1
}

TEST_P(UnitWalkerTests, ArraySubstitution)
{
  // using IdentityWalker for substitution
  // no reason to use this over the substitute method
  // only for testing

  Term x = s->make_symbol("x", bvsort);
  Term arr = s->make_symbol("arr", arrsort);
  Term arrx = s->make_term(Op::Select, arr, x);

  Term x_0 = s->make_symbol("x@0", bvsort);
  Term arr_0 = s->make_symbol("arr@0", arrsort);
  Term arrx_0 = s->make_term(Op::Select, arr_0, x_0);

  auto subs = std::make_shared<UnorderedTermMap>(
      UnorderedTermMap{ { x, x_0 }, { arr, arr_0 } });
  IdentityWalker iw(s, subs);
  EXPECT_EQ(arrx_0, iw.visit(arrx));
  // visit a second time
  EXPECT_EQ(arrx_0, iw.visit(arrx));
}

TEST_P(UnitWalkerTests, FunSubstitution)
{
  // using IdentityWalker for substitution
  // no reason to use this over the substitute method
  // only for testing

  Term f = s->make_symbol("f", funsort);

  Term x = s->make_symbol("x", bvsort);
  Term fx = s->make_term(Op::Apply, f, x);

  Term y = s->make_symbol("y", bvsort);
  Term fy = s->make_term(Op::Apply, f, y);

  auto subs = std::make_shared<UnorderedTermMap>(UnorderedTermMap{ { x, y } });
  IdentityWalker iw(s, subs);
  EXPECT_EQ(fy, iw.visit(fx));
  // visit a second time
  EXPECT_EQ(fy, iw.visit(fx));
}

TEST_P(UnitWalkerTests, KeepsOwnSolverPointer)
{
  Term x = s->make_symbol("x", bvsort);
  Term xp1 = s->make_term(Op::BVAdd, x, s->make_term(1, bvsort));

  Term y = s->make_symbol("y", bvsort);
  Term yp1 = s->make_term(Op::BVAdd, y, s->make_term(1, bvsort));

  auto subs = std::make_shared<UnorderedTermMap>(UnorderedTermMap{ { x, y } });
  std::unique_ptr<IdentityWalker> iw;
  {
    SmtSolver copy = s;
    iw = std::make_unique<IdentityWalker>(copy, subs);
  }
  // rebuilding x + 1 as y + 1 makes the term through the walker's solver
  EXPECT_EQ(yp1, iw->visit(xp1));
}

/* helper function to test equivalency of passed_map that TreeWalker builds up
 * against expected_map that should have been built up. gets used for all tests
 * using TreeWalker */
void mapEqual(std::map<Term, std::pair<Term, std::vector<int>>> & expected_map,
              TreeWalker::UnorderedTermPairMap const & passed_map)
{
  // test equivalence of expected_map and cache populated during the traversal
  for (auto const & x : passed_map)
  {
    // testing equivalence of topmost node (first element in pair)
    EXPECT_EQ(x.second.first, expected_map[x.first].first);
    ASSERT_EQ(x.second.second.size(), expected_map[x.first].second.size());
    // testing path equivalence
    for (std::size_t i = 0; i < x.second.second.size(); i++)
    {
      EXPECT_EQ(x.second.second[i], expected_map[x.first].second[i]);
    }
  }
}

TEST_P(UnitWalkerTests, SimpleTree)
{
  // traversal of simple formula using TreeWalker, test that cache gets built up
  // as expected

  SolverConfiguration sc = GetParam();
  if (sc.is_logging_solver)
  {
    // test only valid for logging solver

    Term x = s->make_symbol("x", bvsort);
    Term xp1 = s->make_term(Op::BVAdd, x, s->make_term(1, bvsort));

    auto passed_map = std::make_shared<TreeWalker::UnorderedTermPairMap>();
    TreeWalker iw(s, passed_map);

    std::pair<Term, std::vector<int>> p1;
    p1 = iw.visit(xp1);
    Term xp11 = p1.first;
    EXPECT_EQ(xp1, xp11);

    // expected_map:
    // x+1: <x+1, []>
    // x: <x+1, [0]>
    // 1: <x+1, [1]>
    std::map<Term, std::pair<Term, std::vector<int>>> expected_map;
    std::pair<Term, std::vector<int>> n0;
    n0.first = xp1;
    std::vector<int> n0path;
    n0.second = n0path;
    expected_map[xp1] = n0;
    std::pair<Term, std::vector<int>> n1;
    n1.first = xp1;
    std::vector<int> n1path = { 0 };
    n1.second = n1path;
    expected_map[x] = n1;
    std::pair<Term, std::vector<int>> n2;
    n2.first = xp1;
    std::vector<int> n2path = { 1 };
    n2.second = n2path;
    expected_map[s->make_term(1, bvsort)] = n2;

    // test equivalence of expected_map and cache populated during the traversal
    mapEqual(expected_map, *passed_map);
  }
}

TEST_P(UnitWalkerTests, PathDecomp)
{
  // using TreeWalker to traverse slightly more complicated formula

  SolverConfiguration sc = GetParam();
  if (sc.is_logging_solver)
  {
    // construct y=(x+1)+y
    Term x = s->make_symbol("x", bvsort);
    Term y = s->make_symbol("y", bvsort);
    Term xp1 = s->make_term(Op::BVAdd, x, s->make_term(1, bvsort));
    Term xp1py = s->make_term(Op::BVAdd, xp1, y);
    Term yexp1py = s->make_term(Op::Equal, y, xp1py);

    /* expected_map:
     * y=x+1+y: <y=x+1+y, []>
     * y: <y=x+1+y, [0]>
     * x+1+y: <y=x+1+y, [1]>
     * x+1: <y=x+1+y, [1,0]
     * x: <y=x+1+y, [1,0,0]>
     * 1: <y=x+1+y, [1,0,1]>
     */
    std::map<Term, std::pair<Term, std::vector<int>>> expected_map;
    // y=x+1+y -> <y=x+1+y, []>
    std::pair<Term, std::vector<int>> n0;
    n0.first = yexp1py;
    std::vector<int> n0path;
    n0.second = n0path;
    expected_map[yexp1py] = n0;
    // y -> <y=x+1+y, [0]>
    std::pair<Term, std::vector<int>> n3;
    n3.first = yexp1py;
    std::vector<int> n3path = { 0 };
    n3.second = n3path;
    expected_map[y] = n3;
    // x+1+y -> <y=x+1+y, [1]>
    std::pair<Term, std::vector<int>> n1;
    n1.first = yexp1py;
    std::vector<int> n1path = { 1 };
    n1.second = n1path;
    expected_map[xp1py] = n1;
    // x+1 -> <y=x+1+y, [1,0]
    std::pair<Term, std::vector<int>> n2;
    n2.first = yexp1py;
    std::vector<int> n2path = { 1, 0 };
    n2.second = n2path;
    expected_map[xp1] = n2;
    // y -> <y=x+1+y, [1,1]> (gets overwritten)
    // x -> <y=x+1+y, [1,0,0]>
    std::pair<Term, std::vector<int>> n4;
    n4.first = yexp1py;
    std::vector<int> n4path = { 1, 0, 0 };
    n4.second = n4path;
    expected_map[x] = n4;
    // 1 -> <y=x+1+y, [1,0,1]>
    std::pair<Term, std::vector<int>> n5;
    n5.first = yexp1py;
    std::vector<int> n5path = { 1, 0, 1 };
    n5.second = n5path;
    expected_map[s->make_term(1, bvsort)] = n5;

    auto passed_map = std::make_shared<TreeWalker::UnorderedTermPairMap>();
    TreeWalker iw(s, passed_map);

    std::pair<Term, std::vector<int>> p1;
    p1 = iw.visit(yexp1py);

    // check that the cache populated by TreeWalker is equivalent to the
    // expected map
    mapEqual(expected_map, *passed_map);
  }
}

TEST_P(UnitWalkerTests, PathTests1)
{
  // testing traversal using TreeWalker for formula with repeated values

  SolverConfiguration sc = GetParam();
  if (sc.is_logging_solver)
  {
    // test only valid for logging solver
    // construct (x+x)={(y+y)+[(x+2)-(x+x)]}
    Term x = s->make_symbol("x", bvsort);
    Term y = s->make_symbol("y", bvsort);
    Term xpx = s->make_term(Op::BVAdd, x, x);
    Term ypy = s->make_term(Op::BVAdd, y, y);
    Term xp2 = s->make_term(Op::BVAdd, x, s->make_term(2, bvsort));
    Term lmt = s->make_term(Op::BVSub, xp2, xpx);
    Term rhs = s->make_term(Op::BVAdd, ypy, lmt);
    Term fullform = s->make_term(Op::Equal, xpx, rhs);

    /* expected_map:
     * (x+x)={(y+y)+[(x+2)-(x+x)]}: <(x+x)={(y+y)+[(x+2)-(x+x)]}, []>
     * x+x: <(x+x)={(y+y)+[(x+2)-(x+x)]}, [0]>
     * x: <(x+x)={(y+y)+[(x+2)-(x+x)]}, [0,0]>
     * (y+y)+[(x+2)-(x+x)]: <(x+x)={(y+y)+[(x+2)-(x+x)]}, [1]>
     * y+y: <(x+x)={(y+y)+[(x+2)-(x+x)]}, [1,0]>
     * y: <(x+x)={(y+y)+[(x+2)-(x+x)]}, [1,0,0]>
     * x+2: <(x+x)={(y+y)+[(x+2)-(x+x)]}, [1,1,0]>
     * 2: <(x+x)={(y+y)+[(x+2)-(x+x)]}, [1,1,0,1]>
     * (x+2)-(x+x): <(x+x)={(y+y)+[(x+2)-(x+x)]}, [1,1]>
     */
    std::map<Term, std::pair<Term, std::vector<int>>> expected_map;
    // (x+x)={(y+y)+[(x+2)-(x+x)]} -> <(x+x)={(y+y)+[(x+2)-(x+x)]}, []>
    std::pair<Term, std::vector<int>> n0;
    n0.first = fullform;
    std::vector<int> n0path;
    n0.second = n0path;
    expected_map[fullform] = n0;
    // x+x -> <(x+x)={(y+y)+[(x+2)-(x+x)]}, [0]>
    std::pair<Term, std::vector<int>> n1;
    n1.first = fullform;
    std::vector<int> n1path = { 0 };
    n1.second = n1path;
    expected_map[xpx] = n1;
    // x -> <(x+x)={(y+y)+[(x+2)-(x+x)]}, [0,0]>
    std::pair<Term, std::vector<int>> n2;
    n2.first = fullform;
    std::vector<int> n2path = { 0, 0 };
    n2.second = n2path;
    expected_map[x] = n2;
    // (y+y)+[(x+2)-(x+x)] -> <(x+x)={(y+y)+[(x+2)-(x+x)]}, [1]>
    std::pair<Term, std::vector<int>> n3;
    n3.first = fullform;
    std::vector<int> n3path = { 1 };
    n3.second = n3path;
    expected_map[rhs] = n3;
    // y+y -> <(x+x)={(y+y)+[(x+2)-(x+x)]}, [1,0]>
    std::pair<Term, std::vector<int>> n4;
    n4.first = fullform;
    std::vector<int> n4path = { 1, 0 };
    n4.second = n4path;
    expected_map[ypy] = n4;
    // y -> <(x+x)={(y+y)+[(x+2)-(x+x)]}, [1,0,0]>
    std::pair<Term, std::vector<int>> n5;
    n5.first = fullform;
    std::vector<int> n5path = { 1, 0, 0 };
    n5.second = n5path;
    expected_map[y] = n5;
    // x+2 -> <(x+x)={(y+y)+[(x+2)-(x+x)]}, [1,1,0]>
    std::pair<Term, std::vector<int>> n6;
    n6.first = fullform;
    std::vector<int> n6path = { 1, 1, 0 };
    n6.second = n6path;
    expected_map[xp2] = n6;
    // 2 -> <(x+x)={(y+y)+[(x+2)-(x+x)]}, [1,1,0,1]>
    std::pair<Term, std::vector<int>> n7;
    n7.first = fullform;
    std::vector<int> n7path = { 1, 1, 0, 1 };
    n7.second = n7path;
    expected_map[s->make_term(2, bvsort)] = n7;
    // (x+2)-(x+x) -> <(x+x)={(y+y)+[(x+2)-(x+x)]}, [1,1]>
    std::pair<Term, std::vector<int>> n8;
    n8.first = fullform;
    std::vector<int> n8path = { 1, 1 };
    n8.second = n8path;
    expected_map[lmt] = n8;

    auto passed_map = std::make_shared<TreeWalker::UnorderedTermPairMap>();
    TreeWalker iw(s, passed_map);

    std::pair<Term, std::vector<int>> p1;
    p1 = iw.visit(fullform);

    // check the cache populated by TreeWalker is equivalent to the expected map
    mapEqual(expected_map, *passed_map);
  }
}

TEST_P(UnitWalkerTests, SimplePathTests1)
{
  // test traversal using TreeWalker of a single node
  SolverConfiguration sc = GetParam();
  if (sc.is_logging_solver)
  {
    Term x = s->make_symbol("x", bvsort);

    auto passed_map = std::make_shared<TreeWalker::UnorderedTermPairMap>();
    TreeWalker iw(s, passed_map);

    std::pair<Term, std::vector<int>> p1;
    p1 = iw.visit(x);

    /* expected_map:
     * x: <x, []>
     */
    std::map<Term, std::pair<Term, std::vector<int>>> expected_map;
    std::pair<Term, std::vector<int>> n0;
    n0.first = x;
    std::vector<int> n0path;
    n0.second = n0path;
    expected_map[x] = n0;

    // check the cache populated by TreeWalker is equivalent to the expected map
    mapEqual(expected_map, *passed_map);
  }
}

TEST_P(UnitWalkerTests, SimplePathTests2)
{
  // test traversal using TreeWalker of a single node

  SolverConfiguration sc = GetParam();
  if (sc.is_logging_solver)
  {
    Term bv2 = s->make_term(2, bvsort);

    auto passed_map = std::make_shared<TreeWalker::UnorderedTermPairMap>();
    TreeWalker iw(s, passed_map);

    std::pair<Term, std::vector<int>> p1;
    p1 = iw.visit(bv2);

    /* expected_map:
     * 2: <2, []>
     */
    std::map<Term, std::pair<Term, std::vector<int>>> expected_map;
    std::pair<Term, std::vector<int>> n0;
    n0.first = bv2;
    std::vector<int> n0path;
    n0.second = n0path;
    expected_map[bv2] = n0;

    // check the cache populated by TreeWalker is equivalent to the expected map
    mapEqual(expected_map, *passed_map);
  }
}

TEST_P(UnitWalkerTests, PathTests3)
{
  // test traversal using TreeWalker of formula containing ITE

  SolverConfiguration sc = GetParam();
  if (sc.is_logging_solver)
  {
    // construct full formula: (ite (x=2) x 3) = y
    Term x = s->make_symbol("x", bvsort);
    Term y = s->make_symbol("y", bvsort);
    Term xe2 = s->make_term(Op::Equal, x, s->make_term(2, bvsort));
    Term lhs = s->make_term(Op::Ite, xe2, x, s->make_term(3, bvsort));
    Term fullform = s->make_term(Op::Equal, lhs, y);

    auto passed_map = std::make_shared<TreeWalker::UnorderedTermPairMap>();
    TreeWalker iw(s, passed_map);

    std::pair<Term, std::vector<int>> p1;
    p1 = iw.visit(fullform);

    /* expected_map:
     * (ite (x=2) x 3) = y: <(ite (x=2) x 3) = y, []>
     * (ite (x=2) x 3): <(ite (x=2) x 3) = y, [0]>
     * x=2: <(ite (x=2) x 3) = y, [0,0]>
     * x: <(ite (x=2) x 3) = y, [0,0,0]>
     * 2: <(ite (x=2) x 3) = y, [0,0,1]>
     * 3: <(ite (x=2) x 3) = y, [0,2]>
     * y: <(ite (x=2) x 3) = y, [1]>
     */
    std::map<Term, std::pair<Term, std::vector<int>>> expected_map;
    // (ite (x=2) x 3)=y-> <(ite (x=2) x 3) = y, []>
    std::pair<Term, std::vector<int>> n0;
    n0.first = fullform;
    std::vector<int> n0path;
    n0.second = n0path;
    expected_map[fullform] = n0;
    // (ite (x=2) x 3)-> <(ite (x=2) x 3) = y, [0]>
    std::pair<Term, std::vector<int>> n1;
    n1.first = fullform;
    std::vector<int> n1path = { 0 };
    n1.second = n1path;
    expected_map[lhs] = n1;
    // x=2-> <(ite (x=2) x 3) = y, [0,0]>
    std::pair<Term, std::vector<int>> n2;
    n2.first = fullform;
    std::vector<int> n2path = { 0, 0 };
    n2.second = n2path;
    expected_map[xe2] = n2;
    // x-> <(ite (x=2) x 3) = y, [0,0,0]>
    std::pair<Term, std::vector<int>> n3;
    n3.first = fullform;
    std::vector<int> n3path = { 0, 0, 0 };
    n3.second = n3path;
    expected_map[x] = n3;
    // 2-> <(ite (x=2) x 3) = y, [0,0,1]>
    std::pair<Term, std::vector<int>> n4;
    n4.first = fullform;
    std::vector<int> n4path = { 0, 0, 1 };
    n4.second = n4path;
    expected_map[s->make_term(2, bvsort)] = n4;
    // 3-> <(ite (x=2) x 3) = y, [0,2]>
    std::pair<Term, std::vector<int>> n5;
    n5.first = fullform;
    std::vector<int> n5path = { 0, 2 };
    n5.second = n5path;
    expected_map[s->make_term(3, bvsort)] = n5;
    // y-> <(ite (x=2) x 3) = y, [1]>
    std::pair<Term, std::vector<int>> n6;
    n6.first = fullform;
    std::vector<int> n6path = { 1 };
    n6.second = n6path;
    expected_map[y] = n6;

    // check the cache populated by TreeWalker is equivalent to the expected map
    mapEqual(expected_map, *passed_map);
  }
}

TEST_P(UnitWalkerTests, PathTestsUF1)
{
  // test traversal using TreeWalker of formula with Uninterpreted Functions

  SolverConfiguration sc = GetParam();
  if (sc.is_logging_solver)
  {
    // construct f(x) = g(x)
    Term x = s->make_symbol("x", bvsort);
    Term f = s->make_symbol("f", funsort);
    Term g = s->make_symbol("g", funsort);
    Term fx = s->make_term(Op::Apply, f, x);
    Term gx = s->make_term(Op::Apply, g, x);
    Term fullform = s->make_term(Op::Equal, fx, gx);

    auto passed_map = std::make_shared<TreeWalker::UnorderedTermPairMap>();
    TreeWalker iw(s, passed_map);

    std::pair<Term, std::vector<int>> p1;
    p1 = iw.visit(fullform);

    /* expected_map:
     * f(x)=g(x): <f(x)=g(x), []>
     * f(x): <f(x)=g(x), [0]>
     * g(x): <f(x)=g(x), [1]>
     * f: <f(x)=g(x), [0,0]>
     * g: <f(x)=g(x), [1,0]>
     * x: <f(x)=g(x), [0,1]>
     */
    std::map<Term, std::pair<Term, std::vector<int>>> expected_map;
    std::pair<Term, std::vector<int>> n0;
    // f(x)=g(x)-> <f(x)=g(x), []>
    n0.first = fullform;
    std::vector<int> n0path;
    n0.second = n0path;
    expected_map[fullform] = n0;
    // f(x)-> <f(x)=g(x), [0]>
    std::pair<Term, std::vector<int>> n1;
    n1.first = fullform;
    std::vector<int> n1path = { 0 };
    n1.second = n1path;
    expected_map[fx] = n1;
    // g(x)-> <f(x)=g(x), [1]>
    std::pair<Term, std::vector<int>> n2;
    n2.first = fullform;
    std::vector<int> n2path = { 1 };
    n2.second = n2path;
    expected_map[gx] = n2;
    // f-> <f(x)=g(x), [0,0]>
    std::pair<Term, std::vector<int>> n3;
    n3.first = fullform;
    std::vector<int> n3path = { 0, 0 };
    n3.second = n3path;
    expected_map[f] = n3;
    // g-> <f(x)=g(x), [1,0]>
    std::pair<Term, std::vector<int>> n4;
    n4.first = fullform;
    std::vector<int> n4path = { 1, 0 };
    n4.second = n4path;
    expected_map[g] = n4;
    // x-> <f(x)=g(x), [0,1]>
    std::pair<Term, std::vector<int>> n5;
    n5.first = fullform;
    std::vector<int> n5path = { 0, 1 };
    n5.second = n5path;
    expected_map[x] = n5;

    // check the cache populated by TreeWalker is equivalent to the expected map
    mapEqual(expected_map, *passed_map);
  }
}

TEST_P(UnitWalkerTests, PathTestsUF2)
{
  // test traversal using TreeWalker of formula with Uninterpreted Functions
  // that can more than one argument

  SolverConfiguration sc = GetParam();
  if (sc.is_logging_solver)
  {
    // construct f(y,z) = g(x)
    Term x = s->make_symbol("x", bvsort);
    Term y = s->make_symbol("y", bvsort);
    Term z = s->make_symbol("z", bvsort);
    Term f = s->make_symbol("f", fun2sort);
    Term g = s->make_symbol("g", funsort);
    Term fyz = s->make_term(Op::Apply, f, y, z);
    Term gx = s->make_term(Op::Apply, g, x);
    Term fullform = s->make_term(Op::Equal, fyz, gx);

    auto passed_map = std::make_shared<TreeWalker::UnorderedTermPairMap>();
    TreeWalker iw(s, passed_map);

    std::pair<Term, std::vector<int>> p1;
    p1 = iw.visit(fullform);

    /* expected_map:
     * f(y,z) = g(x): <f(y,z) = g(x), []>
     * f(y,z): <f(y,z) = g(x), [0]>
     * f: <f(y,z) = g(x), [0,0]>
     * y: <f(y,z) = g(x), [0,1]>
     * z: <f(y,z) = g(x), [0,2]>
     * g(x): <f(y,z) = g(x), [1]>
     * g: <f(y,z) = g(x), [1,0]>
     * x: <f(y,z) = g(x), [1,1]>
     */
    std::map<Term, std::pair<Term, std::vector<int>>> expected_map;
    // f(y,z) = g(x) -> <f(y,z) = g(x), []>
    std::pair<Term, std::vector<int>> n0;
    n0.first = fullform;
    std::vector<int> n0path;
    n0.second = n0path;
    expected_map[fullform] = n0;
    // f(y,z) -> <f(y,z) = g(x), [0]>
    std::pair<Term, std::vector<int>> n1;
    n1.first = fullform;
    std::vector<int> n1path = { 0 };
    n1.second = n1path;
    expected_map[fyz] = n1;
    // f -> <f(y,z) = g(x), [0,0]>
    std::pair<Term, std::vector<int>> n2;
    n2.first = fullform;
    std::vector<int> n2path = { 0, 0 };
    n2.second = n2path;
    expected_map[f] = n2;
    // y -> <f(y,z) = g(x), [0,1]>
    std::pair<Term, std::vector<int>> n3;
    n3.first = fullform;
    std::vector<int> n3path = { 0, 1 };
    n3.second = n3path;
    expected_map[y] = n3;
    // z -> <f(y,z) = g(x), [0,2]>
    std::pair<Term, std::vector<int>> n4;
    n4.first = fullform;
    std::vector<int> n4path = { 0, 2 };
    n4.second = n4path;
    expected_map[z] = n4;
    // g(x) -> <f(y,z) = g(x), [1]>
    std::pair<Term, std::vector<int>> n5;
    n5.first = fullform;
    std::vector<int> n5path = { 1 };
    n5.second = n5path;
    expected_map[gx] = n5;
    // g -> <f(y,z) = g(x), [1,0]>
    std::pair<Term, std::vector<int>> n6;
    n6.first = fullform;
    std::vector<int> n6path = { 1, 0 };
    n6.second = n6path;
    expected_map[g] = n6;
    // x -> <f(y,z) = g(x), [1,1]>
    std::pair<Term, std::vector<int>> n7;
    n7.first = fullform;
    std::vector<int> n7path = { 1, 1 };
    n7.second = n7path;
    expected_map[x] = n7;

    // check the cache populated by TreeWalker is equivalent to the expected map
    mapEqual(expected_map, *passed_map);
  }
}

TEST_P(UnitWalkerTests, FreshVars)
{
  // test traversal using IndicatorTreeWalker of formula with repeated values

  SolverConfiguration sc = GetParam();
  if (sc.is_logging_solver)
  {
    // construct full formula, (x+x) = {(y+y) + [(x+2)-(x+x)]}
    Term x = s->make_symbol("x", bvsort);
    Term y = s->make_symbol("y", bvsort);
    Term xpx = s->make_term(Op::BVAdd, x, x);
    Term ypy = s->make_term(Op::BVAdd, y, y);
    Term xp2 = s->make_term(Op::BVAdd, x, s->make_term(2, bvsort));
    Term lmt = s->make_term(Op::BVSub, xp2, xpx);
    Term rhs = s->make_term(Op::BVAdd, ypy, lmt);
    Term fullform = s->make_term(Op::Equal, xpx, rhs);

    auto passed_map = std::make_shared<TreeWalker::UnorderedTermPairMap>();
    IndicatorTreeWalker itw(s, passed_map);

    std::pair<Term, std::vector<int>> p1;
    p1 = itw.visit(fullform);

    /* expected map:
     * b0: <(x+x)={(y+y)+[(x+2)-(x+x)]} , []>, where b0 corresponds to
     * (x+x)={(y+y)+[(x+2)-(x+x)]}
     * b1: <(x+x)={(y+y)+[(x+2)-(x+x)]} , [1]>, where b1 corresponds to
     * {(y+y)+[(x+2)-(x+x)]}
     * b2: <(x+x)={(y+y)+[(x+2)-(x+x)]} , [1,1]>, where b2 corresponds to
     * [(x+2)-(x+x)]
     * b3: <(x+x)={(y+y)+[(x+2)-(x+x)]} , [1,1,1]>, where b3 corresponds to
     * (x+x)
     * b4: <(x+x)={(y+y)+[(x+2)-(x+x)]} , [1,1,1,1]>, where b4 corresponds to x
     * b5: <(x+x)={(y+y)+[(x+2)-(x+x)]} , [1,1,1,0]>, where b5 corresponds to x
     * b6: <(x+x)={(y+y)+[(x+2)-(x+x)]} , [1,1,0]>, where b6 corresponds to
     * (x+2)
     * b7: <(x+x)={(y+y)+[(x+2)-(x+x)]} , [1,1,0,1]>, where b7 corresponds to 2
     * b8: <(x+x)={(y+y)+[(x+2)-(x+x)]} , [1,1,0,0]>, where b8 corresponds to x
     * b9: <(x+x)={(y+y)+[(x+2)-(x+x)]} , [1,0]>, where b9 corresponds to (y+y)
     * b10: <(x+x)={(y+y)+[(x+2)-(x+x)]} , [1,0,1]>, where b10 corresponds to y
     * b11: <(x+x)={(y+y)+[(x+2)-(x+x)]} , [1,0,0]>, where b11 corresponds to y
     * b12: <(x+x)={(y+y)+[(x+2)-(x+x)]} , [0]>, where b12 corresponds to (x+x)
     * b13: <(x+x)={(y+y)+[(x+2)-(x+x)]} , [0,1]>, where b13 corresponds to x
     * b14: <(x+x)={(y+y)+[(x+2)-(x+x)]} , [0,0]>, where b14 corresponds to x
     */

    // manually check equivalency of cache populated by IndicatorTreeWalker with
    // the expected map expected_path variable to check against expected path
    // for each node
    std::vector<int> expected_path;
    for (auto const & p : *passed_map)
    {
      std::string name = p.first->to_string();
      if (name == "b0")
      {
        EXPECT_EQ(p.second.first, fullform);
        EXPECT_EQ(p.second.second.size(), 0);
      }
      else if (name == "b1")
      {
        EXPECT_EQ(p.second.first, fullform);
        ASSERT_EQ(p.second.second.size(), 1);
        EXPECT_EQ(p.second.second[0], 1);
      }
      else if (name == "b2")
      {
        EXPECT_EQ(p.second.first, fullform);
        expected_path = { 1, 1 };
        ASSERT_EQ(p.second.second.size(), 2);
        for (std::size_t i = 0; i < p.second.second.size(); i++)
        {
          EXPECT_EQ(p.second.second[i], expected_path[i]);
        }
      }
      else if (name == "b3")
      {
        EXPECT_EQ(p.second.first, fullform);
        expected_path = { 1, 1, 1 };
        ASSERT_EQ(p.second.second.size(), 3);
        for (std::size_t i = 0; i < p.second.second.size(); i++)
        {
          EXPECT_EQ(p.second.second[i], expected_path[i]);
        }
      }
      else if (name == "b4")
      {
        EXPECT_EQ(p.second.first, fullform);
        expected_path = { 1, 1, 1, 1 };
        ASSERT_EQ(p.second.second.size(), 4);
        for (std::size_t i = 0; i < p.second.second.size(); i++)
        {
          EXPECT_EQ(p.second.second[i], expected_path[i]);
        }
      }
      else if (name == "b5")
      {
        EXPECT_EQ(p.second.first, fullform);
        expected_path = { 1, 1, 1, 0 };
        ASSERT_EQ(p.second.second.size(), 4);
        for (std::size_t i = 0; i < p.second.second.size(); i++)
        {
          EXPECT_EQ(p.second.second[i], expected_path[i]);
        }
      }
      else if (name == "b6")
      {
        EXPECT_EQ(p.second.first, fullform);
        expected_path = { 1, 1, 0 };
        ASSERT_EQ(p.second.second.size(), 3);
        for (std::size_t i = 0; i < p.second.second.size(); i++)
        {
          EXPECT_EQ(p.second.second[i], expected_path[i]);
        }
      }
      else if (name == "b7")
      {
        EXPECT_EQ(p.second.first, fullform);
        expected_path = { 1, 1, 0, 1 };
        ASSERT_EQ(p.second.second.size(), 4);
        for (std::size_t i = 0; i < p.second.second.size(); i++)
        {
          EXPECT_EQ(p.second.second[i], expected_path[i]);
        }
      }
      else if (name == "b8")
      {
        EXPECT_EQ(p.second.first, fullform);
        expected_path = { 1, 1, 0, 0 };
        ASSERT_EQ(p.second.second.size(), 4);
        for (std::size_t i = 0; i < p.second.second.size(); i++)
        {
          EXPECT_EQ(p.second.second[i], expected_path[i]);
        }
      }
      else if (name == "b9")
      {
        EXPECT_EQ(p.second.first, fullform);
        expected_path = { 1, 0 };
        ASSERT_EQ(p.second.second.size(), 2);
        for (std::size_t i = 0; i < p.second.second.size(); i++)
        {
          EXPECT_EQ(p.second.second[i], expected_path[i]);
        }
      }
      else if (name == "b10")
      {
        EXPECT_EQ(p.second.first, fullform);
        expected_path = { 1, 0, 1 };
        ASSERT_EQ(p.second.second.size(), 3);
        for (std::size_t i = 0; i < p.second.second.size(); i++)
        {
          EXPECT_EQ(p.second.second[i], expected_path[i]);
        }
      }
      else if (name == "b11")
      {
        EXPECT_EQ(p.second.first, fullform);
        expected_path = { 1, 0, 0 };
        ASSERT_EQ(p.second.second.size(), 3);
        for (std::size_t i = 0; i < p.second.second.size(); i++)
        {
          EXPECT_EQ(p.second.second[i], expected_path[i]);
        }
      }
      else if (name == "b12")
      {
        EXPECT_EQ(p.second.first, fullform);
        expected_path = { 0 };
        ASSERT_EQ(p.second.second.size(), 1);
        for (std::size_t i = 0; i < p.second.second.size(); i++)
        {
          EXPECT_EQ(p.second.second[i], expected_path[i]);
        }
      }
      else if (name == "b13")
      {
        EXPECT_EQ(p.second.first, fullform);
        expected_path = { 0, 1 };
        ASSERT_EQ(p.second.second.size(), 2);
        for (std::size_t i = 0; i < p.second.second.size(); i++)
        {
          EXPECT_EQ(p.second.second[i], expected_path[i]);
        }
      }
      else if (name == "b14")
      {
        EXPECT_EQ(p.second.first, fullform);
        expected_path = { 0, 0 };
        ASSERT_EQ(p.second.second.size(), 2);
        for (std::size_t i = 0; i < p.second.second.size(); i++)
        {
          EXPECT_EQ(p.second.second[i], expected_path[i]);
        }
      }
      else
      {
        // no other keys should exist
        ADD_FAILURE() << "unexpected key " << name;
      }
    }
  }
}

INSTANTIATE_TEST_SUITE_P(
    ParametrizedUnitWalker,
    UnitWalkerTests,
    testing::ValuesIn(filter_solver_configurations_with_generic(
        { SolverAttribute::TERMITER })));

INSTANTIATE_TEST_SUITE_P(
    UnitWalker,
    TreeWalkerSteps,
    testing::ValuesIn(filter_solver_configurations_with_generic(
        { SolverAttribute::TERMITER })),
    ConfigName());

}  // namespace

}  // namespace smt::tests
