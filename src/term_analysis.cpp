/*!
 * \file term_analysis.cpp
 * \brief Theory atoms of formulas and the symbols that justify a model value
 * \author Áron Ricardo Perez-Lopez
 * \date 2026
 * \copyright See the LICENSE file in the top-level source directory.
 *
 * It defines AbsSmtSolver::get_theory_atoms and
 * AbsSmtSolver::get_justifying_symbols.
 */
#include <algorithm>
#include <cstddef>
#include <functional>
#include <memory>
#include <ranges>
#include <string>
#include <vector>

#include "smt-switch/ops.h"
#include "smt-switch/smt_defs.h"
#include "smt-switch/solver.h"
#include "smt-switch/sort.h"
#include "smt-switch/term.h"
#include "smt-switch/term_visitor.h"
#include "smt-switch/visit_result.h"

namespace smt {

namespace {

// Collects the theory atoms of a formula, going through its connectives.
// With split_ites, an application with if-then-else children is visited
// once for each choice of their branches, and their conditions too.
class TheoryAtomsVisitor : public TermVisitor<UnorderedTermSet>
{
 public:
  TheoryAtomsVisitor(std::shared_ptr<const AbsSmtSolver> solver,
                     bool split_ites)
      : solver_(solver), split_ites_(split_ites)
  {
  }

 protected:
  VisitResult visit_term(const Term & term, UnorderedTermSet & out) override
  {
    if (!term->get_sort()->is_boolean() || term->is_value())
    {
      return VisitResult::Skip;
    }
    if (split_ites_)
    {
      // each child's choices: both branches of an if-then-else, else itself
      std::vector<TermVec> choices;
      bool has_ite = false;
      for (const Term & c : term)
      {
        if (c->get_op() == Op::Ite)
        {
          has_ite = true;
          const TermVec ite = c->get_children();
          visit(ite[0], out);
          choices.push_back({ ite[1], ite[2] });
        }
        else
        {
          choices.push_back({ c });
        }
      }
      if (has_ite)
      {
        // count through every combination of choices, the first fastest
        std::vector<std::size_t> picks(choices.size(), 0);
        std::size_t i = 0;
        while (i < picks.size())
        {
          TermVec children;
          for (std::size_t j = 0; j < choices.size(); ++j)
          {
            children.push_back(choices[j][picks[j]]);
          }
          visit(solver_->make_term(term->get_op(), children), out);
          for (i = 0; i < picks.size() && ++picks[i] == choices[i].size(); ++i)
          {
            picks[i] = 0;
          }
        }
        return VisitResult::Continue;
      }
    }
    if (term->is_theory_atom())
    {
      out.insert(term);
      return VisitResult::Skip;
    }
    return VisitResult::Continue;
  }

 private:
  std::shared_ptr<const AbsSmtSolver> solver_;
  bool split_ites_;
};

// Collects the symbolic constants that fix the values of terms in the
// model, following only the child that decides a term's value when one
// does
class JustificationVisitor : public TermVisitor<UnorderedTermSet>
{
 public:
  explicit JustificationVisitor(std::shared_ptr<const AbsSmtSolver> solver)
      : solver_(solver)
  {
  }

 protected:
  VisitResult visit_term(const Term & term, UnorderedTermSet & out) override
  {
    Op op = term->get_op();
    if (op.is_null())
    {
      if (term->is_symbolic_const())
      {
        out.insert(term);
      }
      return VisitResult::Skip;
    }
    const TermVec children = term->get_children();
    if (op == Op::Ite)
    {
      visit(children[0], out);
      visit(solver_->get_value(children[0])->to_bool() ? children[1]
                                                       : children[2],
            out);
      return VisitResult::Skip;
    }
    // the children's values, each asked for when the search reaches it
    const auto values = std::views::transform(
        children, std::bind_front(&AbsSmtSolver::get_value, solver_));
    auto decider = values.end();
    if (op == Op::And || op == Op::Or)
    {
      // a false conjunct or a true disjunct
      decider = std::ranges::find(values, op == Op::Or, &AbsTerm::to_bool);
    }
    else if (op == Op::Implies)
    {
      // a false premise, else a true conclusion
      const auto conclusion = values.end() - 1;
      decider = std::ranges::find(
          values.begin(), conclusion, false, &AbsTerm::to_bool);
      if (decider == conclusion && !(*conclusion)->to_bool())
      {
        decider = values.end();
      }
    }
    else if (op == Op::BVAnd || op == Op::BVNand || op == Op::BVMul)
    {
      // a zero
      decider = std::ranges::find(
          values,
          std::string(children[0]->get_sort()->get_width(), '0'),
          &AbsTerm::to_bits);
    }
    else if (op == Op::BVOr || op == Op::BVNor)
    {
      // all ones
      decider = std::ranges::find(
          values,
          std::string(children[0]->get_sort()->get_width(), '1'),
          &AbsTerm::to_bits);
    }
    if (decider != values.end())
    {
      visit(*decider.base(), out);
      return VisitResult::Skip;
    }
    return VisitResult::Continue;
  }

 private:
  std::shared_ptr<const AbsSmtSolver> solver_;
};

}  // namespace

void AbsSmtSolver::get_theory_atoms(const Term & formula,
                                    UnorderedTermSet & out,
                                    bool split_ites) const
{
  TheoryAtomsVisitor(shared_from_this(), split_ites).visit(formula, out);
}

void AbsSmtSolver::get_justifying_symbols(const Term & term,
                                          UnorderedTermSet & out) const
{
  JustificationVisitor(shared_from_this()).visit(term, out);
}

}  // namespace smt
