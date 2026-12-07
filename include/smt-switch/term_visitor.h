/*!
 * \file term_visitor.h
 * \brief Read-only term visitor class that can be inherited to inspect
 *        terms
 * \author Áron Ricardo Perez-Lopez
 * \date 2026
 * \copyright See the LICENSE file in the top-level source directory.
 *
 * Unlike IdentityWalker, it needs no solver and builds no terms, so it
 * suits collecting things from a term.
 */
#ifndef SMT_SWITCH_TERM_VISITOR_H
#define SMT_SWITCH_TERM_VISITOR_H

#include "smt-switch/smt_defs.h"
#include "smt-switch/term.h"
#include "smt-switch/visit_result.h"

namespace smt {

/** \class
 * TermVisitor class.
 * To implement your own visitor, inherit this class and implement the
 * visit_term method.
 * @tparam Out what a visit collects into, such as a TermVec or an
 *         UnorderedTermSet, which the caller owns
 */
template <class Out>
class TermVisitor
{
 public:
  virtual ~TermVisitor() = default;

  /** Visit a term and the subterms below it in pre-order, each once. A
   *  subterm this visitor visited before, in this call or an earlier one,
   *  is not visited again.
   *  @param term the term to visit
   *  @param out what visit_term collects into
   */
  void visit(const Term & term, Out & out)
  {
    TermVec to_visit({ term });
    while (!to_visit.empty())
    {
      Term t = to_visit.back();
      to_visit.pop_back();
      if (!visited_.insert(t).second)
      {
        continue;
      }
      VisitResult res = visit_term(t, out);
      if (res == VisitResult::Abort)
      {
        return;
      }
      if (res == VisitResult::Continue)
      {
        for (const Term & c : t)
        {
          to_visit.push_back(c);
        }
      }
    }
  }

 protected:
  /** Visit a single term
   *  @param term the term to visit
   *  @param out what to collect into
   *  @return what to do next
   */
  virtual VisitResult visit_term(const Term & term, Out & out) = 0;

 private:
  UnorderedTermSet visited_ = {};
};

}  // namespace smt

#endif  // SMT_SWITCH_TERM_VISITOR_H
