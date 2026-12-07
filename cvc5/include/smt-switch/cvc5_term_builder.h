/*!
 * \file cvc5_term_builder.h
 * \brief cvc5 implementation of AbsTermBuilder
 * \author Makai Mann
 * \author Áron Ricardo Perez-Lopez
 * \date 2019
 * \copyright See the LICENSE file in the top-level source directory.
 */
#ifndef SMT_SWITCH_CVC5_TERM_BUILDER_H
#define SMT_SWITCH_CVC5_TERM_BUILDER_H

#include <cvc5/cvc5.h>

#include <cstdint>
#include <memory>
#include <string>
#include <unordered_map>

#include "smt-switch/cvc5_datatype.h"
#include "smt-switch/smt_defs.h"
#include "smt-switch/term_builder.h"

namespace smt {

/**
   Builds the terms and sorts of a cvc5 solver or interpolator, in a term
   manager of its own
 */
class Cvc5TermBuilder : public virtual AbsTermBuilder
{
 public:
  Cvc5TermBuilder(const Cvc5TermBuilder &) = delete;
  Cvc5TermBuilder & operator=(const Cvc5TermBuilder &) = delete;

  // Declaring make_sort here at all would hide AbsTermBuilder's own overloads
  // from lookup on this type, so name them back in.
  using AbsTermBuilder::make_sort;
  Sort make_sort(const std::string & name, std::uint64_t arity) const override;
  Sort make_sort(SortKind sk) const override;
  Sort make_sort(SortKind sk, std::uint64_t size) const override;
  Sort make_sort(SortKind sk, const SortVec & sorts) const override;
  Sort make_sort(const Sort & sort_con, const SortVec & sorts) const override;
  Sort make_sort(const DatatypeDecl & d) const override;

  DatatypeDecl make_datatype_decl(const std::string & s) const override;
  DatatypeConstructorDecl make_datatype_constructor_decl(
      const std::string & s) const override;
  void add_constructor(DatatypeDecl & dt,
                       const DatatypeConstructorDecl & con) const override;
  void add_selector(DatatypeConstructorDecl & dt,
                    const std::string & name,
                    const Sort & s) const override;
  void add_selector_self(DatatypeConstructorDecl & dt,
                         const std::string & name) const override;
  Term get_constructor(const Sort & s, std::string name) const override;
  Term get_tester(const Sort & s, std::string name) const override;
  Term get_selector(const Sort & s,
                    std::string con,
                    std::string name) const override;
  SortVec make_datatype_sorts(
      const std::vector<DatatypeDecl> & decls) const override;

  // Declaring make_term here hides the AbsTermBuilder template that accepts
  // the children as separate arguments, so name it back in.
  using AbsTermBuilder::make_term;
  Term make_term(bool b) const override;
  Term make_term(std::int64_t i, const Sort & sort) const override;
  Term make_term(const std::string & s,
                 bool useEscSequences,
                 const Sort & sort) const override;
  Term make_term(const std::wstring & s, const Sort & sort) const override;
  Term make_term(const std::string & val,
                 const Sort & sort,
                 std::uint64_t base = 10) const override;
  Term make_term(const Term & val, const Sort & sort) const override;
  Term make_symbol(const std::string & name, const Sort & sort) const override;
  Term get_symbol(const std::string & name) const override;
  Term make_param(const std::string & name, const Sort & sort) const override;
  /* build a new term */
  Term make_term(Op op, const TermVec & terms) const override;
  Term substitute(const Term & term,
                  const UnorderedTermMap & substitution_map) const override;

  /** @return the term manager of the terms and sorts made here; the returned
   *  pointer keeps it alive, so it stays usable after a reset or this object's
   *  destruction, though this object then stops using it
   */
  std::shared_ptr<cvc5::TermManager> get_term_manager();

 protected:
  Cvc5TermBuilder();

  /** A fresh cvc5 declaration of a datatype, built from what was added to
   *  it, for cvc5 to resolve into a sort
   *  @param d the declaration
   *  @return the fresh declaration
   */
  cvc5::DatatypeDecl fresh_datatype_decl(const Cvc5DatatypeDecl & d) const;

  /** Starts over with a new term manager, in which the symbols made before
   *  are not declared, so that their names can be declared again
   */
  void reset_terms();

  /** Throws NotImplementedException for a call cvc5 does not support, and
   *  IncorrectUsageException for one its API does not allow
   *  @param e the exception cvc5 raised
   */
  [[noreturn]] static void rethrow_cvc5_error(const cvc5::CVC5ApiException & e);

  std::shared_ptr<cvc5::TermManager> tm;

  // mutable, as make_symbol, which records each symbol, is const
  mutable std::unordered_map<std::string, Term> symbol_table = {};
};

}  // namespace smt

#endif  // SMT_SWITCH_CVC5_TERM_BUILDER_H
