/*!
 * \file bitwuzla_term_builder.h
 * \brief Bitwuzla implementation of AbsTermBuilder
 * \author Makai Mann
 * \author Áron Ricardo Perez-Lopez
 * \author Samantha Archer
 * \date 2021
 * \copyright See the LICENSE file in the top-level source directory.
 */
#ifndef SMT_SWITCH_BITWUZLA_TERM_BUILDER_H
#define SMT_SWITCH_BITWUZLA_TERM_BUILDER_H

#include <bitwuzla/cpp/bitwuzla.h>

#include <cstdint>
#include <memory>
#include <string>
#include <unordered_map>

#include "smt-switch/bitwuzla_term_manager.h"
#include "smt-switch/smt_defs.h"
#include "smt-switch/term_builder.h"

namespace smt {

/**
   Builds the terms and sorts of a Bitwuzla solver or interpolator, in a term
   manager of its own
 */
class BzlaTermBuilder : public virtual AbsTermBuilder
{
 public:
  BzlaTermBuilder(const BzlaTermBuilder &) = delete;
  BzlaTermBuilder & operator=(const BzlaTermBuilder &) = delete;

  // The datatype methods are left to AbsTermBuilder, whose defaults throw.
  // Declaring make_sort here at all would hide AbsTermBuilder's own overloads
  // from lookup on this type, so name them back in.
  using AbsTermBuilder::make_sort;
  Sort make_sort(const std::string & name, std::uint64_t arity) const override;
  Sort make_sort(SortKind sk) const override;
  Sort make_sort(SortKind sk, std::uint64_t size) const override;
  Sort make_sort(SortKind sk, const SortVec & sorts) const override;
  Sort make_sort(const Sort & sort_con, const SortVec & sorts) const override;

  // AbsTermBuilder's string-value overloads are not declared here, and a
  // declaration of the name would otherwise hide them from lookup on a
  // Bitwuzla term builder. Their default throws NotImplementedException.
  using AbsTermBuilder::make_term;
  Term make_term(bool b) const override;
  Term make_term(std::int64_t i, const Sort & sort) const override;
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
  TermVec substitute_terms(
      const TermVec & term,
      const UnorderedTermMap & substitution_map) const override;

  /** @return the term manager of the terms and sorts made here; the returned
   *  pointer keeps it alive, so it stays usable after a reset or this object's
   *  destruction, though this object then stops using it
   */
  std::shared_ptr<bitwuzla::TermManager> get_term_manager();

 protected:
  BzlaTermBuilder();

  bitwuzla::Term bzla_term(const Term & t) const;
  bitwuzla::Sort bzla_sort(const Sort & s) const;

  /** Starts over with a new term manager, in which the symbols made before
   *  are not declared, so that their names can be declared again
   */
  void reset_terms();

  std::shared_ptr<BzlaTermManager> tm;

  // mutable, as make_symbol, which records each symbol, is const
  mutable std::unordered_map<std::string, Term> symbol_table = {};
};

}  // namespace smt

#endif  // SMT_SWITCH_BITWUZLA_TERM_BUILDER_H
