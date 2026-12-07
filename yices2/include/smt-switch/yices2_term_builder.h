/*!
 * \file yices2_term_builder.h
 * \brief Yices2 implementation of AbsTermBuilder
 * \author Amalee Wilson
 * \author Makai Mann
 * \author Áron Ricardo Perez-Lopez
 * \date 2020
 * \copyright See the LICENSE file in the top-level source directory.
 */
#ifndef SMT_SWITCH_YICES2_TERM_BUILDER_H
#define SMT_SWITCH_YICES2_TERM_BUILDER_H

#include <cstdint>
#include <string>
#include <unordered_map>

#include "smt-switch/smt_defs.h"
#include "smt-switch/term_builder.h"
#include "smt-switch/yices2_instance_ref.h"

namespace smt {

/**
   Builds the terms and sorts of a Yices2 solver or interpolator. Yices keeps
   every term in one table for the process, so only the symbols declared here
   are this object's own.
 */
class Yices2TermBuilder : public virtual AbsTermBuilder
{
 public:
  Yices2TermBuilder(const Yices2TermBuilder &) = delete;
  Yices2TermBuilder & operator=(const Yices2TermBuilder &) = delete;

  // The datatype methods are left to AbsTermBuilder, whose defaults throw.
  // Declaring make_sort here at all would hide AbsTermBuilder's own overloads
  // from lookup on this type, so name them back in.
  using AbsTermBuilder::make_sort;
  Sort make_sort(const std::string & name, std::uint64_t arity) const override;
  Sort make_sort(const Sort & sort_con, const SortVec & sorts) const override;
  Sort make_sort(SortKind sk) const override;
  Sort make_sort(SortKind sk, std::uint64_t size) const override;
  Sort make_sort(SortKind sk, const SortVec & sorts) const override;

  // AbsTermBuilder's string-value overloads are not declared here, and a
  // declaration of the name would otherwise hide them from lookup on a
  // Yices2 term builder. Their default throws NotImplementedException.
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

 protected:
  Yices2TermBuilder();

  /** Forgets the symbols declared here, so that their names can be declared
   *  again
   */
  void reset_terms();

  /** Keeps Yices set up until after the symbols here and the members of
   *  subclasses, which hold Yices objects, are destroyed
   */
  Yices2InstanceRef instance = {};

  // mutable, as make_symbol, which records each symbol, is const
  mutable std::unordered_map<std::string, Term> symbol_table = {};
  ///< Keep track of declared symbols to avoid re-declaration
  ///< Note: Yices2 has a global symbol table, but we want it
  ///< associated with each solver instance. This is why we
  ///< can't rely on yices_get_term_by_name to see if name
  ///< has already been used.
};

}  // namespace smt

#endif  // SMT_SWITCH_YICES2_TERM_BUILDER_H
