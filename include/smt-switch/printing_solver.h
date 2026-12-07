/*!
 * \file printing_solver.h
 * \brief Class that wraps another SmtSolver and dumps SMT-LIB that corresponds
 *        to the operations being performed
 * \author Yoni Zohar
 * \date 2020
 * \copyright See the LICENSE file in the top-level source directory.
 */
#ifndef SMT_SWITCH_PRINTING_SOLVER_H
#define SMT_SWITCH_PRINTING_SOLVER_H

#include <cstdint>
#include <functional>
#include <ostream>
#include <string>

#include "smt-switch/smt_defs.h"
#include "smt-switch/solver.h"
#include "smt-switch/term_builder.h"

namespace smt {

/**
 * A term builder that wraps another and prints the SMT-LIB declarations its
 * symbols, uninterpreted sorts and datatypes need. Creating other terms is
 * not printed, but the terms appear in the commands that use them.
 */
class PrintingTermBuilder : public virtual AbsTermBuilder
{
 public:
  /* Printed */
  // Declaring make_sort here hides the AbsTermBuilder template that accepts
  // the sorts as separate arguments, so name it back in.
  using AbsTermBuilder::make_sort;
  Sort make_sort(const std::string & name, std::uint64_t arity) const override;
  Sort make_sort(const DatatypeDecl & d) const override;
  SortVec make_datatype_sorts(
      const std::vector<DatatypeDecl> & decls) const override;
  Term make_symbol(const std::string & name, const Sort & sort) const override;

  /* Not printed */
  Term get_symbol(const std::string & name) const override;
  Term make_param(const std::string & name, const Sort & sort) const override;
  Sort make_sort(const SortKind sk) const override;
  Sort make_sort(const SortKind sk, std::uint64_t size) const override;
  Sort make_sort(const SortKind sk, const SortVec & sorts) const override;
  Sort make_sort(const Sort & sort_con, const SortVec & sorts) const override;
  // datatype declarations are recorded, and printed when their sort is made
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
  Term make_term(const Op op, const TermVec & terms) const override;

 protected:
  /** @param b the term builder that builds the terms
   *  @param os the stream to print the declarations to
   */
  PrintingTermBuilder(TermBuilder b, std::ostream & os);

  /* The wrapped term builder */
  TermBuilder wrapped_builder;
  /* A stream to dump SMT-LIB commands to */
  std::reference_wrapper<std::ostream> out_stream;
};

/**
 * A class that wraps an SMT-solver and prints corresponding
 * SMT-LIB commands.
 */
class PrintingSolver : public AbsSmtSolver, public PrintingTermBuilder
{
 public:
  PrintingSolver(SmtSolver s, std::ostream & os);
  PrintingSolver(const PrintingSolver & other) = default;
  PrintingSolver(PrintingSolver && other) = default;
  PrintingSolver & operator=(const PrintingSolver & other) = default;
  PrintingSolver & operator=(PrintingSolver && other) = default;

  /* Operators that are printed */
  Term get_value(const Term & t) const override;
  UnorderedTermMap get_array_values(const Term & arr,
                                    Term & out_const_base) const override;
  void get_unsat_assumptions(UnorderedTermSet & out) const override;
  void set_opt(const std::string & option, const std::string & value) override;
  void set_logic(const std::string & logic) override;
  Result check_sat() override;
  std::uint64_t get_context_level() const override;
  void dump_smt2(std::string filename) const override;

 protected:
  void do_assert(const Term & t) override;
  Result do_check_sat_assuming(const TermVec & assumptions) override;
  void do_push(std::uint64_t num) override;
  void do_pop(std::uint64_t num) override;
  void do_reset() override;
  void do_reset_assertions() override;

  /* The wrapped solver */
  SmtSolver wrapped_solver;
};

namespace solvers {

/** A solver that writes each command it runs to out_stream as SMT-LIB
 *  @param wrapped_solver the solver that runs the commands
 *  @param out_stream the stream to write SMT-LIB to
 *  @return a solver that dumps to out_stream each command that is executed
 */
SmtSolver printing(SmtSolver wrapped_solver, std::ostream & out_stream);

}  // namespace solvers

}  // namespace smt

#endif  // SMT_SWITCH_PRINTING_SOLVER_H
