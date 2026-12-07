/*!
 * \file z3_solver.h
 * \brief Z3 implementation of AbsSmtSolver
 * \author Lindsey Stuntz
 * \date 2021
 * \copyright See the LICENSE file in the top-level source directory.
 */
#ifndef SMT_SWITCH_Z3_SOLVER_H
#define SMT_SWITCH_Z3_SOLVER_H

#include <z3++.h>

#include <cstdint>
#include <memory>
#include <string>
#include <unordered_map>

#include "smt-switch/smt_defs.h"
#include "smt-switch/solver.h"
#include "smt-switch/z3_context.h"
#include "smt-switch/z3_sort.h"
#include "smt-switch/z3_term.h"

namespace smt {
/**
   Z3 Solver
 */
class Z3Solver : public AbsSmtSolver
{
 public:
  Z3Solver();
  Z3Solver(const Z3Solver &) = delete;
  Z3Solver & operator=(const Z3Solver &) = delete;
  void set_opt(const std::string & option, const std::string & value) override;
  void set_logic(const std::string & logic) override;
  Result check_sat() override;
  Term get_value(const Term & t) const override;
  UnorderedTermMap get_array_values(const Term & arr,
                                    Term & out_const_base) const override;
  void get_unsat_assumptions(UnorderedTermSet & out) const override;
  // Declaring make_sort here at all would hide AbsTermBuilder's own overloads
  // from lookup on this type, so name them back in.
  using AbsSmtSolver::make_sort;
  Sort make_sort(const std::string & name, std::uint64_t arity) const override;
  Sort make_sort(const Sort & sort_con, const SortVec & sorts) const override;
  Sort make_sort(SortKind sk) const override;
  Sort make_sort(SortKind sk, std::uint64_t size) const override;
  Sort make_sort(SortKind sk, const SortVec & sorts) const override;
  Sort make_sort(const DatatypeDecl & d) const override;
  SortVec make_datatype_sorts(
      const std::vector<DatatypeDecl> & decls) const override;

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

  // AbsTermBuilder's string-value overloads are not declared here, and a
  // declaration of the name would otherwise hide them from lookup on a
  // Z3 solver. Their default throws NotImplementedException.
  using AbsSmtSolver::make_term;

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
  void dump_smt2(std::string filename) const override;

  // getters for solver-specific objects (EXPERTS ONLY)

  /** @return the context of this solver's terms and sorts; the returned pointer
   *  keeps it alive, so it stays usable after this solver's destruction
   */
  std::shared_ptr<z3::context> get_z3_context();

  /** @return the Z3 solver, created on first use; the returned pointer keeps it
   *  and its context alive, so it stays usable after reset() or this solver's
   *  destruction, though this solver then stops using it
   */
  std::shared_ptr<z3::solver> get_z3_solver();

 protected:
  void do_assert(const Term & t) override;
  Result do_check_sat_assuming(const TermVec & assumptions) override;
  void do_push(std::uint64_t num) override;
  void do_pop(std::uint64_t num) override;
  void do_reset() override;
  void do_reset_assertions() override;

  /** Unwraps a sort to pass to Z3, which would read another context's
   *  sort as one of its own
   *  @param s the sort a caller passed to this solver
   *  @return s as the Z3Sort that wraps it
   *  @throws IncorrectUsageException if s was made by another solver
   */
  std::shared_ptr<Z3Sort> get_z3_sort(const Sort & s) const;
  /** Unwraps a term to pass to Z3, which would read another context's
   *  term as one of its own
   *  @param t the term a caller passed to this solver
   *  @return t as the Z3Term that wraps it
   *  @throws IncorrectUsageException if t was made by another solver
   */
  std::shared_ptr<Z3Term> get_z3_term(const Term & t) const;

  // shared with every term and sort, so the context lives until the last of
  // them is released, even past this solver's destruction
  std::shared_ptr<Z3Context> ctx;
  // a Z3 solver together with the context it lives in
  struct Instance;

  // made for its logic by set_logic, or else as Z3's default by the first
  // assertion, check or push
  std::shared_ptr<Instance> instance = nullptr;
  // every option set so far, for slv
  z3::params solver_params;
  // mutable, as make_symbol, which records each symbol, is const
  mutable std::unordered_map<std::string, Term> symbol_table = {};
  ///< keep track of declared symbols to avoid
  ///< redeclaring

  bool last_query_assuming = false;  ///< used to determine if last query was
                                     ///< check_sat_assuming (vs just check_sat)
  bool last_unsat = false;  ///< whether the last check answered unsat, the
                            ///< only answer unsat assumptions follow
  bool models_off = false;  ///< whether produce-models was set to false,
                            ///< after which Z3 keeps no model

  // helper function
  void add_constructor(z3::sort,
                       z3::constructors &,
                       const DatatypeConstructorDecl &) const;
};
}  // namespace smt

#endif  // SMT_SWITCH_Z3_SOLVER_H
