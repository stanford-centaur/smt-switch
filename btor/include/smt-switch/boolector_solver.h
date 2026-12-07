/*!
 * \file boolector_solver.h
 * \brief Boolector implementation of AbsSmtSolver
 * \author Makai Mann
 * \date 2019
 * \copyright See the LICENSE file in the top-level source directory.
 */
#ifndef SMT_SWITCH_BOOLECTOR_SOLVER_H
#define SMT_SWITCH_BOOLECTOR_SOLVER_H

#include <btortypes.h>

#include <chrono>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <string>
#include <unordered_map>
#include <vector>

#include "smt-switch/boolector_instance.h"
#include "smt-switch/option_utils.h"
#include "smt-switch/result.h"
#include "smt-switch/smt_defs.h"
#include "smt-switch/solver.h"

namespace smt {
/**
   Boolector Solver
 */
class BoolectorSolver : public AbsSmtSolver
{
 public:
  // might have to use std::unique_ptr<Btor>(boolector_new) and move it?
  BoolectorSolver();
  BoolectorSolver(const BoolectorSolver &) = delete;
  BoolectorSolver & operator=(const BoolectorSolver &) = delete;
  ~BoolectorSolver() override;
  void set_opt(const std::string & option, const std::string & value) override;
  void set_logic(const std::string & logic) override;
  Result check_sat() override;
  Term get_value(const Term & t) const override;
  UnorderedTermMap get_array_values(const Term & arr,
                                    Term & out_const_base) const override;
  void get_unsat_assumptions(UnorderedTermSet & out) const override;

  // The datatype methods are left to AbsTermBuilder, whose defaults throw.
  // Declaring make_sort here at all would hide AbsTermBuilder's own overloads
  // from lookup on this type, so name them back in.
  using AbsSmtSolver::make_sort;
  Sort make_sort(const std::string & name, std::uint64_t arity) const override;
  Sort make_sort(SortKind sk) const override;
  Sort make_sort(SortKind sk, std::uint64_t size) const override;
  Sort make_sort(SortKind sk, const SortVec & sorts) const override;
  Sort make_sort(const Sort & sort_con, const SortVec & sorts) const override;

  // AbsTermBuilder's string-value overloads are not declared here, and a
  // declaration of the name would otherwise hide them from lookup on a
  // Boolector solver. Their default throws NotImplementedException.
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
  void dump_smt2(std::string filename) const override;

  // getters for solver-specific objects
  // for interacting with third-party Boolector-specific software

  /** @return the Boolector instance, which the returned pointer keeps alive;
   *  after reset() or this solver's destruction it is one this solver no longer
   *  uses, and queries on it run without this solver's time limit
   */
  std::shared_ptr<Btor> get_btor();

 protected:
  void do_assert(const Term & t) override;
  Result do_check_sat_assuming(const TermVec & assumptions) override;
  void do_push(std::uint64_t num) override;
  void do_pop(std::uint64_t num) override;
  void do_reset() override;
  void do_reset_assertions() override;

  /** Unwraps a sort to pass to Boolector, which numbers sorts per instance
   *  and so would read another instance's sort as its own of that number
   *  @param s the sort a caller passed to this solver
   *  @return the Boolector sort behind s
   *  @throws IncorrectUsageException if s was made by another solver, or
   *          by this one before a reset()
   */
  BoolectorSort btor_sort(const Sort & s) const;

  // shared with every term and sort, so the instance lives until the last
  // of them is released, even past reset() or this solver's destruction
  std::shared_ptr<BoolectorInstance> btor;

  // mutable, as make_symbol, which records each symbol, is const
  mutable std::unordered_map<std::string, Term> symbol_table = {};

  bool base_context_1 = false;
  ///< if set to true, do all solving at context 1 in the solver
  ///< this then supports reset_assertions by popping and re-pushing
  ///< the context. Without it, boolector does not support
  ///< reset_assertions yet
  ///< set this flag with set_opt("base-context-1", "true")

  // Boolector gives unsat assumptions exactly when it is incremental, so
  // these record what the caller asked for: set_opt refuses the two
  // together, and get_unsat_assumptions refuses without the first
  bool unsat_assumptions = false;  ///< produce-unsat-assumptions is on
  bool incremental_off = false;    ///< incremental set false

  // Boolector dumps only the assertions at context 0, so dump_smt2 writes
  // these: the formulas asserted and not popped, and how many of them came
  // before each pushed scope
  TermVec assertions = {};
  std::vector<std::size_t> scope_starts = {};

  // Boolector holds an assumption by an internal reference only, and
  // get_unsat_assumptions cannot copy a failed one that no Term holds, so
  // the last query's assumptions are kept here
  TermVec last_assumptions = {};

  backend::options::TimeLimit time_limit = {};  ///< zero means no limit
  std::chrono::steady_clock::time_point
      deadline = {};  ///< of the running query

  /** Termination callback: tells Boolector to stop once the deadline
   *  passes. Registered for the solver's whole life, because Boolector
   *  hands it to the SAT solver only when that is first created.
   *  @param solver the BoolectorSolver whose deadline to check
   */
  static std::int32_t reached_deadline(void * solver);

  /** Runs a query under the time limit, if one is set */
  Result solve();
};
}  // namespace smt

#endif  // SMT_SWITCH_BOOLECTOR_SOLVER_H
