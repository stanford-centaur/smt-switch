/*!
 * \file cvc5_solver.h
 * \brief cvc5 implementation of AbsSmtSolver
 * \author Makai Mann
 * \date 2019
 * \copyright See the LICENSE file in the top-level source directory.
 */
#ifndef SMT_SWITCH_CVC5_SOLVER_H
#define SMT_SWITCH_CVC5_SOLVER_H

#include <cvc5/cvc5.h>

#include <cstdint>
#include <memory>
#include <string>

#include "smt-switch/cvc5_term_builder.h"
#include "smt-switch/result.h"
#include "smt-switch/smt_defs.h"
#include "smt-switch/solver.h"

namespace smt {
/**
   cvc5 Solver
 */
class Cvc5Solver : public AbsSmtSolver, public Cvc5TermBuilder
{
 public:
  Cvc5Solver();
  Cvc5Solver(const Cvc5Solver &) = delete;
  Cvc5Solver & operator=(const Cvc5Solver &) = delete;
  void set_opt(const std::string & option, const std::string & value) override;
  void set_logic(const std::string & logic) override;
  Result check_sat() override;
  Term get_value(const Term & t) const override;
  UnorderedTermMap get_array_values(const Term & arr,
                                    Term & out_const_base) const override;
  void get_unsat_assumptions(UnorderedTermSet & out) const override;
  void dump_smt2(std::string filename) const override;

  // getters for solver-specific objects
  // for interacting with third-party cvc5-specific software

  /** @return the cvc5 solver; the returned pointer keeps it and its term
   *  manager alive, so it stays usable after reset() or this solver's
   *  destruction, though this solver then stops using it
   */
  std::shared_ptr<cvc5::Solver> get_cvc5_solver();

  // Cvc5Interpolator sets up the cvc5 solver it keeps, and reads its
  // answers, as this solver does.

  /** Sets the options every cvc5 solver of smt-switch starts from
   *  @param solver a new cvc5 solver
   */
  static void set_default_options(cvc5::Solver & solver);

  /** Translates an option to cvc5's and sets it
   *  @param solver the cvc5 solver to set it in
   *  @param option the option
   *  @param value the value given for it
   *  @throws NotImplementedException if cvc5 does not support the option
   *  @throws IncorrectUsageException if cvc5 refuses the value
   */
  static void set_cvc5_option(cvc5::Solver & solver,
                              const std::string & option,
                              const std::string & value);

  /** Sets the logic of a cvc5 solver
   *  @param solver the cvc5 solver
   *  @param logic the logic
   *  @throws IncorrectUsageException if it is not a logic, or the solver
   *          cannot accept a logic any more
   *  @throws NotImplementedException if cvc5 does not support it
   */
  static void set_cvc5_logic(cvc5::Solver & solver, const std::string & logic);

  /** @param r an answer of cvc5
   *  @return the same answer, with cvc5's explanation for unknown
   */
  static Result to_result(const cvc5::Result & r);

 protected:
  void do_assert(const Term & t) override;
  Result do_check_sat_assuming(const TermVec & assumptions) override;
  void do_push(std::uint64_t num) override;
  void do_pop(std::uint64_t num) override;
  void do_reset() override;
  void do_reset_assertions() override;

  // a cvc5 solver together with the term manager it uses
  struct Instance;

  std::shared_ptr<Instance> instance;
};

}  // namespace smt

#endif  // SMT_SWITCH_CVC5_SOLVER_H
