/*!
 * \file yices2_solver.h
 * \brief Yices2 implementation of AbsSmtSolver
 * \author Amalee Wilson
 * \author Makai Mann
 * \date 2020
 * \copyright See the LICENSE file in the top-level source directory.
 */
#ifndef SMT_SWITCH_YICES2_SOLVER_H
#define SMT_SWITCH_YICES2_SOLVER_H

#include <yices_types.h>

#include <csignal>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <string>
#include <vector>

#include "smt-switch/option_utils.h"
#include "smt-switch/smt_defs.h"
#include "smt-switch/solver.h"
#include "smt-switch/yices2_term_builder.h"

namespace smt {

/**
   Yices2 Solver
 */
class Yices2Solver : public AbsSmtSolver, public Yices2TermBuilder
{
 public:
  Yices2Solver();
  void set_opt(const std::string & option, const std::string & value) override;
  void set_logic(const std::string & logic) override;
  Result check_sat() override;
  Term get_value(const Term & t) const override;
  UnorderedTermMap get_array_values(const Term & arr,
                                    Term & out_const_base) const override;
  void get_unsat_assumptions(UnorderedTermSet & out) const override;

  void dump_smt2(std::string filename) const override;

  // getters for solver-specific objects
  // for interacting with third-party Yices2-specific software

  /** @return the context, created on first use; the returned pointer keeps it
   *  and the Yices instance alive, so it stays usable after reset() or this
   *  solver's destruction, though this solver then stops using it. Throws
   *  IncorrectUsageException if Yices rejects the configuration.
   */
  std::shared_ptr<context_t> get_context();

  /** @return the configuration get_context() creates the context from */
  ctx_config_t * get_config();

  // Yices2Interpolator accepts options and logics as this solver does, for
  // the solvers it answers its queries with.

  /** Refuses an option, or a value of it, that Yices2 cannot accept
   *  @param option the option
   *  @param value the value given for it
   *  @throws NotImplementedException if Yices2 does not support the option
   *          or the value
   *  @throws IncorrectUsageException for a value that is not one of the
   *          option's
   */
  static void check_option(const std::string & option,
                           const std::string & value);

  /** @param logic a logic
   *  @return the logic Yices2 is configured for: logic itself, or QF_NIA
   *          for a QF_EIA this build of Yices2 lacks
   *  @throws IncorrectUsageException if it is not an SMT-LIB logic
   *  @throws NotImplementedException if Yices2 cannot use it
   */
  static std::string yices_logic(const std::string & logic);

 protected:
  void do_assert(const Term & t) override;
  Result do_check_sat_assuming(const TermVec & assumptions) override;
  void do_push(std::uint64_t num) override;
  void do_pop(std::uint64_t num) override;
  void do_reset() override;
  void do_reset_assertions() override;

  /** The context, created by get_context() on first use. Yices applies a
   *  configuration only when it creates a context, so the logic and any
   *  option that changes config must be set before then.
   */
  std::shared_ptr<context_t> ctx = nullptr;
  /** Frees a configuration */
  struct ConfigDeleter
  {
    void operator()(ctx_config_t * c) const;
  };
  using ConfigPointer = std::unique_ptr<ctx_config_t, ConfigDeleter>;

  ConfigPointer config;

  // workaround for: https://github.com/makaimann/smt-switch/issues/218
  std::uint64_t pushes_after_unsat = 0;  ///< how many pushes after trivial
                                         ///< unsat context status

  backend::options::TimeLimit time_limit = {};  ///< zero means no limit
  struct sigaction program_alarm_action = {};  ///< the program's SIGALRM action

  // Yices cannot list a context's assertions, so dump_smt2 writes these:
  // the logic given to set_logic, ALL for none, since SMT-LIB declares
  // nothing before set-logic, the formulas asserted and not popped, and
  // how many of them came before each pushed scope
  std::string logic_ = "ALL";
  TermVec assertions = {};
  std::vector<std::size_t> scope_starts = {};

  /** Helper function for managing time limits (if one is set)
   *  Claims the SIGALRM timer, saving the program's handler, and refuses
   *  while the program's own timer is armed.
   */
  void timelimit_start();

  /** Helper function for managing time limits (if one is set)
   *  Restores the program's SIGALRM handler. Returns true iff the query
   *  was terminated due to the time limit.
   */
  bool timelimit_end();

  // to time the checks of a whole query against one limit
  friend class Yices2Interpolator;
};
}  // namespace smt

#endif  // SMT_SWITCH_YICES2_SOLVER_H
