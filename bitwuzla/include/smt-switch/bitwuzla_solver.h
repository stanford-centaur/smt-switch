/*!
 * \file bitwuzla_solver.h
 * \brief Bitwuzla implementation of AbsSmtSolver
 * \author Makai Mann
 * \author Samantha Archer
 * \author Po-Chun Chien
 * \date 2021
 * \copyright See the LICENSE file in the top-level source directory.
 */
#ifndef SMT_SWITCH_BITWUZLA_SOLVER_H
#define SMT_SWITCH_BITWUZLA_SOLVER_H

#include <bitwuzla/cpp/bitwuzla.h>

#include <cstdint>
#include <memory>
#include <string>

#include "smt-switch/bitwuzla_term_builder.h"
#include "smt-switch/smt_defs.h"
#include "smt-switch/solver.h"

namespace smt {

/**
   Bzla Solver
 */
class BzlaSolver : public AbsSmtSolver, public BzlaTermBuilder
{
 public:
  BzlaSolver();
  BzlaSolver(const BzlaSolver &) = delete;
  BzlaSolver & operator=(const BzlaSolver &) = delete;
  void set_opt(const std::string & option, const std::string & value) override;
  void set_logic(const std::string & logic) override;
  Result check_sat() override;
  Term get_value(const Term & t) const override;
  UnorderedTermMap get_array_values(const Term & arr,
                                    Term & out_const_base) const override;
  void get_unsat_assumptions(UnorderedTermSet & out) const override;

  void dump_smt2(std::string filename) const override;

  // getters for solver-specific objects
  // for interacting with third-party Bitwuzla-specific software

  /** @return the Bitwuzla instance, created on first use; the returned pointer
   *  keeps it and its term manager alive, so it stays usable after reset(),
   *  reset_assertions() or this solver's destruction, though this solver then
   *  stops using it
   */
  std::shared_ptr<bitwuzla::Bitwuzla> get_bitwuzla();

  // true once the Bitwuzla instance exists, which fixes its options
  bool is_initialized() const;

  // BzlaInterpolator accepts options and logics as this solver does, for the
  // Bitwuzla instance it keeps.

  /** Translates an option to Bitwuzla's
   *  @param options the options to set it in
   *  @param option the option, other than incremental
   *  @param value the value given for it
   *  @throws NotImplementedException if Bitwuzla has no such option
   *  @throws IncorrectUsageException if Bitwuzla refuses the value
   */
  static void set_bitwuzla_option(bitwuzla::Options & options,
                                  const std::string & option,
                                  const std::string & value);

  /** Refuses a logic Bitwuzla does not accept
   *  @param logic the logic
   *  @throws IncorrectUsageException if it is not an SMT-LIB logic
   *  @throws NotImplementedException if Bitwuzla does not support it
   */
  static void check_logic(const std::string & logic);

 protected:
  void do_assert(const Term & t) override;
  Result do_check_sat_assuming(const TermVec & assumptions) override;
  void do_push(std::uint64_t num) override;
  void do_pop(std::uint64_t num) override;
  void do_reset() override;
  void do_reset_assertions() override;

  // a Bitwuzla instance together with the term manager it uses
  struct Instance;

  bitwuzla::Options options = {};
  std::shared_ptr<Instance> instance = nullptr;
  std::string logic_ = "ALL";
};

}  // namespace smt

#endif  // SMT_SWITCH_BITWUZLA_SOLVER_H
