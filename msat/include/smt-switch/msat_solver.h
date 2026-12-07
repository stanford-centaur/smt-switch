/*!
 * \file msat_solver.h
 * \brief MathSAT implementation of AbsSmtSolver
 * \author Makai Mann
 * \date 2019
 * \copyright See the LICENSE file in the top-level source directory.
 */
#ifndef SMT_SWITCH_MSAT_SOLVER_H
#define SMT_SWITCH_MSAT_SOLVER_H

#include <mathsat.h>

#include <cstddef>
#include <cstdint>
#include <string>
#include <unordered_map>
#include <vector>

#include "smt-switch/msat_term_builder.h"
#include "smt-switch/option_utils.h"
#include "smt-switch/smt_defs.h"
#include "smt-switch/solver.h"

namespace smt {
/**
   Msat Solver
 */
class MsatSolver : public AbsSmtSolver, public MsatTermBuilder
{
 public:
  MsatSolver();
  MsatSolver(const MsatSolver &) = delete;
  MsatSolver & operator=(const MsatSolver &) = delete;
  /** Sets an option. Refused once the environment exists: MathSAT makes
   *  every sort and term in it, so the first sort, term, assertion, check
   *  or push creates it, which fixes the configuration. time-limit, in
   *  seconds with zero for none, is not part of the configuration and is
   *  accepted at any time.
   */
  void set_opt(const std::string & option, const std::string & value) override;
  /** Sets the logic. Once the environment exists, as for set_opt, or once
   *  a logic was set, only that same logic is accepted, and it changes
   *  nothing. With no logic set, the environment is made from MathSAT's
   *  plain configuration, which has every theory and so counts as ALL.
   */
  void set_logic(const std::string & logic_name) override;
  Result check_sat() override;
  std::uint64_t get_context_level() const override;
  Term get_value(const Term & t) const override;
  UnorderedTermMap get_array_values(const Term & arr,
                                    Term & out_const_base) const override;
  void get_unsat_assumptions(UnorderedTermSet & out) const override;

  void dump_smt2(std::string filename) const override;

  // Getters and setters for advanced use / testing
  std::size_t max_assump_clauses() const;

  void set_max_assump_clauses(std::size_t m);

 protected:
  void do_assert(const Term & t) override;
  Result do_check_sat_assuming(const TermVec & assumptions) override;
  void do_push(std::uint64_t num) override;
  void do_pop(std::uint64_t num) override;
  void do_reset() override;
  void do_reset_assertions() override;

  bool valid_model = false;

  // for matching the generic check_sat_assuming interface which allows
  // arbitrary formulas rather than just (negated) boolean constants
  std::unordered_map<std::size_t, msat_term>
      assumption_map_ = {};  ///< maps msat_term labels to assumptions
  std::vector<msat_term>
      base_assertions_ = {};  ///< assertions at context level 0
                              ///< to be re-added after resetting to clear old
                              ///< clauses added for assumptions
  std::size_t num_assump_clauses_ = 0;  ///< counts how many assumption clauses
                                        ///< are added
  std::size_t max_assump_clauses_ = 10000;  ///< number of assumption clauses
                                            ///< before clearing them
  bool last_query_assuming = true;          ///< set to true if last query was
                                    ///< check-sat-assuming (as opposed to
                                    ///< just check-sat), whose labels the
                                    ///< unsat assumptions are read from
  bool last_unsat = false;  ///< whether the last check answered unsat, the
                            ///< only answer unsat assumptions follow

  // clears assumption clauses
  // needed to simulate the same check_sat_assuming interface as other solvers
  // called before a check-sat or check-sat-assuming call
  void clear_assumption_clauses();

  // helper function for creating labels for assumptions
  msat_term label(msat_term p) const;

  backend::options::TimeLimit time_limit = {};  ///< zero means no limit

  /** Runs a query under the time limit, if one is set
   *  @param labels the assumption labels for msat_solve_with_assumptions,
   *         or null for msat_solve
   *  @param timed_out set to whether the limit stopped the query
   *  @return MathSAT's result
   */
  msat_result solve(const std::vector<msat_term> & labels, bool & timed_out);
};

}  // namespace smt

#endif  // SMT_SWITCH_MSAT_SOLVER_H
