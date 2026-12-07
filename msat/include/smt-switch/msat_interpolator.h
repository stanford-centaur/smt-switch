/*!
 * \file msat_interpolator.h
 * \brief MathSAT implementation of AbsSmtInterpolator
 * \author Áron Ricardo Perez-Lopez
 * \date 2026
 * \copyright See the LICENSE file in the top-level source directory.
 */
#ifndef SMT_SWITCH_MSAT_INTERPOLATOR_H
#define SMT_SWITCH_MSAT_INTERPOLATOR_H

#include <chrono>
#include <string>
#include <vector>

#include "smt-switch/interpolator.h"
#include "smt-switch/msat_term_builder.h"
#include "smt-switch/smt_defs.h"

namespace smt {

class MsatInterpolator : public AbsSmtInterpolator, public MsatTermBuilder
{
 public:
  MsatInterpolator();
  MsatInterpolator(const MsatInterpolator &) = delete;
  MsatInterpolator & operator=(const MsatInterpolator &) = delete;

  void set_logic(const std::string logic) override;

 protected:
  Result compute_interpolant(const Term & A,
                             const Term & B,
                             Term & out_I) const override;
  Result compute_seq_interpolants(const TermVec & formulae,
                                  TermVec & out_I) const override;
  void do_set_opt(const std::string & option,
                  const std::string & value) override;
  void reset_backend() override;
  void reset_backend_assertions() override;
  void forget_queries() override;
  // sets the options MathSAT cannot interpolate without and the solver's
  // preferences, on construction and after reset()
  void initialize() override;

  // zero means no limit
  std::chrono::duration<double> time_limit =
      std::chrono::duration<double>::zero();

  // assertions from the last interpolation query, indexed by the context level
  // (although one can get assertions using `msat_get_asserted_formulas`,
  // the method does not guarantee that the assertions are in the correct order)
  mutable TermVec last_itp_query_assertions_ = {};
  // interpolation group for each assertion level
  mutable std::vector<int> itp_grps_ = {};
};

using MsatInterpolatingSolver [[deprecated("use MsatInterpolator")]] =
    MsatInterpolator;

}  // namespace smt

#endif  // SMT_SWITCH_MSAT_INTERPOLATOR_H
