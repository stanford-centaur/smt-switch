/*!
 * \file bitwuzla_interpolator.h
 * \brief Bitwuzla implementation of AbsSmtInterpolator
 * \author Áron Ricardo Perez-Lopez
 * \date 2026
 * \copyright See the LICENSE file in the top-level source directory.
 */
#ifndef SMT_SWITCH_BITWUZLA_INTERPOLATOR_H
#define SMT_SWITCH_BITWUZLA_INTERPOLATOR_H

#include <bitwuzla/cpp/bitwuzla.h>

#include <cstdint>
#include <memory>
#include <string>

#include "smt-switch/bitwuzla_term_builder.h"
#include "smt-switch/interpolator.h"
#include "smt-switch/smt_defs.h"

namespace smt {

class BzlaInterpolator : public AbsSmtInterpolator, public BzlaTermBuilder
{
 public:
  BzlaInterpolator();
  BzlaInterpolator(const BzlaInterpolator &) = delete;
  BzlaInterpolator & operator=(const BzlaInterpolator &) = delete;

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
  // enables interpolation, on construction and after reset()
  void initialize() override;

  /** @return the Bitwuzla instance, created on first use, which fixes the
   *  options
   */
  bitwuzla::Bitwuzla & get_bitwuzla() const;

  // the options the Bitwuzla instance is created with
  bitwuzla::Options options = {};
  // declared after the term manager it uses, in BzlaTermBuilder, so it is
  // destroyed first
  mutable std::unique_ptr<bitwuzla::Bitwuzla> bzla = nullptr;

  // assertions from the last interpolation query, indexed by the context level
  // (although one can get assertions using `bzla->get_assertions()`,
  // the method does not guarantee that the assertions are in the correct order)
  mutable TermVec last_itp_query_assertions = {};
  std::string dump_queries_prefix = "";
  mutable uint32_t itp_query_count = 0;
};

using BzlaInterpolatingSolver [[deprecated("use BzlaInterpolator")]] =
    BzlaInterpolator;

}  // namespace smt

#endif  // SMT_SWITCH_BITWUZLA_INTERPOLATOR_H
