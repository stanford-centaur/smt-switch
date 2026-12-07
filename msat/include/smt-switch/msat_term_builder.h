/*!
 * \file msat_term_builder.h
 * \brief MathSAT implementation of AbsTermBuilder
 * \author Makai Mann
 * \author Áron Ricardo Perez-Lopez
 * \date 2019
 * \copyright See the LICENSE file in the top-level source directory.
 */
#ifndef SMT_SWITCH_MSAT_TERM_BUILDER_H
#define SMT_SWITCH_MSAT_TERM_BUILDER_H

#include <mathsat.h>

#include <cstdint>
#include <memory>
#include <string>
#include <utility>
#include <vector>

#include "smt-switch/msat_env.h"
#include "smt-switch/msat_sort.h"
#include "smt-switch/msat_term.h"
#include "smt-switch/smt_defs.h"
#include "smt-switch/term_builder.h"

namespace smt {

/**
   Builds the terms and sorts of a MathSAT solver or interpolator, in an
   environment of its own. MathSAT makes every sort and term in its
   environment, which also answers the queries, and applies its configuration
   only when the environment is made, so the options and the logic are set
   here too.
 */
class MsatTermBuilder : public virtual AbsTermBuilder
{
 public:
  MsatTermBuilder(const MsatTermBuilder &) = delete;
  MsatTermBuilder & operator=(const MsatTermBuilder &) = delete;

  // The datatype methods are left to AbsTermBuilder, whose defaults throw.
  // Declaring make_sort here at all would hide AbsTermBuilder's own overloads
  // from lookup on this type, so name them back in.
  using AbsTermBuilder::make_sort;
  Sort make_sort(const std::string & name, std::uint64_t arity) const override;
  Sort make_sort(SortKind sk) const override;
  Sort make_sort(SortKind sk, std::uint64_t size) const override;
  Sort make_sort(SortKind sk, const SortVec & sorts) const override;
  Sort make_sort(const Sort & sort_con, const SortVec & sorts) const override;

  // AbsTermBuilder's string-value overloads are not declared here, and a
  // declaration of the name would otherwise hide them from lookup on a
  // MathSAT term builder. Their default throws NotImplementedException.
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

  // getters for solver-specific objects
  // for interacting with third-party MathSAT-specific software

  /** @return the environment, created on first use; the returned pointer keeps
   *  it alive, so it stays usable after a reset or this object's destruction,
   *  though this object then stops using it. Queries run on it directly have no
   *  time limit.
   */
  std::shared_ptr<msat_env> get_msat_env();

  // true once the environment exists, which fixes the configuration
  bool is_initialized() const;

 protected:
  MsatTermBuilder();

  /** Casts a term to pass to MathSAT, which would accept another
   *  environment's term as one of its own
   *  @param t the term a caller passed
   *  @return t as a MsatTerm
   *  @throws IncorrectUsageException if t was made by another solver, or
   *          by this one before a reset
   */
  std::shared_ptr<MsatTerm> get_msat_term(const Term & t) const;
  /** Casts a sort to pass to MathSAT, which would accept another
   *  environment's type as one of its own
   *  @param s the sort a caller passed
   *  @return s as a MsatSort
   *  @throws IncorrectUsageException if s was made by another solver, or
   *          by this one before a reset
   */
  std::shared_ptr<MsatSort> get_msat_sort(const Sort & s) const;

  /** Starts over with no environment and no configuration */
  void reset_terms();

  // The solver and the interpolator accept options alike.

  /** Translates an option other than time-limit to MathSAT's, and sets it
   *  in the configuration, or keeps it until there is one
   *  @param option the option
   *  @param value the value given for it
   *  @throws NotImplementedException for a value MathSAT cannot accept
   */
  void set_msat_option(const std::string & option, const std::string & value);

 private:
  /** Destroys the configuration that repr points to. */
  struct ConfigDeleter
  {
    void operator()(void * repr) const;
  };
  using ConfigPtr = std::unique_ptr<void, ConfigDeleter>;
  /** @return the configuration cfg holds, as an msat_config */
  static msat_config as_msat_config(const ConfigPtr & cfg);

 protected:
  /** The configuration and the environment made from it. Only env() hands out
   *  the environment, so no method can use one that does not exist yet. No
   *  configuration is made before one is needed, as MathSAT accepts a logic
   *  only when it makes one.
   */
  class EnvWrapper
  {
   public:
    /** Starts with no configuration. */
    EnvWrapper() = default;
    EnvWrapper(const EnvWrapper &) = delete;
    EnvWrapper & operator=(const EnvWrapper &) = delete;

    /** Sets the logic, by making MathSAT's configuration for it. Once
     *  there is a configuration, only its own logic is accepted.
     */
    void set_logic(const std::string & logic_name);
    /** @return the logic the configuration was made for, or an empty string
     *  before there is one
     */
    const std::string & get_logic() const;
    /** Sets an option, or keeps it until there is a configuration. */
    void set_option(const std::string & name, const std::string & value);

    /** @return the environment, created on first use */
    const std::shared_ptr<MsatEnv> & env();
    /** @return whether the environment exists */
    bool is_initialized() const;
    /** @return whether other is the environment, without creating it */
    bool owns(const std::shared_ptr<MsatEnv> & other) const;

    /** Drops the environment and the configuration. */
    void reset();

   private:
    // empty until a configuration is made, and again once environment owns it
    ConfigPtr cfg = nullptr;
    // the options set while there is no configuration yet, in order
    std::vector<std::pair<std::string, std::string>> pending = {};
    // the logic the configuration was made for, held by cfg or by environment,
    // ALL for the plain configuration, and empty while there is none
    std::string logic = "";
    // shared with every term and sort, so the environment lives until the
    // last of them is released, even past a reset or this object's
    // destruction
    std::shared_ptr<MsatEnv> environment = nullptr;
  };

  // mutable, as const methods such as make_sort create the environment
  mutable EnvWrapper env_wrapper_ = {};
};

}  // namespace smt

#endif  // SMT_SWITCH_MSAT_TERM_BUILDER_H
