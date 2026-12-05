/*!
 * \file msat_solver.cpp
 * \brief MathSAT implementation of AbsSmtSolver
 * \author Makai Mann
 * \date 2019
 * \copyright See the LICENSE file in the top-level source directory.
 */
#include "smt-switch/msat_solver.h"

#include <gmp.h>
#include <mathsat.h>

#include <algorithm>
#include <chrono>
#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <limits>
#include <memory>
#include <string>
#include <utility>
#include <vector>

#include "smt-switch/exceptions.h"
#include "smt-switch/msat_env.h"
#include "smt-switch/msat_sort.h"
#include "smt-switch/msat_term.h"
#include "smt-switch/ops.h"
#include "smt-switch/option_utils.h"
#include "smt-switch/result.h"
#include "smt-switch/solver_enums.h"
#include "smt-switch/solver_utils.h"
#include "smt-switch/sort.h"
#include "smt-switch/term.h"
#include "smt-switch/text_utils.h"

namespace smt {

namespace {

msat_term ext_msat_make_negate(msat_env e, msat_term t)
{
  msat_term negone = msat_make_number(e, "-1");
  return msat_make_times(e, negone, t);
}

msat_term ext_msat_make_intdiv(msat_env e, msat_term t1, msat_term t2)
{
  // SMT-LIB's div rounds t1 / t2 down for a positive t2 and up for a negative
  // one, so that the remainder is never negative. MathSAT only has floor, and
  // ceil(u) = -floor(-u), whereas floor(u) + 1 is one too large for an
  // integer u.
  msat_term res;
  msat_term div = msat_make_divide(e, t1, t2);
  msat_term div_floor = msat_make_floor(e, div);
  msat_term div_ceil =
      ext_msat_make_negate(e, msat_make_floor(e, ext_msat_make_negate(e, div)));

  if (msat_term_is_number(e, t2))
  {
    mpq_t mval;
    mpq_init(mval);
    msat_term_to_number(e, t2, mval);
    res = (mpq_sgn(mval) >= 0) ? div_floor : div_ceil;
    mpq_clear(mval);
  }
  else
  {
    msat_term zero = msat_make_number(e, "0");
    res =
        msat_make_term_ite(e, msat_make_leq(e, zero, t2), div_floor, div_ceil);
  }

  return res;
}

msat_term ext_msat_make_divisible(msat_env e, std::uint64_t n, msat_term t)
{
  mpz_t modulus;
  mpz_init_set_str(modulus, std::to_string(n).c_str(), 10);
  msat_term res =
      msat_make_int_modular_congruence(e, modulus, t, msat_make_number(e, "0"));
  mpz_clear(modulus);
  return res;
}

/** The text MathSAT gives a type
 *  @throws SolverException if MathSAT cannot print it
 */
std::string type_repr(msat_type t)
{
  char * repr = msat_type_repr(t);
  if (!repr)
  {
    throw SolverException("MathSAT failed to print a sort");
  }
  std::string res(repr);
  msat_free(repr);
  return res;
}

msat_term ext_msat_make_ite(const MsatEnv & e,
                            msat_term i,
                            msat_term t,
                            msat_term el)
{
  msat_type itype = msat_term_get_type(i);
  msat_type ttype = msat_term_get_type(t);
  msat_type eltype = msat_term_get_type(el);

  if (!msat_is_bool_type(e, itype))
  {
    std::string msg("Expecting a Boolean condition for ITE but got ");
    throw IncorrectUsageException(msg + e.to_smtlib2_term(i));
  }

  // msat_make_term_ite takes no Bool branches
  if (msat_is_bool_type(e, ttype) && msat_is_bool_type(e, eltype))
  {
    return msat_make_or(
        e, msat_make_and(e, i, t), msat_make_and(e, msat_make_not(e, i), el));
  }

  // MathSAT makes an integer-valued Real an Int, and accepts an Int branch
  // next to a Real one, so it is left to judge which branches match
  msat_term res = msat_make_term_ite(e, i, t, el);
  if (MSAT_ERROR_TERM(res))
  {
    std::string msg("Expecting ITE branches of matching sorts but got ");
    msg += type_repr(ttype);
    msg += " and ";
    msg += type_repr(eltype);
    throw IncorrectUsageException(msg);
  }
  return res;
}

msat_term ext_msat_make_mod(msat_env e, msat_term t0, msat_term t1)
{
  msat_term t0_div_t1 = ext_msat_make_intdiv(e, t0, t1);
  return msat_make_plus(
      e, t0, ext_msat_make_negate(e, msat_make_times(e, t1, t0_div_t1)));
}

msat_term ext_msat_make_pow(msat_env e, msat_term t0, msat_term t1)
{
  // msat_make_pow gives a fraction for a negative exponent and wrong answers
  // for a symbolic one
  bool natural = false;
  if (msat_term_is_number(e, t1))
  {
    mpq_t value;
    mpq_init(value);
    msat_term_to_number(e, t1, value);
    natural = mpz_cmp_ui(mpq_denref(value), 1) == 0 && mpq_sgn(value) >= 0;
    mpq_clear(value);
  }
  if (!natural)
  {
    throw NotImplementedException(
        "MathSAT can only raise to a constant non-negative integer exponent");
  }
  return msat_make_pow(e, t0, t1);
}

msat_term ext_msat_make_bv_smod(msat_env e, msat_term s, msat_term t)
{
  // From cvc5 rewrite rules
  // (bvsmod s t) abbreviates
  //     (let ((?msb_s ((_ extract |m-1| |m-1|) s))
  //           (?msb_t ((_ extract |m-1| |m-1|) t)))
  //       (let ((abs_s (ite (= ?msb_s #b0) s (bvneg s)))
  //             (abs_t (ite (= ?msb_t #b0) t (bvneg t))))
  //         (let ((u (bvurem abs_s abs_t)))
  //           (ite (= u (_ bv0 m))
  //                u
  //           (ite (and (= ?msb_s #b0) (= ?msb_t #b0))
  //                u
  //           (ite (and (= ?msb_s #b1) (= ?msb_t #b0))
  //                (bvadd (bvneg u) t)
  //           (ite (and (= ?msb_s #b0) (= ?msb_t #b1))
  //                (bvadd u t)
  //                (bvneg u))))))))

  size_t width;
  if (!msat_is_bv_type(e, msat_term_get_type(s), &width))
  {
    throw IncorrectUsageException("Expecting a bit-vector type in bvsmod");
  }
  // the one value of width 0, which has no sign bit to read
  if (width == 0)
  {
    return msat_make_bv_int_number(e, 0, 0);
  }

  msat_term one_1bit = msat_make_bv_int_number(e, 1, 1);
  msat_term zero_1bit = msat_make_bv_int_number(e, 0, 1);
  msat_term zero_width = msat_make_bv_int_number(e, 0, width);

  msat_term msb_s = msat_make_bv_extract(e, width - 1, width - 1, s);
  msat_term msb_t = msat_make_bv_extract(e, width - 1, width - 1, t);

  msat_term abs_s = msat_make_term_ite(
      e, msat_make_eq(e, msb_s, zero_1bit), s, msat_make_bv_neg(e, s));
  msat_term abs_t = msat_make_term_ite(
      e, msat_make_eq(e, msb_t, zero_1bit), t, msat_make_bv_neg(e, t));

  msat_term u = msat_make_bv_urem(e, abs_s, abs_t);

  msat_term ite_3 =
      msat_make_term_ite(e,
                         msat_make_and(e,
                                       msat_make_eq(e, msb_s, zero_1bit),
                                       msat_make_eq(e, msb_t, one_1bit)),
                         msat_make_bv_plus(e, u, t),
                         msat_make_bv_neg(e, u));
  msat_term ite_2 =
      msat_make_term_ite(e,
                         msat_make_and(e,
                                       msat_make_eq(e, msb_s, one_1bit),
                                       msat_make_eq(e, msb_t, zero_1bit)),
                         msat_make_bv_plus(e, msat_make_bv_neg(e, u), t),
                         ite_3);

  msat_term ite_1 =
      msat_make_term_ite(e,
                         msat_make_and(e,
                                       msat_make_eq(e, msb_s, zero_1bit),
                                       msat_make_eq(e, msb_t, zero_1bit)),
                         u,
                         ite_2);

  msat_term ite_0 =
      msat_make_term_ite(e, msat_make_eq(e, u, zero_width), u, ite_1);

  return ite_0;
}

/**
 * Wraps msat_make_uf and converts boolean arguments to bitvectors of size 1
 * because mathsat doesn't support UF over booleans
 */
msat_term ext_msat_make_uf(msat_env e,
                           msat_decl func,
                           std::vector<msat_term> args)
{
  std::vector<msat_term> converted_args;
  msat_type arg_type;
  for (auto a : args)
  {
    arg_type = msat_term_get_type(a);
    if (msat_is_bool_type(e, arg_type))
    {
      converted_args.push_back(
          msat_make_term_ite(e,
                             a,
                             msat_make_bv_number(e, "1", 1, 2),
                             msat_make_bv_number(e, "0", 1, 2)));
    }
    else
    {
      converted_args.push_back(a);
    }
  }

  msat_term res = msat_make_uf(e, func, converted_args.data());
  if (MSAT_ERROR_TERM(res))
  {
    throw IncorrectUsageException("Got an error term in function application");
  }
  return res;
}

/** The bit-vector of width bits whose 32-bit words, least significant
 *  first, are words, as AbsSmtSolver::bv_value_to_words gives them
 */
msat_term make_bv_value(msat_env e,
                        const std::vector<uint32_t> & words,
                        uint64_t width)
{
  // msat_make_bv_number reads a string far more slowly
  mpz_t value;
  mpz_init(value);
  // the lowest word first, each in the machine's byte order
  mpz_import(value, words.size(), -1, sizeof(uint32_t), 0, 0, words.data());
  msat_term res = msat_make_bv_mpz_number(e, value, width);
  mpz_clear(value);
  return res;
}

/** The end of a query's time limit, and whether MathSAT was stopped at it */
struct Deadline
{
  std::chrono::steady_clock::time_point time;
  bool reached;
};

/** Termination test: tells MathSAT to stop once the deadline passes
 *  @param deadline the running query's Deadline
 */
int reached_deadline(void * deadline)
{
  Deadline * d = static_cast<Deadline *>(deadline);
  if (std::chrono::steady_clock::now() >= d->time)
  {
    d->reached = true;
  }
  return d->reached;
}

/** Refuses op applied to num_args arguments, which MathSAT has no operator
 *  for
 *  @throws IncorrectUsageException where SMT-LIB does not allow that many
 *          arguments
 *  @throws NotImplementedException otherwise
 */
[[noreturn]] void throw_unsupported(const Op & op, size_t num_args)
{
  const auto arity = op.arity();
  if (num_args < arity.first || num_args > arity.second)
  {
    throw IncorrectUsageException("Can't apply " + op.to_string() + " to "
                                  + std::to_string(num_args)
                                  + (num_args == 1 ? " term" : " terms"));
  }
  throw NotImplementedException("MathSAT does not support the operator "
                                + op.to_string());
}

/** The term of op applied to one argument
 *  @throws as throw_unsupported where MathSAT has no such op
 */
msat_term unary_term(msat_env e, const Op & op, msat_term a)
{
  switch (op.kind())
  {
    case Op::Not: return msat_make_not(e, a);
    case Op::Negate: return ext_msat_make_negate(e, a);
    case Op::Abs:
      return msat_make_term_ite(e,
                                msat_make_leq(e, a, msat_make_number(e, "-1")),
                                ext_msat_make_negate(e, a),
                                a);
    case Op::To_Real: return a;
    case Op::To_Int: return msat_make_floor(e, a);
    case Op::Is_Int: return msat_make_eq(e, a, msat_make_floor(e, a));
    case Op::Divisible:
      if (op.indices[0] < 1)
      {
        throw IncorrectUsageException("Can't create divisible with index < 1");
      }
      return ext_msat_make_divisible(e, op.indices[0], a);
    case Op::Extract:
      return msat_make_bv_extract(e, op.indices[0], op.indices[1], a);
    case Op::BVNot: return msat_make_bv_not(e, a);
    case Op::BVNeg: return msat_make_bv_neg(e, a);
    case Op::Zero_Extend: return msat_make_bv_zext(e, op.indices[0], a);
    case Op::Sign_Extend: return msat_make_bv_sext(e, op.indices[0], a);
    case Op::Repeat: {
      if (op.indices[0] < 1)
      {
        throw IncorrectUsageException("Can't create repeat with index < 1");
      }
      std::uint64_t count = op.indices[0];
      std::size_t width;
      if (!msat_is_bv_type(e, msat_term_get_type(a), &width))
      {
        throw IncorrectUsageException("Can't apply " + op.to_string()
                                      + " to a non-bit-vector term");
      }
      constexpr std::uint64_t max = std::numeric_limits<std::uint64_t>::max();
      if (count > max / width)
      {
        throw IncorrectUsageException(op.to_string() + " would be wider than "
                                      + std::to_string(max) + " bits");
      }
      // MathSAT has no repeat, so double the copies for each bit of count
      // after the highest and add one more where the bit is set.
      std::uint64_t bit = std::uint64_t{ 1 } << 63;
      while ((count & bit) == 0)
      {
        bit >>= 1;
      }
      msat_term res = a;
      for (bit >>= 1; bit != 0; bit >>= 1)
      {
        res = msat_make_bv_concat(e, res, res);
        if ((count & bit) != 0)
        {
          res = msat_make_bv_concat(e, res, a);
        }
      }
      return res;
    }
    case Op::Rotate_Left: return msat_make_bv_rol(e, op.indices[0], a);
    case Op::Rotate_Right: return msat_make_bv_ror(e, op.indices[0], a);
    case Op::UBV_To_Int: return msat_make_int_from_ubv(e, a);
    case Op::SBV_To_Int: return msat_make_int_from_sbv(e, a);
    case Op::Int_To_BV: return msat_make_int_to_bv(e, op.indices[0], a);
    default: throw_unsupported(op, 1);
  }
}

/** The term of op applied to two arguments
 *  @throws as throw_unsupported where MathSAT has no such op
 */
msat_term binary_term(msat_env e, const Op & op, msat_term a, msat_term b)
{
  switch (op.kind())
  {
    case Op::And: return msat_make_and(e, a, b);
    case Op::Or: return msat_make_or(e, a, b);
    case Op::Xor:
      return msat_make_and(
          e, msat_make_or(e, a, b), msat_make_not(e, msat_make_and(e, a, b)));
    case Op::Implies: return msat_make_or(e, msat_make_not(e, a), b);
    case Op::Equal: return msat_make_eq(e, a, b);
    case Op::Distinct: return msat_make_not(e, msat_make_eq(e, a, b));
    case Op::Plus: return msat_make_plus(e, a, b);
    case Op::Minus: return msat_make_plus(e, a, ext_msat_make_negate(e, b));
    case Op::Mult: return msat_make_times(e, a, b);
    case Op::Div: return msat_make_divide(e, a, b);
    case Op::IntDiv: return ext_msat_make_intdiv(e, a, b);
    case Op::Lt: return msat_make_not(e, msat_make_leq(e, b, a));
    case Op::Le: return msat_make_leq(e, a, b);
    case Op::Gt: return msat_make_not(e, msat_make_leq(e, a, b));
    case Op::Ge: return msat_make_leq(e, b, a);
    case Op::Mod: return ext_msat_make_mod(e, a, b);
    case Op::Pow: return ext_msat_make_pow(e, a, b);
    case Op::Concat: return msat_make_bv_concat(e, a, b);
    case Op::BVAnd: return msat_make_bv_and(e, a, b);
    case Op::BVOr: return msat_make_bv_or(e, a, b);
    case Op::BVXor: return msat_make_bv_xor(e, a, b);
    case Op::BVNand: return msat_make_bv_not(e, msat_make_bv_and(e, a, b));
    case Op::BVNor: return msat_make_bv_not(e, msat_make_bv_or(e, a, b));
    case Op::BVXnor: return msat_make_bv_not(e, msat_make_bv_xor(e, a, b));
    case Op::BVComp: return msat_make_bv_comp(e, a, b);
    case Op::BVAdd: return msat_make_bv_plus(e, a, b);
    case Op::BVSub: return msat_make_bv_minus(e, a, b);
    case Op::BVMul: return msat_make_bv_times(e, a, b);
    case Op::BVUdiv: return msat_make_bv_udiv(e, a, b);
    case Op::BVSdiv: return msat_make_bv_sdiv(e, a, b);
    case Op::BVUrem: return msat_make_bv_urem(e, a, b);
    case Op::BVSrem: return msat_make_bv_srem(e, a, b);
    case Op::BVSmod: return ext_msat_make_bv_smod(e, a, b);
    case Op::BVShl: return msat_make_bv_lshl(e, a, b);
    case Op::BVAshr: return msat_make_bv_ashr(e, a, b);
    case Op::BVLshr: return msat_make_bv_lshr(e, a, b);
    case Op::BVUlt: return msat_make_bv_ult(e, a, b);
    case Op::BVUle: return msat_make_bv_uleq(e, a, b);
    case Op::BVUgt: return msat_make_not(e, msat_make_bv_uleq(e, a, b));
    case Op::BVUge: return msat_make_not(e, msat_make_bv_ult(e, a, b));
    case Op::BVSlt: return msat_make_bv_slt(e, a, b);
    case Op::BVSle: return msat_make_bv_sleq(e, a, b);
    case Op::BVSgt: return msat_make_not(e, msat_make_bv_sleq(e, a, b));
    case Op::BVSge: return msat_make_not(e, msat_make_bv_slt(e, a, b));
    case Op::Select: return msat_make_array_read(e, a, b);
    default: throw_unsupported(op, 2);
  }
}

}  // namespace

// MsatSolver implementation

MsatSolver::MsatSolver() : AbsSmtSolver(solvers::MSAT) {}

void MsatSolver::set_opt(const std::string option, const std::string value)
{
  // Note: mathsat needs options to be set on a configuration before creating an
  // environment. To handle this we lazily create the environment when needed
  // Correct usage will call set_logic / set_opt before any other calls

  // TODO although the current interface more like smt-lib, we should consider
  // passing the logic and options to the solver up front (on creation)
  // might make more sense for the API

  if (option == "incremental" || option == "produce-unsat-assumptions")
  {
    if (!backend::options::to_bool(option, value))
    {
      throw NotImplementedException("MathSAT cannot turn off " + option);
    }
    return;
  }
  if (option == "time-limit")
  {
    time_limit = backend::options::to_time_limit(value);
    return;
  }
  if (option == "produce-models")
  {
    // MathSAT also takes 1 and 0 for it, which SMT-LIB does not.
    env_wrapper_.set_option(
        "model_generation",
        backend::options::to_bool(option, value) ? "true" : "false");
    return;
  }

  env_wrapper_.set_option(option, value);
}

void MsatSolver::set_logic(const std::string logic_name)
{
  env_wrapper_.set_logic(logic_name);
}

void MsatSolver::do_assert(const Term & t)
{
  const std::shared_ptr<MsatEnv> & env = env_wrapper_.get_env();
  std::shared_ptr<MsatTerm> mterm = get_msat_term(t);
  if (msat_assert_formula(*env, mterm->term))
  {
    std::string msg("Can't assert the term ");
    msg += t->to_string();
    throw IncorrectUsageException(msg);
  }

  if (!msat_num_backtrack_points(*env))
  {
    // keep track of base-level assertions
    base_assertions_.push_back(mterm->term);
  }
  last_unsat = false;
}

Result MsatSolver::check_sat()
{
  const std::shared_ptr<MsatEnv> & env = env_wrapper_.get_env();
  last_query_assuming = false;
  clear_assumption_clauses();
  bool timed_out = false;
  msat_result mres = solve({}, timed_out);

  if (mres == MSAT_SAT)
  {
    return Result::sat();
  }
  else if (mres == MSAT_UNSAT)
  {
    return Result::unsat();
  }
  else if (timed_out)
  {
    return Result::unknown("Time limit reached.");
  }
  else
  {
    // MathSAT sets a message for every unknown result, terminations
    // included, and keeps it until the next error replaces it
    const std::string error = msat_last_error_message(*env);
    return error.empty() ? Result::unknown() : Result::unknown(error);
  }
}

Result MsatSolver::do_check_sat_assuming(const TermVec & assumptions)
{
  const std::shared_ptr<MsatEnv> & env = env_wrapper_.get_env();
  // unwrapped before anything changes, so a refused assumption leaves
  // no label clause behind
  std::vector<msat_term> massumptions;
  massumptions.reserve(assumptions.size());
  for (const Term & a : assumptions)
  {
    massumptions.push_back(get_msat_term(a)->term);
  }

  // a check without assumptions is a plain check
  last_query_assuming = !assumptions.empty();
  clear_assumption_clauses();

  msat_term lbl;
  assumption_map_.clear();
  std::vector<msat_term> lbls;
  lbls.reserve(assumptions.size());
  for (msat_term ma : massumptions)
  {
    lbl = label(ma);
    msat_assert_formula(*env, msat_make_or(*env, msat_make_not(*env, lbl), ma));
    num_assump_clauses_++;
    assumption_map_[msat_term_id(lbl)] = ma;
    lbls.push_back(lbl);
  }

  bool timed_out = false;
  msat_result mres = solve(lbls, timed_out);

  if (mres == MSAT_SAT)
  {
    return Result::sat();
  }
  else if (mres == MSAT_UNSAT)
  {
    return Result::unsat();
  }
  else if (timed_out)
  {
    return Result::unknown("Time limit reached.");
  }
  else
  {
    const std::string error = msat_last_error_message(*env);
    return error.empty() ? Result::unknown() : Result::unknown(error);
  }
}

void MsatSolver::do_push(uint64_t num)
{
  const std::shared_ptr<MsatEnv> & env = env_wrapper_.get_env();
  for (uint64_t i = 0; i < num; i++)
  {
    if (msat_push_backtrack_point(*env))
    {
      std::string error = msat_last_error_message(*env);
      // undo the levels this call pushed before the refused one
      for (uint64_t j = 0; j < i; j++)
      {
        msat_pop_backtrack_point(*env);
      }
      throw SolverException("MathSAT refused to push: " + error);
    }
  }
}

void MsatSolver::do_pop(uint64_t num)
{
  const std::shared_ptr<MsatEnv> & env = env_wrapper_.get_env();
  for (uint64_t i = 0; i < num; i++)
  {
    if (msat_pop_backtrack_point(*env))
    {
      throw SolverException(std::string("MathSAT refused to pop: ")
                            + msat_last_error_message(*env));
    }
  }
}

uint64_t MsatSolver::get_context_level() const
{
  // with no environment yet, there are no backtrack points
  if (!env_wrapper_.is_initialized())
  {
    return 0;
  }
  const std::shared_ptr<MsatEnv> & env = env_wrapper_.get_env();
  return msat_num_backtrack_points(*env);
}

Term MsatSolver::get_value(const Term & t) const
{
  const std::shared_ptr<MsatEnv> & env = env_wrapper_.get_env();
  std::shared_ptr<MsatTerm> mterm = get_msat_term(t);
  msat_term val = msat_get_model_value(*env, mterm->term);

  if (MSAT_ERROR_TERM(val))
  {
    std::string msg("Can't get the value of ");
    msg += t->to_string();
    msg +=
        " unless the last check-sat was sat and the term contains only this "
        "solver's symbols";
    throw IncorrectUsageException(msg);
  }

  return std::make_shared<MsatTerm>(env, val);
}

UnorderedTermMap MsatSolver::get_array_values(const Term & arr,
                                              Term & out_const_base) const
{
  const std::shared_ptr<MsatEnv> & env = env_wrapper_.get_env();
  UnorderedTermMap assignments;
  out_const_base = nullptr;

  if (arr->get_sort()->get_kind() != SortKind::ARRAY)
  {
    throw IncorrectUsageException("Can't get the array values of "
                                  + arr->to_string()
                                  + ", which is not an array");
  }

  std::shared_ptr<MsatTerm> marr = get_msat_term(arr);
  msat_term mval = msat_get_model_value(*env, marr->term);

  if (MSAT_ERROR_TERM(mval))
  {
    std::string msg("Can't get the value of ");
    msg += arr->to_string();
    msg +=
        " unless the last check-sat was sat and the term contains only this "
        "solver's symbols";
    throw IncorrectUsageException(msg);
  }

  Term idx;
  Term val;
  while (msat_term_is_array_write(*env, mval))
  {
    idx = std::make_shared<MsatTerm>(env, msat_term_get_arg(mval, 1));
    val = std::make_shared<MsatTerm>(env, msat_term_get_arg(mval, 2));
    assignments[idx] = val;
    mval = msat_term_get_arg(mval, 0);
  }

  if (msat_term_is_array_const(*env, mval))
  {
    out_const_base =
        std::make_shared<MsatTerm>(env, msat_term_get_arg(mval, 0));
  }

  return assignments;
}

void MsatSolver::get_unsat_assumptions(UnorderedTermSet & out) const
{
  if (!env_wrapper_.is_initialized() || !last_unsat)
  {
    throw IncorrectUsageException(
        "MathSAT has no unsat assumptions unless the last check was unsat");
  }
  // a check without assumptions needed none of them
  if (!last_query_assuming)
  {
    return;
  }
  const std::shared_ptr<MsatEnv> & env = env_wrapper_.get_env();
  size_t core_size;
  std::unique_ptr<msat_term, decltype(&msat_free)> mcore(
      msat_get_unsat_assumptions(*env, &core_size), &msat_free);
  if (!mcore)
  {
    throw IncorrectUsageException(
        std::string("MathSAT gave no unsat assumptions: ")
        + msat_last_error_message(*env));
  }
  std::for_each_n(mcore.get(), core_size, [&](msat_term assumption) {
    if (MSAT_ERROR_TERM(assumption))
    {
      throw SolverException("MathSAT gave an error term in the unsat core");
    }
    out.insert(std::make_shared<MsatTerm>(
        env, assumption_map_.at(msat_term_id(assumption))));
  });
}

Sort MsatSolver::make_sort(const std::string name, uint64_t arity) const
{
  // an instance of a sort constructor is an uninterpreted MathSAT type of an
  // internal name, which a user sort of that name would be
  if (backend::is_internal_name(name))
  {
    throw IncorrectUsageException("Sort name " + name + " starts with "
                                  + std::string(backend::INTERNAL_NAME_PREFIX)
                                  + ", which is reserved for internal use");
  }
  const std::shared_ptr<MsatEnv> & env = env_wrapper_.get_env();
  if (arity)
  {
    return std::make_shared<MsatSort>(env, name, arity);
  }
  return std::make_shared<MsatSort>(env,
                                    msat_get_simple_type(*env, name.c_str()));
}

Sort MsatSolver::make_sort(const Sort & sort_con, const SortVec & sorts) const
{
  std::shared_ptr<MsatSort> mcon = get_msat_sort(sort_con);
  if (mcon->get_kind() != SortKind::UNINTERPRETED_CONS)
  {
    throw IncorrectUsageException("Sort " + sort_con->to_string()
                                  + " is not a sort constructor");
  }
  std::size_t arity = mcon->get_arity();
  if (sorts.size() != arity)
  {
    throw IncorrectUsageException(
        "Expected " + std::to_string(arity) + " sort arguments to "
        + sort_con->to_string() + " but got " + std::to_string(sorts.size()));
  }
  std::vector<msat_type> params;
  params.reserve(sorts.size());
  for (const Sort & s : sorts)
  {
    params.push_back(get_msat_sort(s)->get_msat_type());
  }
  const std::shared_ptr<MsatEnv> & env = env_wrapper_.get_env();
  return std::make_shared<MsatSort>(
      env, env->add_instance(mcon->get_uninterpreted_name(), params));
}

Sort MsatSolver::make_sort(SortKind sk) const
{
  const std::shared_ptr<MsatEnv> & env = env_wrapper_.get_env();
  if (sk == SortKind::BOOL)
  {
    return std::make_shared<MsatSort>(env, msat_get_bool_type(*env));
  }
  else if (sk == SortKind::INT)
  {
    return std::make_shared<MsatSort>(env, msat_get_integer_type(*env));
  }
  else if (sk == SortKind::REAL)
  {
    return std::make_shared<MsatSort>(env, msat_get_rational_type(*env));
  }
  else
  {
    throw IncorrectUsageException("Can't make a sort of kind " + to_string(sk)
                                  + " without arguments");
  }
}

Sort MsatSolver::make_sort(SortKind sk, uint64_t size) const
{
  const std::shared_ptr<MsatEnv> & env = env_wrapper_.get_env();
  if (sk == SortKind::BV)
  {
    return std::make_shared<MsatSort>(env, msat_get_bv_type(*env, size));
  }
  else
  {
    throw IncorrectUsageException("Can't make a sort of kind " + to_string(sk)
                                  + " from an integer");
  }
}

Sort MsatSolver::make_sort(SortKind sk, const SortVec & sorts) const
{
  const std::shared_ptr<MsatEnv> & env = env_wrapper_.get_env();
  if (sk == SortKind::FUNCTION)
  {
    if (sorts.size() < 2)
    {
      throw IncorrectUsageException("A function sort needs at least two sorts");
    }

    // arity is one less, because last sort is return sort
    size_t arity = sorts.size() - 1;

    std::vector<msat_type> msorts;
    msorts.reserve(arity);
    msat_type msort;
    for (size_t i = 0; i < arity; i++)
    {
      msort = get_msat_sort(sorts[i])->get_msat_type();
      if (msat_is_bool_type(*env, msort))
      {
        // mathsat does not support functions of booleans
        // convert to width one bitvector instead
        msort = msat_get_bv_type(*env, 1);
      }
      msorts.push_back(msort);
    }
    msort = get_msat_sort(sorts.back())->get_msat_type();
    msat_type mfunsort =
        msat_get_function_type(*env, msorts.data(), arity, msort);
    return std::make_shared<MsatSort>(env, mfunsort);
  }
  else if (sk == SortKind::ARRAY && sorts.size() == 2)
  {
    std::shared_ptr<MsatSort> midxsort = get_msat_sort(sorts[0]);
    std::shared_ptr<MsatSort> melemsort = get_msat_sort(sorts[1]);
    return std::make_shared<MsatSort>(
        env,
        msat_get_array_type(
            *env, midxsort->get_msat_type(), melemsort->get_msat_type()));
  }
  else
  {
    throw IncorrectUsageException("Can't make a sort of kind " + to_string(sk)
                                  + " from " + std::to_string(sorts.size())
                                  + " sorts");
  }
}

Term MsatSolver::make_term(bool b) const
{
  const std::shared_ptr<MsatEnv> & env = env_wrapper_.get_env();
  if (b)
  {
    return std::make_shared<MsatTerm>(env, msat_make_true(*env));
  }
  else
  {
    return std::make_shared<MsatTerm>(env, msat_make_false(*env));
  }
}

Term MsatSolver::make_term(int64_t i, const Sort & sort) const
{
  const std::shared_ptr<MsatEnv> & env = env_wrapper_.get_env();
  try
  {
    SortKind sk = sort->get_kind();
    if (sk == SortKind::BV)
    {
      msat_term mval = make_bv_value(
          *env,
          bv_value_to_words(std::to_string(i), 10, sort->get_width()),
          sort->get_width());
      if (MSAT_ERROR_TERM(mval))
      {
        throw IncorrectUsageException("");
      }
      return std::make_shared<MsatTerm>(env, mval);
    }
    else if (sk == SortKind::REAL || sk == SortKind::INT)
    {
      // msat_make_int_number takes an int, which would truncate i
      std::string sval = std::to_string(i);
      msat_term mval = msat_make_number(*env, sval.c_str());
      if (MSAT_ERROR_TERM(mval))
      {
        throw IncorrectUsageException("");
      }
      return std::make_shared<MsatTerm>(env, mval);
    }
    else
    {
      throw IncorrectUsageException("");
    }
  }
  catch (IncorrectUsageException &)
  {
    std::string msg("Can't create value ");
    msg += std::to_string(i);
    msg += " with sort ";
    msg += sort->to_string();
    throw IncorrectUsageException(msg);
  }
}

Term MsatSolver::make_term(const std::string val,
                           const Sort & sort,
                           uint64_t base) const
{
  const std::shared_ptr<MsatEnv> & env = env_wrapper_.get_env();
  try
  {
    SortKind sk = sort->get_kind();
    if (sk == SortKind::BV)
    {
      msat_term mval =
          make_bv_value(*env,
                        bv_value_to_words(val, base, sort->get_width()),
                        sort->get_width());
      if (MSAT_ERROR_TERM(mval))
      {
        throw IncorrectUsageException("");
      }
      return std::make_shared<MsatTerm>(env, mval);
    }
    else if (sk == SortKind::REAL || sk == SortKind::INT)
    {
      std::string decimal = arith_value_to_decimal(sk, val, base);
      msat_term mval = msat_make_number(*env, decimal.c_str());
      if (MSAT_ERROR_TERM(mval))
      {
        throw IncorrectUsageException("");
      }
      return std::make_shared<MsatTerm>(env, mval);
    }
    else
    {
      throw IncorrectUsageException("");
    }
  }
  catch (IncorrectUsageException &)
  {
    std::string msg("Can't create value ");
    msg += val;
    msg += " with sort ";
    msg += sort->to_string();
    throw IncorrectUsageException(msg);
  }
}

Term MsatSolver::make_term(const Term & val, const Sort & sort) const
{
  const std::shared_ptr<MsatEnv> & env = env_wrapper_.get_env();
  if (sort->get_kind() != SortKind::ARRAY)
  {
    throw IncorrectUsageException("Can't make a constant array of sort "
                                  + sort->to_string()
                                  + ", which is not an array sort");
  }
  std::shared_ptr<MsatSort> msort = get_msat_sort(sort);
  std::shared_ptr<MsatTerm> mval = get_msat_term(val);
  return std::make_shared<MsatTerm>(
      env, msat_make_array_const(*env, msort->get_msat_type(), mval->term));
}

Term MsatSolver::make_symbol(const std::string name, const Sort & sort) const
{
  if (name.empty())
  {
    throw NotImplementedException(
        "MathSAT does not support empty symbol names");
  }
  if (name[0] == '@')
  {
    throw NotImplementedException(
        "MathSAT names its abstract values with @, so a symbol name cannot "
        "start with it");
  }
  // assumption labels are named this way, in the table symbols share
  if (backend::is_internal_name(name))
  {
    throw IncorrectUsageException("Symbol name " + name + " starts with "
                                  + std::string(backend::INTERNAL_NAME_PREFIX)
                                  + ", which is reserved for internal use");
  }
  const std::shared_ptr<MsatEnv> & env = env_wrapper_.get_env();
  msat_decl decl = msat_find_decl(*env, name.c_str());
  if (!MSAT_ERROR_DECL(decl))
  {
    // symbol already exists
    throw IncorrectUsageException("Symbol " + name + " has already been used");
  }

  std::shared_ptr<MsatSort> msort = get_msat_sort(sort);
  if (MSAT_ERROR_TYPE(msort->get_msat_type()))
  {
    throw IncorrectUsageException("Got an error type from MathSAT");
  }

  decl = msat_declare_function(*env, name.c_str(), msort->get_msat_type());

  if (MSAT_ERROR_DECL(decl))
  {
    throw IncorrectUsageException("MathSAT refused to declare " + name
                                  + " of sort " + sort->to_string());
  }

  if (sort->get_kind() == SortKind::FUNCTION)
  {
    return std::make_shared<MsatTerm>(env, decl);
  }
  else
  {
    msat_term res = msat_make_constant(*env, decl);
    if (MSAT_ERROR_TERM(res))
    {
      throw IncorrectUsageException("MathSAT refused to make a constant for "
                                    + name);
    }
    return std::make_shared<MsatTerm>(env, res);
  }
}

Term MsatSolver::get_symbol(const std::string & name) const
{
  // with no environment yet, no symbol has been made
  msat_decl decl = env_wrapper_.is_initialized()
                       ? msat_find_decl(*env_wrapper_.get_env(), name.c_str())
                       : msat_decl{};
  if (MSAT_ERROR_DECL(decl))
  {
    // symbol already exists
    throw IncorrectUsageException("Symbol named " + name + " does not exist");
  }

  const std::shared_ptr<MsatEnv> & env = env_wrapper_.get_env();
  msat_term res = msat_make_constant(*env, decl);
  if (MSAT_ERROR_TERM(res))
  {
    // assume it is a function
    return std::make_shared<MsatTerm>(env, decl);
  }
  return std::make_shared<MsatTerm>(env, res);
}

Term MsatSolver::make_param(const std::string name, const Sort & sort) const
{
  const std::shared_ptr<MsatEnv> & env = env_wrapper_.get_env();
  std::shared_ptr<MsatSort> msort = get_msat_sort(sort);
  msat_term var =
      msat_make_variable(*env, name.c_str(), msort->get_msat_type());
  return std::make_shared<MsatTerm>(env, var);
}

Term MsatSolver::make_term(Op op, const TermVec & terms) const
{
  const std::shared_ptr<MsatEnv> & env = env_wrapper_.get_env();
  size_t size = terms.size();
  if (!size)
  {
    throw IncorrectUsageException("Can't apply " + op.to_string()
                                  + " to zero terms");
  }
  else if (op.kind() == Op::Forall || op.kind() == Op::Exists)
  {
    // MathSAT builds quantified terms but cannot solve them: it refuses one
    // left at the top level, and treats one left nested as a free Boolean,
    // answering sat to unsat formulas
    throw NotImplementedException("MathSAT does not support "
                                  + to_string(op.kind()));
  }

  std::vector<msat_term> mterms;
  mterms.reserve(size);
  for (const auto & t : terms)
  {
    mterms.push_back(get_msat_term(t)->term);
  }

  msat_term res;
  if (size == 1)
  {
    res = unary_term(*env, op, mterms[0]);
  }
  else if (op.kind() == Op::Apply)
  {
    std::shared_ptr<MsatTerm> mterm = backend::pointer_cast<MsatTerm>(terms[0]);
    if (!mterm->is_uf)
    {
      std::string msg(
          "Expecting an uninterpreted function to be used with Apply but got ");
      msg += terms[0]->to_string();
      throw IncorrectUsageException(msg);
    }
    // the first term is the function, applied to the rest
    std::vector<msat_term> margs(mterms.begin() + 1, mterms.end());
    res = ext_msat_make_uf(*env, mterm->decl, margs);
  }
  else if (size == 2)
  {
    res = binary_term(*env, op, mterms[0], mterms[1]);
  }
  else if (size == 3 && op.kind() == Op::Ite)
  {
    res = ext_msat_make_ite(*env, mterms[0], mterms[1], mterms[2]);
  }
  else if (size == 3 && op.kind() == Op::Store)
  {
    res = msat_make_array_write(*env, mterms[0], mterms[1], mterms[2]);
  }
  else
  {
    return make_nary_term(op, terms);
  }

  if (MSAT_ERROR_TERM(res))
  {
    std::string msg("MathSAT failed to apply ");
    msg += op.to_string();
    msg += " to";
    std::string separator = " ";
    for (const auto & t : terms)
    {
      msg += separator + t->to_string();
      separator = ", ";
    }
    throw IncorrectUsageException(msg);
  }
  return std::make_shared<MsatTerm>(env, res);
}

void MsatSolver::do_reset()
{
  // get_env() creates the environment on first use, so options can be set
  // again until then, as after construction
  env_wrapper_.reset();
  base_assertions_.clear();
  time_limit = std::chrono::duration<double>::zero();
  last_unsat = false;
}

void MsatSolver::do_reset_assertions()
{
  // with no environment yet, nothing is asserted
  if (env_wrapper_.is_initialized())
  {
    msat_reset_env(*env_wrapper_.get_env());
  }
  base_assertions_.clear();
  last_unsat = false;
}

Term MsatSolver::substitute(const Term term,
                            const UnorderedTermMap & substitution_map) const
{
  if (substitution_map.size() == 0)
  {
    return term;
  }

  const std::shared_ptr<MsatEnv> & env = env_wrapper_.get_env();
  std::shared_ptr<MsatTerm> mterm = get_msat_term(term);

  std::vector<msat_term> to_subst;
  std::vector<msat_term> values;

  std::shared_ptr<MsatTerm> tmp_key;
  std::shared_ptr<MsatTerm> tmp_val;
  // TODO: Fallback to parent class implementation if there are uninterpreted
  // functions
  //       in the map
  for (auto elem : substitution_map)
  {
    tmp_key = get_msat_term(elem.first);
    if (tmp_key->is_uf)
    {
      throw NotImplementedException(
          "MathSAT does not support substituting functions");
    }
    to_subst.push_back(tmp_key->term);
    tmp_val = get_msat_term(elem.second);
    if (tmp_val->is_uf)
    {
      throw NotImplementedException(
          "MathSAT does not support substituting functions");
    }
    values.push_back(tmp_val->term);
  }

  msat_term res = msat_apply_substitution(
      *env, mterm->term, to_subst.size(), to_subst.data(), values.data());

  return Term(new MsatTerm(env, res));
}

void MsatSolver::dump_smt2(std::string filename) const
{
  // with no environment yet nothing is asserted, and a throwaway one prints
  // that without fixing this solver's configuration
  std::shared_ptr<MsatEnv> env = env_wrapper_.is_initialized()
                                     ? env_wrapper_.get_env()
                                     : EnvWrapper().get_env();
  size_t num_asserted;
  msat_term * assertions = msat_get_asserted_formulas(*env, &num_asserted);
  if (!assertions)
  {
    throw SolverException("Failed to gather all assertions");
  }
  msat_term all_asserts = msat_make_true(*env);
  std::for_each_n(assertions, num_asserted, [&](msat_term a) {
    all_asserts = msat_make_and(*env, all_asserts, a);
  });
  msat_free(assertions);
  if (MSAT_ERROR_TERM(all_asserts))
  {
    throw SolverException("Failed to gather all assertions");
  }
  const std::string & logic = env_wrapper_.get_logic();
  const char * log = logic.empty() ? NULL : logic.c_str();
  FILE * file = fopen(filename.c_str(), "w");
  if (!file)
  {
    throw SystemException("Cannot open " + filename + " for writing");
  }
  bool write_failed =
      msat_to_smtlib2_ext_file(*env, all_asserts, log, true, file) != 0
      || fprintf(file, "\n(check-sat)\n") < 0 || ferror(file) != 0;
  // closing flushes the rest, which can fail as well
  if (fclose(file) != 0 || write_failed)
  {
    throw SystemException("Cannot write " + filename);
  }
}

// helpers
msat_term MsatSolver::label(msat_term p) const
{
  const std::shared_ptr<MsatEnv> & env = env_wrapper_.get_env();

  // A (negated) Boolean constant needs a label too: MathSAT's model can
  // contradict an assumed constant that occurs in no remaining clause (e.g.,
  // a = false after (assert c) and assuming a). The label clause keeps the
  // constant in the formula.
  std::string name = backend::internal_name("assump", msat_term_id(p));
  msat_decl d =
      msat_declare_function(*env, name.c_str(), msat_get_bool_type(*env));
  // if it already existed, mathsat gives the same symbol
  // in this case, those semantics are perfect -- we don't need a cache
  return msat_make_constant(*env, d);
}

msat_result MsatSolver::solve(const std::vector<msat_term> & labels,
                              bool & timed_out)
{
  const std::shared_ptr<MsatEnv> & env = env_wrapper_.get_env();
  const bool limited = time_limit > std::chrono::duration<double>::zero();
  Deadline deadline{
    std::chrono::steady_clock::now()
        + std::chrono::duration_cast<std::chrono::steady_clock::duration>(
            time_limit),
    false
  };
  // installed for this query only, as the environment can outlive this
  // solver, which owns the time limit
  if (limited && msat_set_termination_test(*env, reached_deadline, &deadline))
  {
    throw SolverException("MathSAT refused the time limit");
  }
  // mathsat takes the assumptions as a non-const pointer, but only reads them
  msat_result res =
      labels.empty()
          ? msat_solve(*env)
          : msat_solve_with_assumptions(
                *env, const_cast<msat_term *>(labels.data()), labels.size());
  if (limited)
  {
    msat_set_termination_test(*env, nullptr, nullptr);
  }
  timed_out = deadline.reached;
  last_unsat = res == MSAT_UNSAT;
  return res;
}

void MsatSolver::clear_assumption_clauses()
{
  const std::shared_ptr<MsatEnv> & env = env_wrapper_.get_env();
  // can only reset at context 0, and only do so if
  // there's a "magic large number" of assumption clauses
  if (!msat_num_backtrack_points(*env)
      && num_assump_clauses_ >= max_assump_clauses_)
  {
    num_assump_clauses_ = 0;
    msat_reset_env(*env);
    // re-add actual assertions
    for (const auto & ba : base_assertions_)
    {
      msat_assert_formula(*env, ba);
    }
  }
}

std::shared_ptr<msat_env> MsatSolver::get_msat_env()
{
  return env_wrapper_.get_env();
}

bool MsatSolver::is_initialized() const
{
  return env_wrapper_.is_initialized();
}

std::shared_ptr<MsatTerm> MsatSolver::get_msat_term(const Term & t) const
{
  std::shared_ptr<MsatTerm> mterm = backend::pointer_cast<MsatTerm>(t);
  if (!env_wrapper_.owns(mterm->env))
  {
    backend::throw_bad_pointer(t);
  }
  return mterm;
}

std::shared_ptr<MsatSort> MsatSolver::get_msat_sort(const Sort & s) const
{
  std::shared_ptr<MsatSort> msort = backend::pointer_cast<MsatSort>(s);
  if (!env_wrapper_.owns(msort->env))
  {
    backend::throw_bad_pointer(s);
  }
  return msort;
}

size_t MsatSolver::max_assump_clauses() const { return max_assump_clauses_; }

void MsatSolver::set_max_assump_clauses(size_t m) { max_assump_clauses_ = m; }

msat_config MsatSolver::as_msat_config(const ConfigPtr & cfg)
{
  return msat_config{ cfg.get() };
}

void MsatSolver::ConfigDeleter::operator()(void * repr) const
{
  msat_destroy_config(msat_config{ repr });
}

void MsatSolver::EnvWrapper::set_logic(const std::string & logic_name)
{
  // MathSAT has no logic option: a logic picks a whole configuration, and
  // the first term, sort or query makes the environment from it, so once a
  // logic is fixed only that same logic changes nothing
  if (!logic.empty())
  {
    if (logic_name == logic)
    {
      return;
    }
    throw IncorrectUsageException(
        "MathSAT already uses logic " + logic
        + "; a logic can only be set once, before the first term, sort or "
          "query");
  }
  // MathSAT takes any name, so the name is checked here.
  if (!smtlib::is_logic(logic_name))
  {
    throw IncorrectUsageException(logic_name + " is not an SMT-LIB logic");
  }
  // This backend has no quantifiers, higher order, floating point,
  // datatypes or strings. In an SMT-LIB name, HO_, FP, DT and S appear only
  // for those.
  if (logic_name != "ALL"
      && (logic_name.compare(0, 3, "QF_") != 0
          || logic_name.find("HO_") != std::string::npos
          || logic_name.find("FP") != std::string::npos
          || logic_name.find("DT") != std::string::npos
          || logic_name.find('S') != std::string::npos))
  {
    throw NotImplementedException("MathSAT does not support the logic "
                                  + logic_name);
  }
  cfg.reset(msat_create_default_config(logic_name.c_str()).repr);
  if (!cfg)
  {
    throw IncorrectUsageException("MathSAT has no configuration for logic "
                                  + logic_name);
  }
  logic = logic_name;
  for (const auto & [name, value] : pending)
  {
    set_option(name, value);
  }
  pending.clear();
}

void MsatSolver::EnvWrapper::set_option(const std::string & name,
                                        const std::string & value)
{
  if (env)
  {
    throw IncorrectUsageException(
        "Can't set an option after the first term, sort or query");
  }
  // With no configuration yet, the option is checked on a plain one and kept
  // for the configuration made later. msat_set_option returns zero on
  // success.
  const ConfigPtr plain{ cfg ? nullptr : msat_create_config().repr };
  if (msat_set_option(
          as_msat_config(cfg ? cfg : plain), name.c_str(), value.c_str()))
  {
    // MathSAT refuses an unknown name and a bad value alike, but every
    // option it knows takes one of these.
    const ConfigPtr probe{ msat_create_config().repr };
    for (const char * known_value : { "true", "0", "0.5" })
    {
      if (!msat_set_option(as_msat_config(probe), name.c_str(), known_value))
      {
        throw IncorrectUsageException("MathSAT does not allow the value "
                                      + value + " for the option " + name);
      }
    }
    throw NotImplementedException("MathSAT does not support the option "
                                  + name);
  }
  if (!cfg)
  {
    pending.emplace_back(name, value);
  }
}

const std::shared_ptr<MsatEnv> & MsatSolver::EnvWrapper::get_env()
{
  if (!env)
  {
    // with no logic set, the plain configuration, which has every theory
    // and so is all that ALL asks for
    if (!cfg)
    {
      cfg.reset(msat_create_config().repr);
      logic = "ALL";
      for (const auto & [name, value] : pending)
      {
        set_option(name, value);
      }
      pending.clear();
    }
    // msat_set_option checks an option's syntax, not its range
    msat_env e = msat_create_env(as_msat_config(cfg));
    if (MSAT_ERROR_ENV(e))
    {
      throw IncorrectUsageException(
          "MathSAT refused its configuration; an option may be out of range");
    }
    env = std::make_shared<MsatEnv>(e, msat_config{ cfg.release() });
  }
  return env;
}

bool MsatSolver::EnvWrapper::is_initialized() const { return env != nullptr; }

bool MsatSolver::EnvWrapper::owns(const std::shared_ptr<MsatEnv> & e) const
{
  return e == env;
}

void MsatSolver::EnvWrapper::reset()
{
  // terms and sorts still held keep the old environment alive, and the
  // configuration it was made from with it
  cfg.reset();
  pending.clear();
  logic.clear();
  env.reset();
}

const std::string & MsatSolver::EnvWrapper::get_logic() const { return logic; }

// end MsatSolver implementation

}  // namespace smt
