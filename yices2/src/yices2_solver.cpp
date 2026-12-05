/*!
 * \file yices2_solver.cpp
 * \brief Yices2 implementation of AbsSmtSolver
 * \author Amalee Wilson
 * \author Makai Mann
 * \author Áron Ricardo Perez-Lopez
 * \date 2020
 * \copyright See the LICENSE file in the top-level source directory.
 */
#include "smt-switch/yices2_solver.h"

#include <gmp.h>
#include <signal.h>  // IWYU pragma: keep (POSIX names)
#include <sys/time.h>
#include <sys/types.h>
#include <yices.h>

#include <algorithm>
#include <array>
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <fstream>
#include <memory>
#include <string>
#include <utility>
#include <vector>

#include "smt-switch/exceptions.h"
#include "smt-switch/ops.h"
#include "smt-switch/option_utils.h"
#include "smt-switch/result.h"
#include "smt-switch/solver_enums.h"
#include "smt-switch/solver_utils.h"
#include "smt-switch/sort.h"
#include "smt-switch/term.h"
#include "smt-switch/text_utils.h"
#include "smt-switch/yices2_instance_ref.h"
#include "smt-switch/yices2_sort.h"
#include "smt-switch/yices2_term.h"

// IWYU pragma: no_include <csignal>

namespace smt {

namespace {

/** Yices' description of its last error, freeing the string it returns and
 *  clearing the error, which later calls would otherwise report again
 */
std::string get_yices2_error()
{
  char * reason = yices_error_string();
  std::string msg(reason);
  yices_free_string(reason);
  yices_clear_error();
  // Yices2 ends a few of its error messages with a newline.
  if (!msg.empty() && msg.back() == '\n')
  {
    msg.pop_back();
  }
  return msg;
}

term_t ext_yices_select(term_t arr, term_t idx)
{
  term_t selection = yices_application1(arr, idx);
  return selection;
}

term_t ext_yices_store(term_t arr, term_t idx, term_t nu)
{
  term_t updated = yices_update1(arr, idx, nu);
  return updated;
}

term_t ext_yices_bvcomp(term_t t0, term_t t1)
{
  // ite(t0 == t1, #b1, #b0)
  return yices_ite(
      yices_eq(t0, t1), yices_bvconst_int64(1, 1), yices_bvconst_int64(1, 0));
}

term_t ext_yices_bvxor3(term_t t0, term_t t1, term_t t2)
{
  return yices_bvxor3(t0, t1, t2);
}

// Shared with yices2_timelimit_handler, which runs on a signal. The context is
// the one check the process's single SIGALRM timer is set for, claimed with a
// compare-exchange so that a check in another thread cannot take it over; a
// lock-free atomic is safe to read from a handler. The flag is volatile so the
// compiler cannot hold it in a register across the search, and a sig_atomic_t
// because that is the only type whose write from a handler the standard
// promises will be visible here. The program's own SIGALRM action is kept
// aside for the length of the check, and only the check that claimed the
// context touches it.
std::atomic<context_t *> running_ctx{ nullptr };
static_assert(std::atomic<context_t *>::is_always_lock_free,
              "the time limit handler reads the running context");
volatile sig_atomic_t yices2_terminated = 0;
struct sigaction program_alarm_action;

// Registered for SIGALRM alone, so the argument cannot be anything else and is
// not worth naming. Only async-signal-safe work belongs here: a comparison,
// yices_stop_search, which Yices documents as the way to interrupt a search,
// and a flag store. An assert would not qualify -- it reaches fprintf -- and
// would be compiled out of a release build besides, leaving the null context
// it was meant to catch to reach Yices.
void yices2_timelimit_handler(int /* signum */)
{
  context_t * ctx = running_ctx.load();
  if (ctx != nullptr)
  {
    yices_stop_search(ctx);
    yices2_terminated = 1;
  }
}

// frees a context, keeping the Yices instance alive until then
struct ContextDeleter
{
  Yices2InstanceRef instance = {};
  void operator()(context_t * c) const { yices_free_context(c); }
};

/** The smt-switch term of res
 *  @throws Exception for the error Yices2 reports where making res failed
 */
Term checked_term(term_t res)
{
  if (yices_error_code() != 0)
  {
    Yices2InstanceRef::throw_error();
  }
  return std::make_shared<Yices2Term>(res);
}

/* Turn one model node back into a term of the given sort. Yices reports
 * model values as yval_t nodes and has no generic node-to-term conversion,
 * so each one goes through the string form make_term already reads.
 */
Term term_from_yval(const Yices2Solver & solver,
                    model_t * model,
                    const yval_t & node,
                    const Sort & sort)
{
  switch (node.node_tag)
  {
    case YVAL_BOOL: {
      int32_t b = 0;
      if (yices_val_get_bool(model, &node, &b) < 0)
      {
        Yices2InstanceRef::throw_error();
      }
      return solver.make_term(b != 0);
    }
    case YVAL_BV: {
      uint32_t width = yices_val_bitsize(model, &node);
      std::vector<int32_t> bits(width);
      if (yices_val_get_bv(model, &node, bits.data()) < 0)
      {
        Yices2InstanceRef::throw_error();
      }
      // bits[0] is the low-order bit, so read the array back to front
      std::string digits;
      for (uint32_t pos = width; pos > 0; pos--)
      {
        digits += bits[pos - 1] ? '1' : '0';
      }
      return solver.make_term(digits, sort, 2);
    }
    case YVAL_RATIONAL: {
      int64_t num = 0;
      uint64_t den = 0;
      if (yices_val_get_rational64(model, &node, &num, &den) < 0)
      {
        Yices2InstanceRef::throw_error();
      }
      if (den != 1)
      {
        throw NotImplementedException(
            "Yices2 gave the non-integer array model value "
            + std::to_string(num) + "/" + std::to_string(den));
      }
      return solver.make_term(std::to_string(num), sort, 10);
    }
    case YVAL_UNKNOWN:
    case YVAL_ALGEBRAIC:
    case YVAL_FINITEFIELD:
    case YVAL_SCALAR:
    case YVAL_TUPLE:
    case YVAL_FUNCTION:
    case YVAL_MAPPING: break;
  }
  throw NotImplementedException(
      "Yices2 gave an array model node of tag " + std::to_string(node.node_tag)
      + ", which this backend cannot turn back into a term");
}

/**
 * The Int constant a bit-vector constant stands for, read as unsigned or as
 * two's complement
 */
term_t bv_value_to_int(term_t bv_value, bool is_signed)
{
  const uint32_t width = yices_term_bitsize(bv_value);
  // yices gives the bits least significant first
  std::vector<int32_t> bits(width);
  yices_bv_const_value(bv_value, bits.data());
  mpz_t value;
  mpz_init(value);
  for (uint32_t i = 0; i < width; ++i)
  {
    if (bits[i])
    {
      mpz_setbit(value, i);
    }
  }
  if (is_signed && bits[width - 1])
  {
    mpz_t modulus;
    mpz_init(modulus);
    mpz_setbit(modulus, width);
    mpz_sub(value, value, modulus);
    mpz_clear(modulus);
  }
  term_t res = yices_mpz(value);
  mpz_clear(value);
  return res;
}

/**
 * The exponent of a Pow, which yices_power takes as a uint32_t, so only a
 * constant non-negative integer that fits in one
 */
uint32_t pow_exponent(term_t term)
{
  bool fits = false;
  uint32_t res = 0;
  // checked first, as yices_rational_const_value fails on anything else
  if (yices_term_constructor(term) == YICES_ARITH_CONSTANT)
  {
    mpq_t value;
    mpq_init(value);
    yices_rational_const_value(term, value);
    if (mpz_cmp_ui(mpq_denref(value), 1) == 0 && mpz_sgn(mpq_numref(value)) >= 0
        && mpz_cmp_ui(mpq_numref(value), UINT32_MAX) <= 0)
    {
      fits = true;
      res = static_cast<uint32_t>(mpz_get_ui(mpq_numref(value)));
    }
    mpq_clear(value);
  }
  if (!fits)
  {
    throw NotImplementedException(
        "Yices2 can only raise to a constant integer exponent from 0 to "
        + std::to_string(UINT32_MAX));
  }
  return res;
}

/** Refuses op applied to num_args arguments, which Yices2 has no operator for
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
  throw NotImplementedException("Yices2 does not support the operator "
                                + op.to_string());
}

/** The term of op applied to one argument
 *  @throws as throw_unsupported where Yices2 has no such op
 */
term_t unary_term(const Op & op, term_t a)
{
  switch (op.kind())
  {
    case Op::Not: return yices_not(a);
    case Op::Negate: return yices_neg(a);
    case Op::Abs: return yices_abs(a);
    case Op::To_Real:
      if (!yices_term_is_arithmetic(a))
      {
        throw IncorrectUsageException(
            "Can't apply to_real to a non-arithmetic term");
      }
      // Int is a subtype of Real in Yices2, which has no conversion
      return a;
    case Op::To_Int: return yices_floor(a);
    case Op::Is_Int: return yices_is_int_atom(a);
    case Op::Divisible:
      if (op.indices[0] < 1)
      {
        throw IncorrectUsageException("Can't create divisible with index < 1");
      }
      return yices_divides_atom(
          yices_parse_rational(std::to_string(op.indices[0]).c_str()), a);
    case Op::Extract:
      return yices_bvextract(a,
                             backend::narrow_index(op, op.indices[1]),
                             backend::narrow_index(op, op.indices[0]));
    case Op::BVNot: return yices_bvnot(a);
    case Op::BVNeg: return yices_bvneg(a);
    case Op::Zero_Extend:
      return yices_zero_extend(a, backend::narrow_index(op, op.indices[0]));
    case Op::Sign_Extend:
      return yices_sign_extend(a, backend::narrow_index(op, op.indices[0]));
    case Op::Repeat:
      if (op.indices[0] < 1)
      {
        throw IncorrectUsageException("Can't create repeat with index < 1");
      }
      return yices_bvrepeat(a, backend::narrow_index(op, op.indices[0]));
    case Op::Rotate_Left:
    case Op::Rotate_Right: {
      if (!yices_term_is_bitvector(a))
      {
        throw IncorrectUsageException("Can't apply " + op.to_string()
                                      + " to a non-bit-vector term");
      }
      // Yices2 rotates by at most the width, SMT-LIB by any amount
      std::uint32_t n =
          backend::narrow_index(op, op.indices[0] % yices_term_bitsize(a));
      return op.kind() == Op::Rotate_Left ? yices_rotate_left(a, n)
                                          : yices_rotate_right(a, n);
    }
    case Op::UBV_To_Int:
    case Op::SBV_To_Int:
      if (!yices_term_is_bitvector(a))
      {
        throw IncorrectUsageException("Can't apply " + op.to_string()
                                      + " to a non-bit-vector term");
      }
      // Yices2 has no conversion, so only a value can be folded into one
      if (yices_term_constructor(a) != YICES_BV_CONSTANT)
      {
        throw NotImplementedException("Yices2 has no " + op.to_string()
                                      + ", so it can only apply it to a "
                                        "bit-vector value");
      }
      return bv_value_to_int(a, op.kind() == Op::SBV_To_Int);
    case Op::Int_To_BV: {
      if (!yices_term_is_int(a))
      {
        throw IncorrectUsageException(
            "Can't apply int_to_bv to a non-integer term");
      }
      // Yices2 has no conversion, so only a value can be folded into one
      if (yices_term_constructor(a) != YICES_ARITH_CONSTANT)
      {
        throw NotImplementedException(
            "Yices2 has no int_to_bv, so it can only apply it to an Int value");
      }
      const uint32_t width = backend::narrow_index(op, op.indices[0]);
      mpq_t value;
      mpq_init(value);
      yices_rational_const_value(a, value);
      // truncates two's complement to the width, which is the value mod
      // 2^width
      const term_t res = yices_bvconst_mpz(width, mpq_numref(value));
      mpq_clear(value);
      return res;
    }
    default: throw_unsupported(op, 1);
  }
}

/** The term of op applied to two arguments
 *  @throws as throw_unsupported where Yices2 has no such op
 */
term_t binary_term(const Op & op, term_t a, term_t b)
{
  switch (op.kind())
  {
    case Op::And: return yices_and2(a, b);
    case Op::Or: return yices_or2(a, b);
    case Op::Xor: return yices_xor2(a, b);
    case Op::Implies: return yices_implies(a, b);
    case Op::Equal: return yices_eq(a, b);
    case Op::Distinct:
      return yices_distinct(2, std::array<term_t, 2>{ { a, b } }.data());
    case Op::Plus: return yices_add(a, b);
    case Op::Minus: return yices_sub(a, b);
    case Op::Mult: return yices_mul(a, b);
    case Op::Div: return yices_division(a, b);
    case Op::Lt: return yices_arith_lt_atom(a, b);
    case Op::Le: return yices_arith_leq_atom(a, b);
    case Op::Gt: return yices_arith_gt_atom(a, b);
    case Op::Ge: return yices_arith_geq_atom(a, b);
    case Op::Mod: return yices_imod(a, b);
    case Op::Pow: return yices_power(a, pow_exponent(b));
    case Op::IntDiv: return yices_idiv(a, b);
    case Op::Concat: return yices_bvconcat2(a, b);
    case Op::BVAnd: return yices_bvand2(a, b);
    case Op::BVOr: return yices_bvor2(a, b);
    case Op::BVXor: return yices_bvxor2(a, b);
    case Op::BVNand: return yices_bvnand(a, b);
    case Op::BVNor: return yices_bvnor(a, b);
    case Op::BVXnor: return yices_bvxnor(a, b);
    case Op::BVAdd: return yices_bvadd(a, b);
    case Op::BVSub: return yices_bvsub(a, b);
    case Op::BVMul: return yices_bvmul(a, b);
    case Op::BVUdiv: return yices_bvdiv(a, b);
    case Op::BVSdiv: return yices_bvsdiv(a, b);
    case Op::BVUrem: return yices_bvrem(a, b);
    case Op::BVSrem: return yices_bvsrem(a, b);
    case Op::BVSmod: return yices_bvsmod(a, b);
    case Op::BVShl: return yices_bvshl(a, b);
    case Op::BVAshr: return yices_bvashr(a, b);
    case Op::BVLshr: return yices_bvlshr(a, b);
    case Op::BVComp: return ext_yices_bvcomp(a, b);
    case Op::BVUlt: return yices_bvlt_atom(a, b);
    case Op::BVUle: return yices_bvle_atom(a, b);
    case Op::BVUgt: return yices_bvgt_atom(a, b);
    case Op::BVUge: return yices_bvge_atom(a, b);
    case Op::BVSlt: return yices_bvslt_atom(a, b);
    case Op::BVSle: return yices_bvsle_atom(a, b);
    case Op::BVSgt: return yices_bvsgt_atom(a, b);
    case Op::BVSge: return yices_bvsge_atom(a, b);
    case Op::Select: return ext_yices_select(a, b);
    default: throw_unsupported(op, 2);
  }
}

/** The term of op applied to three or more arguments whose Yices2 terms
 *  are args, in a single Yices2 call, or null where Yices2 has none
 *
 *  Some of the calls may modify args.
 */
Term variadic_term(const Op & op, std::vector<term_t> & args)
{
  const uint32_t n = backend::narrow_num_args(args.size());
  term_t * a = args.data();
  term_t res;
  switch (op.kind())
  {
    case Op::And:
      res = n == 3 ? yices_and3(args[0], args[1], args[2]) : yices_and(n, a);
      break;
    case Op::Or:
      res = n == 3 ? yices_or3(args[0], args[1], args[2]) : yices_or(n, a);
      break;
    case Op::Xor:
      res = n == 3 ? yices_xor3(args[0], args[1], args[2]) : yices_xor(n, a);
      break;
    case Op::Distinct: res = yices_distinct(n, a); break;
    case Op::Plus: res = yices_sum(n, a); break;
    case Op::Mult: res = yices_product(n, a); break;
    case Op::BVAnd:
      res =
          n == 3 ? yices_bvand3(args[0], args[1], args[2]) : yices_bvand(n, a);
      break;
    case Op::BVOr:
      res = n == 3 ? yices_bvor3(args[0], args[1], args[2]) : yices_bvor(n, a);
      break;
    case Op::BVXor:
      res = n == 3 ? ext_yices_bvxor3(args[0], args[1], args[2])
                   : yices_bvxor(n, a);
      break;
    case Op::BVAdd: res = yices_bvsum(n, a); break;
    case Op::BVMul: res = yices_bvproduct(n, a); break;
    default: return nullptr;
  }
  return checked_term(res);
}

}  // namespace

/* Yices2Solver implementation */

Yices2Solver::Yices2Solver()
    : AbsSmtSolver(solvers::YICES2), config(yices_new_config())
{
}

Yices2Solver::~Yices2Solver() { yices_free_config(config); }

void Yices2Solver::set_opt(const std::string option, const std::string value)
{
  if (option == "produce-models" || option == "produce-unsat-assumptions")
  {
    if (!backend::options::to_bool(option, value))
    {
      throw NotImplementedException("Yices2 cannot turn off " + option);
    }
  }
  else if (option == "incremental")
  {
    if (ctx)
    {
      throw IncorrectUsageException(
          "Yices2 can only set incremental before the first assertion, "
          "check or push");
    }
    yices_set_config(
        config,
        "mode",
        backend::options::to_bool(option, value) ? "push-pop" : "one-shot");
  }
  else if (option == "time-limit")
  {
    time_limit = backend::options::to_time_limit(value);
  }
  else if (option == "produce-unsat-model-interpolants")
  {
    if (ctx)
    {
      throw IncorrectUsageException(
          "Yices2 can only set produce-unsat-model-interpolants before the "
          "first assertion, check or push");
    }
    const char * yices_value =
        backend::options::to_bool(option, value) ? "true" : "false";
    if (yices_set_config(config, "model-interpolation", yices_value) < 0)
    {
      Yices2InstanceRef::throw_error();
    }
  }
  else
  {
    throw NotImplementedException("Yices2 does not support the option "
                                  + option);
  }
}

void Yices2Solver::set_logic(const std::string logic)
{
  if (ctx)
  {
    throw IncorrectUsageException(
        "Yices2 can only set the logic before the first assertion, check or "
        "push");
  }
  if (!smtlib::is_logic(logic))
  {
    throw IncorrectUsageException(logic + " is not an SMT-LIB logic");
  }
  // Yices cannot copy a configuration, so try the logic on a scratch one
  // first; a logic Yices rejects, such as one this build does not support,
  // then leaves the configuration as it was
  ctx_config_t * scratch_config = yices_new_config();
  context_t * scratch_ctx = nullptr;
  if (yices_default_config_for_logic(scratch_config, logic.c_str()) == 0)
  {
    scratch_ctx = yices_new_context(scratch_config);
  }
  yices_free_config(scratch_config);
  if (!scratch_ctx)
  {
    // A Yices2 without QF_EIA still solves the ** Pow is under QF_NIA, as
    // far as it can.
    if (logic == "QF_EIA")
    {
      set_logic("QF_NIA");
      return;
    }
    throw NotImplementedException("Yices2 cannot use logic " + logic + ": "
                                  + get_yices2_error());
  }
  yices_free_context(scratch_ctx);

  yices_default_config_for_logic(config, logic.c_str());
  logic_ = logic;
}

std::shared_ptr<context_t> Yices2Solver::get_context()
{
  if (!ctx)
  {
    context_t * c = yices_new_context(config);
    if (!c)
    {
      throw IncorrectUsageException(
          "Yices2 cannot create a context with the logic and options set: "
          + get_yices2_error());
    }
    ctx = std::shared_ptr<context_t>(c, ContextDeleter());
  }
  return ctx;
}

ctx_config_t * Yices2Solver::get_config() { return config; }

Term Yices2Solver::make_term(bool b) const
{
  term_t y_term;
  if (b)
  {
    y_term = yices_true();
  }
  else
  {
    y_term = yices_false();
  }

  return checked_term(y_term);
}

Term Yices2Solver::make_term(int64_t i, const Sort & sort) const
{
  SortKind sk = sort->get_kind();
  term_t y_term;
  if (sk == SortKind::INT || sk == SortKind::REAL)
  {
    y_term = yices_int64(i);
  }
  else if (sk == SortKind::BV)
  {
    y_term = yices_bvconst_int64(backend::narrow_width(sort->get_width()), i);
  }
  else
  {
    std::string msg("Can't create value ");
    msg += std::to_string(i);
    msg += " with sort ";
    msg += sort->to_string();
    throw IncorrectUsageException(msg);
  }

  return checked_term(y_term);
}

Term Yices2Solver::make_term(const std::string val,
                             const Sort & sort,
                             uint64_t base) const
{
  term_t y_term;

  SortKind sk = sort->get_kind();
  if (sk == SortKind::BV)
  {
    std::uint64_t width = sort->get_width();
    y_term = width <= 64
                 ? yices_bvconst_uint64(backend::narrow_width(width),
                                        bv_value_to_uint64(val, base, width))
                 : yices_parse_bvbin(bv_value_to_bits(val, base, sort).c_str());
  }
  else if (sk == SortKind::REAL)
  {
    std::string decimal = arith_value_to_decimal(sk, val, base);
    std::string msg =
        "Can't create value " + val + " with sort " + sort->to_string();
    // yices_parse_float reads only a leading number, so "1/2" as 1, while
    // yices_parse_rational reads no decimals
    y_term = decimal.find('/') == std::string::npos
                 ? yices_parse_float(decimal.c_str())
                 : yices_parse_rational(decimal.c_str());
    if (y_term == NULL_TERM)
    {
      // such as division by zero
      yices_clear_error();
      throw IncorrectUsageException(msg);
    }
  }
  else if (sk == SortKind::INT)
  {
    std::string decimal = arith_value_to_decimal(sk, val, base);
    std::string msg =
        "Can't create value " + val + " with sort " + sort->to_string();
    // yices_parse_rational reads "+-5"
    // reads an integer of any size
    y_term = yices_parse_rational(decimal.c_str());
    if (y_term == NULL_TERM)
    {
      yices_clear_error();
      throw IncorrectUsageException(msg);
    }
  }
  else
  {
    std::string msg("Can't create value ");
    msg += val;
    msg += " with sort ";
    msg += sort->to_string();
    throw IncorrectUsageException(msg);
  }

  return checked_term(y_term);
}

Term Yices2Solver::make_term(const Term & val, const Sort & sort) const
{
  // Yices writes a constant array as (lambda (i) val) and reduces any
  // application of one, so reading and storing work. What its context will
  // not hold is such a lambda equated with an uninterpreted array, and its
  // model cannot evaluate the array itself; get_array_values says so.
  if (sort->get_kind() != SortKind::ARRAY)
  {
    throw IncorrectUsageException("Can't make a constant array of sort "
                                  + sort->to_string()
                                  + ", which is not an array sort");
  }
  std::shared_ptr<Yices2Sort> ysort = backend::pointer_cast<Yices2Sort>(sort);
  std::shared_ptr<Yices2Term> yval = backend::pointer_cast<Yices2Term>(val);

  // a variable, not an uninterpreted term, as yices_lambda takes only the
  // first; the same one each time, so Yices finds an equal lambda it made
  term_t index = Yices2InstanceRef::get_index_variable(
      yices_type_child(ysort->get_ytype(), 0));
  term_t y_term = yices_lambda(1, &index, yval->term);
  if (y_term == NULL_TERM)
  {
    Yices2InstanceRef::throw_error();
  }
  return std::make_shared<Yices2Term>(y_term);
}

void Yices2Solver::do_assert(const Term & t)
{
  std::shared_ptr<Yices2Term> yterm = backend::pointer_cast<Yices2Term>(t);
  yices_assert_formula(get_context().get(), yterm->term);
  if (yices_error_code() != 0)
  {
    Yices2InstanceRef::throw_error();
  }
  assertions.push_back(t);
}

Result Yices2Solver::check_sat()
{
  timelimit_start();
  smt_status_t res = yices_check_context(get_context().get(), NULL);
  bool tl_triggered = timelimit_end();

  if (yices_error_code() != 0)
  {
    Yices2InstanceRef::throw_error();
  }

  if (res == YICES_STATUS_SAT)
  {
    return Result::sat();
  }
  else if (res == YICES_STATUS_UNSAT)
  {
    return Result::unsat();
  }
  else if (tl_triggered)
  {
    return Result::unknown("Time limit reached.");
  }
  else
  {
    return Result::unknown();
  }
}

Result Yices2Solver::do_check_sat_assuming(const TermVec & assumptions)
{
  std::vector<term_t> y_assumps;
  y_assumps.reserve(assumptions.size());
  for (const Term & a : assumptions)
  {
    y_assumps.push_back(backend::pointer_cast<Yices2Term>(a)->term);
  }

  // Narrowed before the timer is claimed, which a throw would leave claimed
  const uint32_t num_assumps =
      backend::narrow<uint32_t>(y_assumps.size(), "a number of assumptions");
  timelimit_start();
  smt_status_t res = yices_check_context_with_assumptions(
      get_context().get(), NULL, num_assumps, y_assumps.data());
  bool tl_triggered = timelimit_end();

  if (yices_error_code() != 0)
  {
    Yices2InstanceRef::throw_error();
  }

  if (res == YICES_STATUS_SAT)
  {
    return Result::sat();
  }
  else if (res == YICES_STATUS_UNSAT)
  {
    return Result::unsat();
  }
  else if (tl_triggered)
  {
    return Result::unknown("Time limit reached.");
  }
  else
  {
    return Result::unknown();
  }
}

void Yices2Solver::do_push(uint64_t num)
{
  if (yices_context_status(get_context().get()) == YICES_STATUS_UNSAT)
  {
    scope_starts.insert(scope_starts.end(), num, assertions.size());
    pushes_after_unsat += num;
    return;
  }

  for (size_t i = 0; i < num; ++i)
  {
    if (yices_push(get_context().get()) < 0)
    {
      // undo the levels this call pushed before the refused one
      for (size_t j = 0; j < i; ++j)
      {
        yices_pop(get_context().get());
      }
      Yices2InstanceRef::throw_error();
    }
  }
  scope_starts.insert(scope_starts.end(), num, assertions.size());
}

void Yices2Solver::do_pop(uint64_t num)
{
  for (size_t i = 0; i < num; ++i)
  {
    if (pushes_after_unsat)
    {
      pushes_after_unsat--;
      continue;
    }
    if (yices_pop(get_context().get()) < 0)
    {
      Yices2InstanceRef::throw_error();
    }
  }
  assertions.resize(scope_starts[scope_starts.size() - num]);
  scope_starts.resize(scope_starts.size() - num);
}

Term Yices2Solver::get_value(const Term & t) const
{
  std::shared_ptr<Yices2Term> yterm = backend::pointer_cast<Yices2Term>(t);
  std::unique_ptr<model_t, decltype(&yices_free_model)> model(
      ctx ? yices_get_model(ctx.get(), true) : nullptr, &yices_free_model);
  if (!model)
  {
    yices_clear_error();
    throw IncorrectUsageException(
        "Last call to check_sat was not sat, cannot get a model");
  }

  Term res;
  if (yices_term_is_function(yterm->term))
  {
    Sort sort = t->get_sort();
    if (sort->get_kind() != SortKind::ARRAY)
    {
      throw NotImplementedException(
          "Yices2 can't turn the value of a function into a term, as "
          "yices_get_value_as_term fails for a function type; use get_value "
          "on an application of it instead");
    }
    // an array is a function to Yices, so yices_get_value_as_term refuses it
    // too, but its model can be read entry by entry
    if (t->is_value())
    {
      res = t;
    }
    else
    {
      Term base;
      UnorderedTermMap entries = get_array_values(t, base);
      res = make_term(base, sort);
      for (const auto & [index, element] : entries)
      {
        res = make_term(Op::Store, res, index, element);
      }
    }
  }
  else
  {
    term_t value = yices_get_value_as_term(model.get(), yterm->term);
    if (value == NULL_TERM)
    {
      // the model declines some terms, one containing a lambda among them,
      // and a term built from NULL_TERM only fails later and further away
      throw NotImplementedException("Yices2 cannot evaluate "
                                    + yterm->to_string()
                                    + " in a model: " + get_yices2_error());
    }
    res = std::make_shared<Yices2Term>(value);
  }
  return res;
}

UnorderedTermMap Yices2Solver::get_array_values(const Term & arr,
                                                Term & out_const_base) const
{
  out_const_base = nullptr;
  std::shared_ptr<Yices2Term> yarr = backend::pointer_cast<Yices2Term>(arr);
  Sort arrsort = arr->get_sort();
  Sort idxsort = arrsort->get_indexsort();
  Sort elemsort = arrsort->get_elemsort();
  std::unique_ptr<model_t, decltype(&yices_free_model)> model(
      ctx ? yices_get_model(ctx.get(), true) : nullptr, &yices_free_model);
  if (!model)
  {
    yices_clear_error();
    throw IncorrectUsageException(
        "Last call to check_sat was not sat, cannot get a model");
  }

  // A constant array is a lambda, which Yices' model can apply but not
  // evaluate on its own: asking gives "can't evaluate lambdas". Reading an
  // index out of one does work, so get_value is the way to a constant
  // array's contents.
  if (arr->is_value())
  {
    throw NotImplementedException(
        "Yices2 cannot give the model of a constant array, which it writes "
        "as a lambda and will not evaluate; read an index with get_value "
        "instead");
  }

  // Yices models an array as a function: one default value, plus a mapping
  // for each index that differs from it. The default is the constant base.
  yval_t node;
  if (yices_get_value(model.get(), yarr->term, &node) < 0)
  {
    Yices2InstanceRef::throw_error();
  }
  if (yices_val_function_arity(model.get(), &node) != 1)
  {
    throw NotImplementedException(
        "Yices2 gave an array model of arity other than one");
  }

  yval_t def;
  yval_vector_t mappings;
  yices_init_yval_vector(&mappings);
  if (yices_val_expand_function(model.get(), &node, &def, &mappings) < 0)
  {
    yices_delete_yval_vector(&mappings);
    Yices2InstanceRef::throw_error();
  }

  UnorderedTermMap assignments;
  try
  {
    out_const_base = term_from_yval(*this, model.get(), def, elemsort);
    std::for_each_n(mappings.data, mappings.size, [&](yval_t & mapping) {
      yval_t index;
      yval_t value;
      if (yices_val_expand_mapping(model.get(), &mapping, &index, &value) < 0)
      {
        Yices2InstanceRef::throw_error();
      }
      assignments[term_from_yval(*this, model.get(), index, idxsort)] =
          term_from_yval(*this, model.get(), value, elemsort);
    });
  }
  catch (...)
  {
    yices_delete_yval_vector(&mappings);
    throw;
  }
  yices_delete_yval_vector(&mappings);
  return assignments;
}

void Yices2Solver::get_unsat_assumptions(UnorderedTermSet & out) const
{
  if (!ctx)
  {
    throw IncorrectUsageException(
        "Last call to check_sat was not unsat, cannot get unsat core");
  }
  term_vector_t ycore;
  yices_init_term_vector(&ycore);
  int32_t err_code = yices_get_unsat_core(ctx.get(), &ycore);
  // yices2 documentation: returns -1 if ctx status was not UNSAT
  if (err_code == -1)
  {
    yices_delete_term_vector(&ycore);
    yices_clear_error();
    throw IncorrectUsageException(
        "Last call to check_sat was not unsat, cannot get unsat core");
  }

  try
  {
    std::for_each_n(ycore.data, ycore.size, [&](term_t t) {
      if (!t)
      {
        throw SolverException("Yices2 gave an empty term in the unsat core");
      }
      out.insert(std::make_shared<Yices2Term>(t));
    });
  }
  catch (...)
  {
    yices_delete_term_vector(&ycore);
    throw;
  }
  yices_delete_term_vector(&ycore);
}

Sort Yices2Solver::make_sort(const std::string name, uint64_t arity) const
{
  if (arity)
  {
    std::uint32_t n = backend::narrow<std::uint32_t>(arity, "an arity");
    std::int32_t constructor_id = yices_type_constructor(name.c_str(), n);
    if (constructor_id < 0)
    {
      Yices2InstanceRef::throw_error();
    }
    Yices2InstanceRef::add_constructor(constructor_id, name, n);
    return std::make_shared<Yices2Sort>(NULL_TYPE, false, constructor_id);
  }

  type_t y_sort = yices_new_uninterpreted_type();
  yices_set_type_name(y_sort, name.c_str());
  if (yices_error_code() != 0)
  {
    Yices2InstanceRef::throw_error();
  }
  return std::make_shared<Yices2Sort>(y_sort);
}

Sort Yices2Solver::make_sort(const Sort & sort_con, const SortVec & sorts) const
{
  std::shared_ptr<Yices2Sort> ycon =
      backend::pointer_cast<Yices2Sort>(sort_con);
  if (ycon->get_kind() != SortKind::UNINTERPRETED_CONS)
  {
    throw IncorrectUsageException("Sort " + sort_con->to_string()
                                  + " is not a sort constructor");
  }
  std::size_t arity = ycon->get_arity();
  if (sorts.size() != arity)
  {
    throw IncorrectUsageException(
        "Expected " + std::to_string(arity) + " sort arguments to "
        + sort_con->to_string() + " but got " + std::to_string(sorts.size()));
  }
  std::vector<type_t> params;
  for (const Sort & s : sorts)
  {
    params.push_back(backend::pointer_cast<Yices2Sort>(s)->get_ytype());
  }
  // Yices gives back the type it made for the same arguments
  type_t y_sort = yices_instance_type(
      ycon->constructor_id, static_cast<std::uint32_t>(arity), params.data());
  if (y_sort == NULL_TYPE)
  {
    Yices2InstanceRef::throw_error();
  }
  Yices2InstanceRef::add_instance(y_sort, ycon->constructor_id, params);
  return std::make_shared<Yices2Sort>(y_sort);
}

Sort Yices2Solver::make_sort(SortKind sk) const
{
  type_t y_sort;

  if (sk == SortKind::BOOL)
  {
    y_sort = yices_bool_type();
  }
  else if (sk == SortKind::INT)
  {
    y_sort = yices_int_type();
  }
  else if (sk == SortKind::REAL)
  {
    y_sort = yices_real_type();
  }
  else
  {
    throw IncorrectUsageException("Can't make a sort of kind " + to_string(sk)
                                  + " without arguments");
  }

  if (yices_error_code() != 0)
  {
    Yices2InstanceRef::throw_error();
  }

  return std::make_shared<Yices2Sort>(y_sort);
}

Sort Yices2Solver::make_sort(SortKind sk, uint64_t size) const
{
  type_t y_sort;

  if (sk == SortKind::BV)
  {
    y_sort = yices_bv_type(backend::narrow_width(size));
  }
  else
  {
    throw IncorrectUsageException("Can't make a sort of kind " + to_string(sk)
                                  + " from an integer");
  }

  if (yices_error_code() != 0)
  {
    Yices2InstanceRef::throw_error();
  }

  return std::make_shared<Yices2Sort>(y_sort);
}

Sort Yices2Solver::make_sort(SortKind sk, const SortVec & sorts) const
{
  type_t y_sort;

  if (sk == SortKind::FUNCTION)
  {
    if (sorts.size() < 2)
    {
      throw IncorrectUsageException("A function sort needs at least two sorts");
    }

    // arity is one less, because last sort is return sort
    uint32_t arity = backend::narrow_num_args(sorts.size() - 1);

    std::vector<type_t> ysorts;

    ysorts.reserve(arity);

    type_t ys;
    for (uint32_t i = 0; i < arity; i++)
    {
      ys = backend::pointer_cast<Yices2Sort>(sorts[i])->get_ytype();
      ysorts.push_back(ys);
    }

    Sort sort = sorts.back();
    ys = backend::pointer_cast<Yices2Sort>(sort)->get_ytype();

    y_sort = yices_function_type(arity, ysorts.data(), ys);
  }
  else if (sk == SortKind::ARRAY && sorts.size() == 2)
  {
    std::shared_ptr<Yices2Sort> s1 =
        backend::pointer_cast<Yices2Sort>(sorts[0]);
    std::shared_ptr<Yices2Sort> s2 =
        backend::pointer_cast<Yices2Sort>(sorts[1]);
    y_sort = yices_function_type1(s1->get_ytype(), s2->get_ytype());
  }
  else
  {
    throw IncorrectUsageException("Can't make a sort of kind " + to_string(sk)
                                  + " from " + std::to_string(sorts.size())
                                  + " sorts");
  }

  if (yices_error_code() != 0)
  {
    Yices2InstanceRef::throw_error();
  }

  return std::make_shared<Yices2Sort>(y_sort, sk == SortKind::FUNCTION);
}

Term Yices2Solver::make_symbol(const std::string name, const Sort & sort) const
{
  if (symbol_table.find(name) != symbol_table.end())
  {
    throw IncorrectUsageException("Symbol " + name + " has already been used");
  }

  std::shared_ptr<Yices2Sort> ysort = backend::pointer_cast<Yices2Sort>(sort);
  term_t y_term = yices_new_uninterpreted_term(ysort->get_ytype());
  yices_set_term_name(y_term, name.c_str());

  if (ysort->get_kind() == SortKind::FUNCTION)
  {
    Yices2InstanceRef::mark_function(y_term);
  }
  Term sym = std::make_shared<Yices2Term>(y_term);
  symbol_table[name] = sym;
  return sym;
}

Term Yices2Solver::get_symbol(const std::string & name) const
{
  auto it = symbol_table.find(name);
  if (it == symbol_table.end())
  {
    throw IncorrectUsageException("Symbol named " + name + " does not exist");
  }
  return it->second;
}

Term Yices2Solver::make_param(const std::string name, const Sort & sort) const
{
  std::shared_ptr<Yices2Sort> ysort = backend::pointer_cast<Yices2Sort>(sort);
  // a variable, not an uninterpreted term: this is the one a quantifier can
  // bind, and the only one yices_forall and yices_lambda accept
  term_t y_term = yices_new_variable(ysort->get_ytype());
  yices_set_term_name(y_term, name.c_str());
  return std::make_shared<Yices2Term>(y_term);
}

Term Yices2Solver::make_term(Op op, const TermVec & terms) const
{
  size_t size = terms.size();
  if (!size)
  {
    throw IncorrectUsageException("Can't apply " + op.to_string()
                                  + " to zero terms");
  }

  std::vector<term_t> yterms;
  yterms.reserve(size);
  for (const auto & t : terms)
  {
    yterms.push_back(backend::pointer_cast<Yices2Term>(t)->term);
  }

  term_t res;
  if (size == 1)
  {
    res = unary_term(op, yterms[0]);
  }
  else if (op.kind() == Op::Forall || op.kind() == Op::Exists)
  {
    // Yices2 has quantifiers, but this backend does not build them yet
    throw NotImplementedException(to_string(op.kind())
                                  + " is not implemented for Yices2");
  }
  else if (op.kind() == Op::Apply)
  {
    if (!yices_term_is_function(yterms[0]))
    {
      std::string msg(
          "Expecting an uninterpreted function to be used with Apply but got ");
      msg += terms[0]->to_string();
      throw IncorrectUsageException(msg);
    }
    // the first term is the function, applied to the rest
    res = yices_application(
        yterms[0], backend::narrow_num_args(size - 1), &yterms[1]);
  }
  else if (size == 2)
  {
    res = binary_term(op, yterms[0], yterms[1]);
  }
  else if (size == 3 && op.kind() == Op::Ite)
  {
    res = yices_ite(yterms[0], yterms[1], yterms[2]);
  }
  else if (size == 3 && op.kind() == Op::Store)
  {
    res = ext_yices_store(yterms[0], yterms[1], yterms[2]);
  }
  else
  {
    Term variadic = variadic_term(op, yterms);
    return variadic ? variadic : make_nary_term(op, terms);
  }

  return checked_term(res);
}

void Yices2Solver::do_reset()
{
  // only this solver's own state: yices_reset would delete the terms,
  // contexts and configurations of every other solver too
  ctx.reset();
  yices_free_config(config);
  config = yices_new_config();
  symbol_table.clear();
  pushes_after_unsat = 0;
  time_limit = std::chrono::duration<double>::zero();
  logic_ = "ALL";
  assertions.clear();
  scope_starts.clear();
}

void Yices2Solver::do_reset_assertions()
{
  if (ctx)
  {
    yices_reset_context(ctx.get());
  }
  pushes_after_unsat = 0;
  assertions.clear();
  scope_starts.clear();
}

void Yices2Solver::dump_smt2(std::string filename) const
{
  std::ofstream out(filename);
  if (!out)
  {
    throw SystemException("Cannot open " + filename + " for writing");
  }
  smtlib::benchmark(out, logic_, assertions);
  out.close();
  if (!out)
  {
    throw SystemException("Cannot write " + filename);
  }
}

Term Yices2Solver::substitute(const Term term,
                              const UnorderedTermMap & substitution_map) const
{
  std::shared_ptr<Yices2Term> yterm = backend::pointer_cast<Yices2Term>(term);

  std::vector<term_t> to_subst;
  std::vector<term_t> values;

  std::shared_ptr<Yices2Term> tmp_key;
  std::shared_ptr<Yices2Term> tmp_val;

  for (auto elem : substitution_map)
  {
    tmp_key = backend::pointer_cast<Yices2Term>(elem.first);
    // Yices2 keeps arithmetic as normalised polynomials, so another key need
    // not occur in the term even where it was used to build it
    term_constructor_t tc = yices_term_constructor(tmp_key->term);
    if (tc != YICES_VARIABLE && tc != YICES_UNINTERPRETED_TERM)
    {
      throw NotImplementedException(
          "Yices2 can only substitute symbols and params, not "
          + elem.first->to_string());
    }

    to_subst.push_back(tmp_key->term);
    tmp_val = backend::pointer_cast<Yices2Term>(elem.second);

    values.push_back(tmp_val->term);
  }

  term_t res = yices_subst_term(
      backend::narrow<uint32_t>(to_subst.size(), "a number of substitutions"),
      to_subst.data(),
      values.data(),
      yterm->term);

  return checked_term(res);
}

// helpers
void Yices2Solver::timelimit_start()
{
  if (time_limit != std::chrono::duration<double>::zero())
  {
    context_t * none = nullptr;
    if (!running_ctx.compare_exchange_strong(none, get_context().get()))
    {
      throw NotImplementedException(
          "Yices2 time limits use the process's one SIGALRM timer, so only "
          "one time-limited check can run at a time");
    }
    // Checked after the claim, so that the timer of another check is not
    // mistaken for the program's.
    itimerval program_timer{};
    getitimer(ITIMER_REAL, &program_timer);
    if (program_timer.it_value.tv_sec != 0
        || program_timer.it_value.tv_usec != 0)
    {
      running_ctx = nullptr;
      throw NotImplementedException(
          "Yices2 time limits use the process's one SIGALRM timer, so a "
          "time-limited check cannot run while the program's own timer is "
          "armed");
    }
    // The handler goes in before the timer is armed: a SIGALRM reaching the
    // default action ends the process.
    struct sigaction timelimit_action{};
    timelimit_action.sa_handler = yices2_timelimit_handler;
    sigemptyset(&timelimit_action.sa_mask);
    timelimit_action.sa_flags = SA_RESTART;
    sigaction(SIGALRM, &timelimit_action, &program_alarm_action);
    // macOS's setitimer refuses more than 100000000 seconds, which a longer
    // limit is cut to, and a timer of zero is disarmed rather than fired, so
    // a positive limit under a microsecond waits one.
    const double seconds = std::min(time_limit.count(), 100000000.0);
    itimerval timer{};
    timer.it_value.tv_sec = static_cast<time_t>(seconds);
    timer.it_value.tv_usec = static_cast<suseconds_t>(
        (seconds - static_cast<double>(timer.it_value.tv_sec)) * 1e6);
    if (timer.it_value.tv_sec == 0 && timer.it_value.tv_usec == 0)
    {
      timer.it_value.tv_usec = 1;
    }
    setitimer(ITIMER_REAL, &timer, nullptr);
  }
}

bool Yices2Solver::timelimit_end()
{
  bool res = false;
  if (time_limit != std::chrono::duration<double>::zero())
  {
    // Cancel first: clearing running_ctx before the timer is off leaves a
    // window where the handler runs against a null context.
    itimerval disarm{};
    setitimer(ITIMER_REAL, &disarm, nullptr);
    // Restored before the claim is released, which lets another check save
    // its own copy over this one.
    sigaction(SIGALRM, &program_alarm_action, nullptr);
    res |= yices2_terminated != 0;
    yices2_terminated = 0;
    running_ctx = nullptr;
  }
  return res;
}

/* end Yices2Solver implementation */

}  // namespace smt
