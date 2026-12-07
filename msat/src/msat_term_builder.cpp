/*!
 * \file msat_term_builder.cpp
 * \brief MathSAT implementation of AbsTermBuilder
 * \author Makai Mann
 * \author Áron Ricardo Perez-Lopez
 * \date 2019
 * \copyright See the LICENSE file in the top-level source directory.
 */
#include "smt-switch/msat_term_builder.h"

#include <gmp.h>
#include <mathsat.h>

#include <cstddef>
#include <cstdint>
#include <limits>
#include <memory>
#include <string>
#include <utility>
#include <vector>

#include "smt-switch/exceptions.h"
#include "smt-switch/msat_env.h"
#include "smt-switch/msat_sort.h"
#include "smt-switch/msat_term.h"
#include "smt-switch/name_utils.h"
#include "smt-switch/ops.h"
#include "smt-switch/option_utils.h"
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

msat_term ext_msat_make_ite(const MsatEnv & env,
                            msat_term i,
                            msat_term t,
                            msat_term el)
{
  msat_type itype = msat_term_get_type(i);
  msat_type ttype = msat_term_get_type(t);
  msat_type eltype = msat_term_get_type(el);

  if (!msat_is_bool_type(env.get(), itype))
  {
    std::string msg("Expecting a Boolean condition for ITE but got ");
    throw IncorrectUsageException(msg + env.to_smtlib2_term(i));
  }

  // msat_make_term_ite accepts no Bool branches
  if (msat_is_bool_type(env.get(), ttype)
      && msat_is_bool_type(env.get(), eltype))
  {
    return msat_make_or(
        env.get(),
        msat_make_and(env.get(), i, t),
        msat_make_and(env.get(), msat_make_not(env.get(), i), el));
  }

  // MathSAT makes an integer-valued Real an Int, and accepts an Int branch
  // next to a Real one, so it is left to judge which branches match
  msat_term res = msat_make_term_ite(env.get(), i, t, el);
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

  std::size_t width;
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
                        const std::vector<std::uint32_t> & words,
                        std::uint64_t width)
{
  // msat_make_bv_number reads a string far more slowly
  mpz_t value;
  mpz_init(value);
  // the lowest word first, each in the machine's byte order
  mpz_import(
      value, words.size(), -1, sizeof(std::uint32_t), 0, 0, words.data());
  msat_term res = msat_make_bv_mpz_number(e, value, width);
  mpz_clear(value);
  return res;
}

/** Refuses op applied to num_args arguments, which MathSAT has no operator
 *  for
 *  @throws IncorrectUsageException where SMT-LIB does not allow that many
 *          arguments
 *  @throws NotImplementedException otherwise
 */
[[noreturn]] void throw_unsupported(const Op & op, std::size_t num_args)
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

MsatTermBuilder::MsatTermBuilder() = default;

Sort MsatTermBuilder::make_sort(const std::string & name,
                                std::uint64_t arity) const
{
  // an instance of a sort constructor is an uninterpreted MathSAT type of an
  // internal name, which a user sort of that name would be
  backend::check_internal_name(name);
  const std::shared_ptr<MsatEnv> & env = env_wrapper_.env();
  if (arity)
  {
    return std::make_shared<MsatSort>(env, name, arity);
  }
  return std::make_shared<MsatSort>(
      env, msat_get_simple_type(env->get(), name.c_str()));
}

Sort MsatTermBuilder::make_sort(const Sort & sort_con,
                                const SortVec & sorts) const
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
  const std::shared_ptr<MsatEnv> & env = env_wrapper_.env();
  return std::make_shared<MsatSort>(
      env, env->add_instance(mcon->get_uninterpreted_name(), params));
}

Sort MsatTermBuilder::make_sort(SortKind sk) const
{
  const std::shared_ptr<MsatEnv> & env = env_wrapper_.env();
  if (sk == SortKind::BOOL)
  {
    return std::make_shared<MsatSort>(env, msat_get_bool_type(env->get()));
  }
  else if (sk == SortKind::INT)
  {
    return std::make_shared<MsatSort>(env, msat_get_integer_type(env->get()));
  }
  else if (sk == SortKind::REAL)
  {
    return std::make_shared<MsatSort>(env, msat_get_rational_type(env->get()));
  }
  else
  {
    throw IncorrectUsageException("Can't make a sort of kind " + to_string(sk)
                                  + " without arguments");
  }
}

Sort MsatTermBuilder::make_sort(SortKind sk, std::uint64_t size) const
{
  const std::shared_ptr<MsatEnv> & env = env_wrapper_.env();
  if (sk == SortKind::BV)
  {
    return std::make_shared<MsatSort>(env, msat_get_bv_type(env->get(), size));
  }
  else
  {
    throw IncorrectUsageException("Can't make a sort of kind " + to_string(sk)
                                  + " from an integer");
  }
}

Sort MsatTermBuilder::make_sort(SortKind sk, const SortVec & sorts) const
{
  const std::shared_ptr<MsatEnv> & env = env_wrapper_.env();
  if (sk == SortKind::FUNCTION)
  {
    if (sorts.size() < 2)
    {
      throw IncorrectUsageException("A function sort needs at least two sorts");
    }

    // arity is one less, because last sort is return sort
    std::size_t arity = sorts.size() - 1;

    std::vector<msat_type> msorts;
    msorts.reserve(arity);
    msat_type msort;
    for (std::size_t i = 0; i < arity; i++)
    {
      msort = get_msat_sort(sorts[i])->get_msat_type();
      if (msat_is_bool_type(env->get(), msort))
      {
        // mathsat does not support functions of booleans
        // convert to width one bitvector instead
        msort = msat_get_bv_type(env->get(), 1);
      }
      msorts.push_back(msort);
    }
    msort = get_msat_sort(sorts.back())->get_msat_type();
    msat_type mfunsort =
        msat_get_function_type(env->get(), msorts.data(), arity, msort);
    return std::make_shared<MsatSort>(env, mfunsort);
  }
  else if (sk == SortKind::ARRAY && sorts.size() == 2)
  {
    std::shared_ptr<MsatSort> midxsort = get_msat_sort(sorts[0]);
    std::shared_ptr<MsatSort> melemsort = get_msat_sort(sorts[1]);
    return std::make_shared<MsatSort>(
        env,
        msat_get_array_type(
            env->get(), midxsort->get_msat_type(), melemsort->get_msat_type()));
  }
  else
  {
    throw IncorrectUsageException("Can't make a sort of kind " + to_string(sk)
                                  + " from " + std::to_string(sorts.size())
                                  + " sorts");
  }
}

Term MsatTermBuilder::make_term(bool b) const
{
  const std::shared_ptr<MsatEnv> & env = env_wrapper_.env();
  if (b)
  {
    return std::make_shared<MsatTerm>(env, msat_make_true(env->get()));
  }
  else
  {
    return std::make_shared<MsatTerm>(env, msat_make_false(env->get()));
  }
}

Term MsatTermBuilder::make_term(std::int64_t i, const Sort & sort) const
{
  const std::shared_ptr<MsatEnv> & env = env_wrapper_.env();
  try
  {
    SortKind sk = sort->get_kind();
    if (sk == SortKind::BV)
    {
      msat_term mval = make_bv_value(
          env->get(),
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
      // msat_make_int_number accepts only an int, which would truncate i
      std::string sval = std::to_string(i);
      msat_term mval = msat_make_number(env->get(), sval.c_str());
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

Term MsatTermBuilder::make_term(const std::string & val,
                                const Sort & sort,
                                std::uint64_t base) const
{
  const std::shared_ptr<MsatEnv> & env = env_wrapper_.env();
  try
  {
    SortKind sk = sort->get_kind();
    if (sk == SortKind::BV)
    {
      msat_term mval =
          make_bv_value(env->get(),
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
      msat_term mval = msat_make_number(env->get(), decimal.c_str());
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

Term MsatTermBuilder::make_term(const Term & val, const Sort & sort) const
{
  const std::shared_ptr<MsatEnv> & env = env_wrapper_.env();
  if (sort->get_kind() != SortKind::ARRAY)
  {
    throw IncorrectUsageException("Can't make a constant array of sort "
                                  + sort->to_string()
                                  + ", which is not an array sort");
  }
  std::shared_ptr<MsatSort> msort = get_msat_sort(sort);
  std::shared_ptr<MsatTerm> mval = get_msat_term(val);
  return std::make_shared<MsatTerm>(
      env,
      msat_make_array_const(env->get(), msort->get_msat_type(), mval->term));
}

Term MsatTermBuilder::make_symbol(const std::string & name,
                                  const Sort & sort) const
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
  backend::check_internal_name(name);
  const std::shared_ptr<MsatEnv> & env = env_wrapper_.env();
  msat_decl decl = msat_find_decl(env->get(), name.c_str());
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

  decl =
      msat_declare_function(env->get(), name.c_str(), msort->get_msat_type());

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
    msat_term res = msat_make_constant(env->get(), decl);
    if (MSAT_ERROR_TERM(res))
    {
      throw IncorrectUsageException("MathSAT refused to make a constant for "
                                    + name);
    }
    return std::make_shared<MsatTerm>(env, res);
  }
}

Term MsatTermBuilder::get_symbol(const std::string & name) const
{
  // with no environment yet, no symbol has been made
  msat_decl decl = env_wrapper_.is_initialized()
                       ? msat_find_decl(env_wrapper_.env()->get(), name.c_str())
                       : msat_decl{};
  if (MSAT_ERROR_DECL(decl))
  {
    // symbol already exists
    throw IncorrectUsageException("Symbol named " + name + " does not exist");
  }

  const std::shared_ptr<MsatEnv> & env = env_wrapper_.env();
  msat_term res = msat_make_constant(env->get(), decl);
  if (MSAT_ERROR_TERM(res))
  {
    // assume it is a function
    return std::make_shared<MsatTerm>(env, decl);
  }
  return std::make_shared<MsatTerm>(env, res);
}

Term MsatTermBuilder::make_param(const std::string & name,
                                 const Sort & sort) const
{
  const std::shared_ptr<MsatEnv> & env = env_wrapper_.env();
  std::shared_ptr<MsatSort> msort = get_msat_sort(sort);
  msat_term var =
      msat_make_variable(env->get(), name.c_str(), msort->get_msat_type());
  return std::make_shared<MsatTerm>(env, var);
}

Term MsatTermBuilder::make_term(Op op, const TermVec & terms) const
{
  const std::shared_ptr<MsatEnv> & env = env_wrapper_.env();
  std::size_t size = terms.size();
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
    res = unary_term(env->get(), op, mterms[0]);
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
    res = ext_msat_make_uf(env->get(), mterm->decl, margs);
  }
  else if (size == 2)
  {
    res = binary_term(env->get(), op, mterms[0], mterms[1]);
  }
  else if (size == 3 && op.kind() == Op::Ite)
  {
    res = ext_msat_make_ite(*env, mterms[0], mterms[1], mterms[2]);
  }
  else if (size == 3 && op.kind() == Op::Store)
  {
    res = msat_make_array_write(env->get(), mterms[0], mterms[1], mterms[2]);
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

Term MsatTermBuilder::substitute(
    const Term & term, const UnorderedTermMap & substitution_map) const
{
  if (substitution_map.size() == 0)
  {
    return term;
  }

  const std::shared_ptr<MsatEnv> & env = env_wrapper_.env();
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
      env->get(), mterm->term, to_subst.size(), to_subst.data(), values.data());

  return Term(new MsatTerm(env, res));
}

std::shared_ptr<msat_env> MsatTermBuilder::get_msat_env()
{
  const std::shared_ptr<MsatEnv> & env = env_wrapper_.env();
  return std::shared_ptr<msat_env>(env, &env->get());
}

bool MsatTermBuilder::is_initialized() const
{
  return env_wrapper_.is_initialized();
}

std::shared_ptr<MsatTerm> MsatTermBuilder::get_msat_term(const Term & t) const
{
  std::shared_ptr<MsatTerm> mterm = backend::pointer_cast<MsatTerm>(t);
  if (!env_wrapper_.owns(mterm->env))
  {
    backend::throw_bad_pointer(t);
  }
  return mterm;
}

std::shared_ptr<MsatSort> MsatTermBuilder::get_msat_sort(const Sort & s) const
{
  std::shared_ptr<MsatSort> msort = backend::pointer_cast<MsatSort>(s);
  if (!env_wrapper_.owns(msort->env))
  {
    backend::throw_bad_pointer(s);
  }
  return msort;
}

void MsatTermBuilder::reset_terms() { env_wrapper_.reset(); }

void MsatTermBuilder::set_msat_option(const std::string & option,
                                      const std::string & value)
{
  if (option == "incremental" || option == "produce-unsat-assumptions")
  {
    if (!backend::options::to_bool(option, value))
    {
      throw NotImplementedException("MathSAT cannot turn off " + option);
    }
    return;
  }
  if (option == "produce-models")
  {
    // MathSAT also accepts 1 and 0 for it, which SMT-LIB does not.
    env_wrapper_.set_option(
        "model_generation",
        backend::options::to_bool(option, value) ? "true" : "false");
    return;
  }
  env_wrapper_.set_option(option, value);
}

msat_config MsatTermBuilder::as_msat_config(const ConfigPtr & cfg)
{
  return msat_config{ cfg.get() };
}

void MsatTermBuilder::ConfigDeleter::operator()(void * repr) const
{
  msat_destroy_config(msat_config{ repr });
}

void MsatTermBuilder::EnvWrapper::set_logic(const std::string & logic_name)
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
  // MathSAT accepts any name, so the name is checked here.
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

const std::string & MsatTermBuilder::EnvWrapper::get_logic() const
{
  return logic;
}

void MsatTermBuilder::EnvWrapper::set_option(const std::string & name,
                                             const std::string & value)
{
  if (environment)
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
    // option it knows accepts one of these.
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

const std::shared_ptr<MsatEnv> & MsatTermBuilder::EnvWrapper::env()
{
  if (!environment)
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
    msat_env created = msat_create_env(as_msat_config(cfg));
    if (MSAT_ERROR_ENV(created))
    {
      throw IncorrectUsageException(
          "MathSAT refused its configuration; an option may be out of range");
    }
    environment =
        std::make_shared<MsatEnv>(created, msat_config{ cfg.release() });
  }
  return environment;
}

bool MsatTermBuilder::EnvWrapper::is_initialized() const
{
  return environment != nullptr;
}

bool MsatTermBuilder::EnvWrapper::owns(
    const std::shared_ptr<MsatEnv> & other) const
{
  return other == environment;
}

void MsatTermBuilder::EnvWrapper::reset()
{
  // terms and sorts still held keep the old environment alive, and the
  // configuration it was made from with it
  cfg.reset();
  pending.clear();
  logic.clear();
  environment.reset();
}

// end MsatSolver implementation

}  // namespace smt
