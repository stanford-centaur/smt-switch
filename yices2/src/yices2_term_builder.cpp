/*!
 * \file yices2_term_builder.cpp
 * \brief Yices2 implementation of AbsTermBuilder
 * \author Amalee Wilson
 * \author Makai Mann
 * \author Áron Ricardo Perez-Lopez
 * \date 2020
 * \copyright See the LICENSE file in the top-level source directory.
 */
#include "smt-switch/yices2_term_builder.h"

#include <gmp.h>
#include <yices.h>

#include <array>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <string>
#include <utility>
#include <vector>

#include "smt-switch/exceptions.h"
#include "smt-switch/ops.h"
#include "smt-switch/solver_utils.h"
#include "smt-switch/sort.h"
#include "smt-switch/term.h"
#include "smt-switch/yices2_instance_ref.h"
#include "smt-switch/yices2_sort.h"
#include "smt-switch/yices2_term.h"

// IWYU pragma: no_include <csignal>

namespace smt {

namespace {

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

/**
 * The Int constant a bit-vector constant stands for, read as unsigned or as
 * two's complement
 */
term_t bv_value_to_int(term_t bv_value, bool is_signed)
{
  const std::uint32_t width = yices_term_bitsize(bv_value);
  // yices gives the bits least significant first
  std::vector<std::int32_t> bits(width);
  yices_bv_const_value(bv_value, bits.data());
  mpz_t value;
  mpz_init(value);
  for (std::uint32_t i = 0; i < width; ++i)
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
 * The exponent of a Pow, which yices_power accepts as a std::uint32_t, so only
 * a constant non-negative integer that fits in one
 */
std::uint32_t pow_exponent(term_t term)
{
  bool fits = false;
  std::uint32_t res = 0;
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
      res = static_cast<std::uint32_t>(mpz_get_ui(mpq_numref(value)));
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
[[noreturn]] void throw_unsupported(const Op & op, std::size_t num_args)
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
      const std::uint32_t width = backend::narrow_index(op, op.indices[0]);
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
  const std::uint32_t n = backend::narrow_num_args(args.size());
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

Yices2TermBuilder::Yices2TermBuilder() = default;

Term Yices2TermBuilder::make_term(bool b) const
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

Term Yices2TermBuilder::make_term(std::int64_t i, const Sort & sort) const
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

Term Yices2TermBuilder::make_term(const std::string val,
                                  const Sort & sort,
                                  std::uint64_t base) const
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

Term Yices2TermBuilder::make_term(const Term & val, const Sort & sort) const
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

  // a variable, not an uninterpreted term, as yices_lambda accepts only the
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

Sort Yices2TermBuilder::make_sort(const std::string name,
                                  std::uint64_t arity) const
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

Sort Yices2TermBuilder::make_sort(const Sort & sort_con,
                                  const SortVec & sorts) const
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

Sort Yices2TermBuilder::make_sort(SortKind sk) const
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

Sort Yices2TermBuilder::make_sort(SortKind sk, std::uint64_t size) const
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

Sort Yices2TermBuilder::make_sort(SortKind sk, const SortVec & sorts) const
{
  type_t y_sort;

  if (sk == SortKind::FUNCTION)
  {
    if (sorts.size() < 2)
    {
      throw IncorrectUsageException("A function sort needs at least two sorts");
    }

    // arity is one less, because last sort is return sort
    std::uint32_t arity = backend::narrow_num_args(sorts.size() - 1);

    std::vector<type_t> ysorts;

    ysorts.reserve(arity);

    type_t ys;
    for (std::uint32_t i = 0; i < arity; i++)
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

Term Yices2TermBuilder::make_symbol(const std::string name,
                                    const Sort & sort) const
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

Term Yices2TermBuilder::get_symbol(const std::string & name) const
{
  auto it = symbol_table.find(name);
  if (it == symbol_table.end())
  {
    throw IncorrectUsageException("Symbol named " + name + " does not exist");
  }
  return it->second;
}

Term Yices2TermBuilder::make_param(const std::string name,
                                   const Sort & sort) const
{
  std::shared_ptr<Yices2Sort> ysort = backend::pointer_cast<Yices2Sort>(sort);
  // a variable, not an uninterpreted term: this is the one a quantifier can
  // bind, and the only one yices_forall and yices_lambda accept
  term_t y_term = yices_new_variable(ysort->get_ytype());
  yices_set_term_name(y_term, name.c_str());
  return std::make_shared<Yices2Term>(y_term);
}

Term Yices2TermBuilder::make_term(Op op, const TermVec & terms) const
{
  std::size_t size = terms.size();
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

Term Yices2TermBuilder::substitute(
    const Term term, const UnorderedTermMap & substitution_map) const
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

  term_t res =
      yices_subst_term(backend::narrow<std::uint32_t>(
                           to_subst.size(), "a number of substitutions"),
                       to_subst.data(),
                       values.data(),
                       yterm->term);

  return checked_term(res);
}

void Yices2TermBuilder::reset_terms() { symbol_table.clear(); }

}  // namespace smt
