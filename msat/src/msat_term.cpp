/*!
 * \file msat_term.cpp
 * \brief MathSAT implementation of AbsTerm
 * \author Makai Mann
 * \date 2019
 * \copyright See the LICENSE file in the top-level source directory.
 */
#include "smt-switch/msat_term.h"

#include <gmp.h>

#include <cstddef>
#include <cstdint>
#include <functional>
#include <string>
#include <vector>

#include "smt-switch/exceptions.h"
#include "smt-switch/hash_utils.h"
#include "smt-switch/msat_env.h"
#include "smt-switch/msat_sort.h"
#include "smt-switch/numeral_utils.h"
#include "smt-switch/ops.h"
#include "smt-switch/sort.h"
#include "smt-switch/text_utils.h"

namespace smt {

namespace {

/** The name MathSAT gives a declaration
 *  @throws SolverException if MathSAT cannot give it
 */
std::string decl_name(msat_decl d)
{
  char * name = msat_decl_get_name(d);
  if (!name)
  {
    throw SolverException("MathSAT failed to give a declaration's name");
  }
  std::string res(name);
  msat_free(name);
  return res;
}

// MathSAT's congruence t1 = t2 mod n, i.e. n divides t1 - t2, is smt-switch's
// (_ divisible n) with the one child t1 - t2. t2 can't be dropped: MathSAT
// moves the constant part into t2, e.g. x + 1 = 0 mod 3 is stored as
// x = -1 mod 3.
bool is_congruence(msat_env e, msat_term t)
{
  return msat_decl_get_tag(e, msat_term_get_decl(t)) == MSAT_TAG_INT_MOD_CONGR;
}

/** The modulus n of a congruence t1 = t2 mod n
 *  @throws NotImplementedException if n does not fit in an op index
 */
std::uint64_t congruence_modulus(const MsatEnv & env, msat_term t)
{
  mpz_t modulus;
  mpz_init(modulus);
  if (!msat_term_is_int_modular_congruence(env.get(), t, modulus))
  {
    mpz_clear(modulus);
    throw SolverException(
        "MathSAT tagged a term as a congruence but gave no modulus for it");
  }
  bool fits = mpz_fits_ulong_p(modulus);
  std::uint64_t res = fits ? mpz_get_ui(modulus) : 0;
  mpz_clear(modulus);
  if (!fits)
  {
    std::string msg("The modulus of the MathSAT term ");
    msg += env.to_smtlib2_term(t);
    msg += " does not fit in an op index";
    throw NotImplementedException(msg);
  }
  return res;
}

/** Returns the value of a MathSAT arithmetic number term as n or n/d in
 *  decimal, as GMP writes it, or throws if the term is not a number.
 */
std::string number_to_text(const MsatEnv & env, msat_term term, bool is_uf)
{
  if (is_uf)
  {
    throw IncorrectUsageException(
        "Can't convert a function symbol to an integer");
  }
  if (!msat_term_is_number(env.get(), term))
  {
    throw IncorrectUsageException("Can't convert " + env.to_smtlib2_term(term)
                                  + " to an integer: it is not a number");
  }
  mpq_t value;
  mpq_init(value);
  msat_term_to_number(env.get(), term, value);
  // room for both parts, a sign, the slash and the terminator, as
  // mpq_get_str documents
  std::string text(mpz_sizeinbase(mpq_numref(value), 10)
                       + mpz_sizeinbase(mpq_denref(value), 10) + 3,
                   '\0');
  mpq_get_str(&text[0], 10, value);
  mpq_clear(value);
  text.resize(text.find('\0'));
  return text;
}

}  // namespace

// MsatTerm implementation

MsatTerm::MsatTerm(const std::shared_ptr<MsatEnv> & e, msat_term t)
    : env(e), term(t)
{
}

MsatTerm::MsatTerm(const std::shared_ptr<MsatEnv> & e, msat_decl d)
    : env(e), decl(d), is_uf(true)
{
}

std::size_t MsatTerm::hash() const
{
  // MathSAT numbers terms per environment, so mix in the environment, as
  // compare checks it
  std::size_t h = std::hash<MsatEnv *>{}(env.get());
  backend::hash_combine(h, get_id());
  return h;
}

std::size_t MsatTerm::get_id() const
{
  if (!is_uf)
  {
    return msat_term_id(term);
  }
  else
  {
    return msat_decl_id(decl);
  }
}

bool MsatTerm::compare(const Term & absterm) const
{
  std::shared_ptr<MsatTerm> mterm =
      std::dynamic_pointer_cast<MsatTerm>(absterm);
  if (!mterm || env != mterm->env)
  {
    // ids are unique only within one environment
    return false;
  }
  if (is_uf ^ mterm->is_uf)
  {
    // can't be equal if one is a uf and the other is not
    return false;
  }
  else if (!is_uf)
  {
    return (msat_term_id(term) == msat_term_id(mterm->term));
  }
  else
  {
    return (msat_decl_id(decl) == msat_decl_id(mterm->decl));
  }
}

Op MsatTerm::get_op() const
{
  if (is_uf)
  {
    // uninterpreted function has no op
    return Op();
  }
  else if (msat_term_is_and(env->get(), term))
  {
    return Op(Op::And);
  }
  else if (msat_term_is_or(env->get(), term))
  {
    return Op(Op::Or);
  }
  else if (msat_term_is_not(env->get(), term))
  {
    return Op(Op::Not);
  }
  else if (msat_term_is_iff(env->get(), term))
  {
    return Op(Op::Equal);
  }
  else if (msat_term_is_term_ite(env->get(), term))
  {
    return Op(Op::Ite);
  }
  else if (msat_term_is_constant(env->get(), term))
  {
    return Op();
  }
  else if (msat_term_is_uf(env->get(), term))
  {
    return Op(Op::Apply);
  }
  else if (msat_term_is_equal(env->get(), term))
  {
    return Op(Op::Equal);
  }
  else if (msat_term_is_leq(env->get(), term))
  {
    return Op(Op::Le);
  }
  else if (msat_term_is_plus(env->get(), term))
  {
    return Op(Op::Plus);
  }
  else if (msat_term_is_times(env->get(), term))
  {
    return Op(Op::Mult);
  }
  else if (msat_term_is_divide(env->get(), term))
  {
    return Op(Op::Div);
  }
  else if (msat_term_is_array_read(env->get(), term))
  {
    return Op(Op::Select);
  }
  else if (msat_term_is_array_write(env->get(), term))
  {
    return Op(Op::Store);
  }
  else if (msat_term_is_array_const(env->get(), term))
  {
    // constant array is a value (has a null operator)
    return Op();
  }
  else if (msat_term_is_bv_concat(env->get(), term))
  {
    return Op(Op::Concat);
  }
  else if (msat_term_is_bv_or(env->get(), term))
  {
    return Op(Op::BVOr);
  }
  else if (msat_term_is_bv_xor(env->get(), term))
  {
    return Op(Op::BVXor);
  }
  else if (msat_term_is_bv_and(env->get(), term))
  {
    return Op(Op::BVAnd);
  }
  else if (msat_term_is_bv_not(env->get(), term))
  {
    return Op(Op::BVNot);
  }
  else if (msat_term_is_bv_plus(env->get(), term))
  {
    return Op(Op::BVAdd);
  }
  else if (msat_term_is_bv_minus(env->get(), term))
  {
    return Op(Op::BVSub);
  }
  else if (msat_term_is_bv_times(env->get(), term))
  {
    return Op(Op::BVMul);
  }
  else if (msat_term_is_bv_neg(env->get(), term))
  {
    return Op(Op::BVNeg);
  }
  else if (msat_term_is_bv_udiv(env->get(), term))
  {
    return Op(Op::BVUdiv);
  }
  else if (msat_term_is_bv_urem(env->get(), term))
  {
    return Op(Op::BVUrem);
  }
  else if (msat_term_is_bv_sdiv(env->get(), term))
  {
    return Op(Op::BVSdiv);
  }
  else if (msat_term_is_bv_srem(env->get(), term))
  {
    return Op(Op::BVSrem);
  }
  else if (msat_term_is_bv_ult(env->get(), term))
  {
    return Op(Op::BVUlt);
  }
  else if (msat_term_is_bv_uleq(env->get(), term))
  {
    return Op(Op::BVUle);
  }
  else if (msat_term_is_bv_slt(env->get(), term))
  {
    return Op(Op::BVSlt);
  }
  else if (msat_term_is_bv_sleq(env->get(), term))
  {
    return Op(Op::BVSle);
  }
  else if (msat_term_is_bv_lshl(env->get(), term))
  {
    return Op(Op::BVShl);
  }
  else if (msat_term_is_bv_lshr(env->get(), term))
  {
    return Op(Op::BVLshr);
  }
  else if (msat_term_is_bv_ashr(env->get(), term))
  {
    return Op(Op::BVAshr);
  }
  else if (msat_term_is_bv_comp(env->get(), term))
  {
    return Op(Op::BVComp);
  }
  else if (is_symbol() || is_value())
  {
    return Op();
  }
  else if (msat_term_is_floor(env->get(), term))
  {
    return Op(Op::To_Int);
  }
  else if (is_congruence(env->get(), term))
  {
    return Op(Op::Divisible, congruence_modulus(*env, term));
  }
  else if (msat_term_is_int_from_ubv(env->get(), term))
  {
    return Op(Op::UBV_To_Int);
  }
  else if (msat_term_is_int_from_sbv(env->get(), term))
  {
    return Op(Op::SBV_To_Int);
  }
  else if (msat_term_is_int_to_bv(env->get(), term))
  {
    return Op(Op::Int_To_BV, get_sort()->get_width());
  }
  else
  {
    std::size_t idx0;
    std::size_t idx1;
    if (msat_term_is_bv_extract(env->get(), term, &idx0, &idx1))
    {
      return Op(Op::Extract, idx0, idx1);
    }
    else if (msat_term_is_bv_zext(env->get(), term, &idx0))
    {
      return Op(Op::Zero_Extend, idx0);
    }
    else if (msat_term_is_bv_sext(env->get(), term, &idx0))
    {
      return Op(Op::Sign_Extend, idx0);
    }
    else if (msat_term_is_bv_rol(env->get(), term, &idx0))
    {
      return Op(Op::Rotate_Left, idx0);
    }
    else if (msat_term_is_bv_ror(env->get(), term, &idx0))
    {
      return Op(Op::Rotate_Right, idx0);
    }
    else
    {
      std::string msg("smt-switch has no operator for the MathSAT term ");
      msg += env->to_smtlib2_term(term);
      throw NotImplementedException(msg);
    }
  }
}

Sort MsatTerm::get_sort() const
{
  if (!is_uf)
  {
    return std::make_shared<MsatSort>(env, msat_term_get_type(term));
  }
  else
  {
    // need to reconstruct the function type
    std::vector<msat_type> param_types;
    std::size_t arity = msat_decl_get_arity(decl);
    param_types.reserve(arity);
    for (std::size_t i = 0; i < arity; i++)
    {
      param_types.push_back(msat_decl_get_arg_type(decl, i));
    }

    if (!param_types.size())
    {
      throw SolverException(
          "Expecting a nonzero arity for an uninterpreted function");
    }

    msat_type funtype = msat_get_function_type(env->get(),
                                               param_types.data(),
                                               param_types.size(),
                                               msat_decl_get_return_type(decl));

    return std::make_shared<MsatSort>(env, funtype);
  }
}

bool MsatTerm::is_symbol() const
{
  // functions are currently considered symbols
  if (is_uf)
  {
    return true;
  }

  // a symbolic constant is a term with no children and no built-in
  // interpretation
  return ((msat_term_arity(term) == 0)
          && (msat_decl_get_tag(env->get(), msat_term_get_decl(term))
              == MSAT_TAG_UNKNOWN)
          && !is_value());
}

bool MsatTerm::is_param() const
{
  // a function term holds only its declaration, not a term to ask about
  return !is_uf && msat_term_is_variable(env->get(), term);
}

bool MsatTerm::is_symbolic_const() const
{
  // functions and parameters are not constants
  if (is_uf || is_param())
  {
    return false;
  }

  return is_symbol();
}

bool MsatTerm::is_value() const
{
  if (is_uf)
  {
    return false;
  }

  if (msat_term_is_number(env->get(), term)
      || msat_term_is_true(env->get(), term)
      || msat_term_is_false(env->get(), term)
      || msat_term_is_array_const(env->get(), term))
  {
    return true;
  }

  if (msat_term_is_array_write(env->get(), term))
  {
    // SMT-LIB's ArraysEx makes a store of a value into an array value a value
    for (const Term & c : *this)
    {
      if (!c->is_value())
      {
        return false;
      }
    }
    return true;
  }

  // an abstract value, which an uninterpreted sort has, is a constant whose
  // name starts with @, as SMT-LIB reserves for them
  if (!msat_term_is_constant(env->get(), term))
  {
    return false;
  }
  std::string name = decl_name(msat_term_get_decl(term));
  return name[0] == '@';
}

std::string MsatTerm::to_string() const
{
  if (is_uf)
  {
    if (MSAT_ERROR_DECL(decl))
    {
      throw IncorrectUsageException("Can't print a MathSAT error declaration");
    }
    return smtlib::quote_symbol(get_symbol_name());
  }
  else
  {
    if (MSAT_ERROR_TERM(term))
    {
      throw IncorrectUsageException("Can't print a MathSAT error term");
    }
    return env->to_smtlib2_term(term);
  }
}

std::string MsatTerm::get_constructor_name() const
{
  throw IncorrectUsageException(
      "Only a constructor or a tester has a constructor name");
}

std::string MsatTerm::get_param_name() const
{
  if (!is_param())
  {
    throw IncorrectUsageException("Only a param has a param name");
  }
  // MathSAT names a variable with a quote before the name it was made with
  return decl_name(msat_term_get_decl(term)).substr(1);
}

std::string MsatTerm::get_selector_name() const
{
  throw IncorrectUsageException("Only a selector has a selector name");
}

std::string MsatTerm::get_symbol_name() const
{
  // A function has a declaration but no term, which is_param would read.
  if (!is_uf && (!is_symbol() || is_param()))
  {
    throw IncorrectUsageException(
        "Only a symbol that is not a param has a symbol name");
  }
  return decl_name(is_uf ? decl : msat_term_get_decl(term));
}

std::uint64_t MsatTerm::to_int() const
{
  if (!is_uf && msat_is_bv_type(env->get(), msat_term_get_type(term), nullptr))
  {
    return bits_to_uint64(to_bits());
  }
  return smtlib::int_to_uint64(number_to_text(*env, term, is_uf));
}

std::int64_t MsatTerm::to_signed_int() const
{
  if (!is_uf && msat_is_bv_type(env->get(), msat_term_get_type(term), nullptr))
  {
    return bits_to_int64(to_bits());
  }
  return smtlib::int_to_int64(number_to_text(*env, term, is_uf));
}

std::string MsatTerm::to_bits() const
{
  std::size_t width = 0;
  if (is_uf || !msat_is_bv_type(env->get(), msat_term_get_type(term), &width)
      || !msat_term_is_number(env->get(), term))
  {
    throw IncorrectUsageException(
        "Can't get a bitstring from a term that is not a bit-vector value");
  }
  mpq_t value;
  mpq_init(value);
  msat_term_to_number(env->get(), term, value);
  std::string bits(width, '0');
  for (std::size_t i = 0; i < width; ++i)
  {
    if (mpz_tstbit(mpq_numref(value), i))
    {
      bits[width - 1 - i] = '1';
    }
  }
  mpq_clear(value);
  return bits;
}

bool MsatTerm::to_bool() const
{
  if (!is_uf)
  {
    if (msat_term_is_true(env->get(), term))
    {
      return true;
    }
    if (msat_term_is_false(env->get(), term))
    {
      return false;
    }
  }
  throw IncorrectUsageException("Can't convert " + to_string()
                                + " to a Boolean: it is not a Boolean value");
}

// The children smt-switch lists, with the function first in an application.
// A function symbol has no term, and so no children.
std::size_t MsatTerm::get_num_children() const
{
  if (MSAT_ERROR_TERM(term))
  {
    return 0;
  }
  if (is_congruence(env->get(), term))
  {
    // the one child t1 - t2
    return 1;
  }
  std::size_t arity = msat_term_arity(term);
  return msat_term_is_uf(env->get(), term) ? arity + 1 : arity;
}

Term MsatTerm::get_child(std::size_t i) const
{
  if (is_congruence(env->get(), term))
  {
    return std::make_shared<MsatTerm>(
        env,
        msat_make_plus(env->get(),
                       msat_term_get_arg(term, 0),
                       msat_make_times(env->get(),
                                       msat_make_number(env->get(), "-1"),
                                       msat_term_get_arg(term, 1))));
  }
  else if (!i && msat_term_is_uf(env->get(), term))
  {
    return std::make_shared<MsatTerm>(env, msat_term_get_decl(term));
  }
  else
  {
    std::size_t actual_idx = i;
    if (msat_term_is_uf(env->get(), term))
    {
      actual_idx--;
    }

    return std::make_shared<MsatTerm>(env, msat_term_get_arg(term, actual_idx));
  }
}

msat_term MsatTerm::get_msat_term() const
{
  if (is_uf)
  {
    throw IncorrectUsageException("Can't get the msat_term of a function");
  }
  return term;
}

msat_decl MsatTerm::get_msat_decl() const
{
  if (!is_uf)
  {
    throw IncorrectUsageException(
        "Can't get the msat_decl of a term that is not a function");
  }
  return decl;
}

// end MsatTerm implementation

}  // namespace smt
