/*!
 * \file yices2_term.cpp
 * \brief Yices2 implementation of AbsTerm
 * \author Amalee Wilson
 * \author Áron Ricardo Perez-Lopez
 * \date 2020
 * \copyright See the LICENSE file in the top-level source directory.
 */
#include "smt-switch/yices2_term.h"

#include <gmp.h>
#include <yices.h>

#include <cstdint>
#include <memory>
#include <string>
#include <vector>

#include "smt-switch/exceptions.h"
#include "smt-switch/numeral_utils.h"
#include "smt-switch/ops.h"
#include "smt-switch/solver_utils.h"
#include "smt-switch/sort.h"
#include "smt-switch/text_utils.h"
#include "smt-switch/yices2_instance_ref.h"
#include "smt-switch/yices2_sort.h"

namespace smt {

namespace {

/** The number of children Yices gives term
 *  @throws SolverException if Yices reports an error
 */
std::uint32_t num_children(term_t term)
{
  std::int32_t n = yices_term_num_children(term);
  if (n < 0)
  {
    Yices2InstanceRef::throw_error();
  }
  return static_cast<std::uint32_t>(n);
}

/** Returns a term as Yices prints it, in its own language and on one line,
 *  e.g. -5 or 1/2 for a constant
 */
std::string yices2_to_string(term_t term)
{
  char * text = yices_term_to_string(term, UINT32_MAX, 1, 0);
  if (!text)
  {
    Yices2InstanceRef::throw_error();
  }
  std::string res(text);
  yices_free_string(text);
  return res;
}

/** Returns the value of an arithmetic constant as GMP writes it, n or n/d
 *  in decimal
 */
std::string rational_const_text(term_t term)
{
  mpq_t value;
  mpq_init(value);
  yices_rational_const_value(term, value);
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

/* Yices has no extract constructor. It stores (_ extract high low) as an
 * array of the individual bits, so a BV_ARRAY whose children are the
 * consecutive bits of one bitvector, lowest first, is an extract of it.
 * Returns that bitvector and fills in low and high, or NULL_TERM when the
 * array is some other shape, a concatenation for instance.
 */
term_t extract_argument(term_t term, std::uint32_t & low, std::uint32_t & high)
{
  std::int32_t num_bits = yices_term_num_children(term);
  if (num_bits < 1)
  {
    return NULL_TERM;
  }

  term_t argument = NULL_TERM;
  for (std::int32_t i = 0; i < num_bits; i++)
  {
    term_t bit = yices_term_child(term, i);
    if (bit == NULL_TERM || yices_term_constructor(bit) != YICES_BIT_TERM)
    {
      return NULL_TERM;
    }
    std::int32_t index = yices_proj_index(bit);
    term_t bit_argument = yices_proj_arg(bit);
    if (index < 0 || bit_argument == NULL_TERM)
    {
      return NULL_TERM;
    }
    if (i == 0)
    {
      argument = bit_argument;
      low = static_cast<std::uint32_t>(index);
    }
    else if (bit_argument != argument
             || static_cast<std::uint32_t>(index)
                    != low + static_cast<std::uint32_t>(i))
    {
      // a different bitvector, or a gap: not one contiguous extract
      return NULL_TERM;
    }
  }
  high = low + static_cast<std::uint32_t>(num_bits) - 1;
  return argument;
}

/* A term no smt-switch op describes cannot be reported as one: a null op
 * would say the term is a leaf, which whoever rebuilds it from its children
 * would believe.
 */
[[noreturn]] void no_smt_switch_op(term_t term)
{
  throw NotImplementedException("smt-switch has no op for the Yices2 term "
                                + yices2_to_string(term));
}

/* (divides n t) is (_ divisible n) applied to t, where n is a positive integer
 * that fits in an op index
 */
Op divisible_op(term_t term)
{
  mpq_t divisor;
  mpq_init(divisor);
  yices_rational_const_value(yices_term_child(term, 0), divisor);
  const bool is_index = mpz_cmp_ui(mpq_denref(divisor), 1) == 0
                        && mpq_sgn(divisor) > 0
                        && mpz_fits_ulong_p(mpq_numref(divisor));
  const std::uint64_t n = is_index ? mpz_get_ui(mpq_numref(divisor)) : 0;
  mpq_clear(divisor);
  if (!is_index)
  {
    no_smt_switch_op(term);
  }
  return Op(Op::Divisible, n);
}

/** Returns the bits of a bit-vector constant, most significant first */
std::string bv_constant_to_bits(term_t term)
{
  const std::uint32_t width = yices_term_bitsize(term);
  // yices gives the bits least significant first
  std::vector<std::int32_t> bits(width);
  yices_bv_const_value(term, bits.data());
  std::string res;
  for (std::uint32_t i = width; i > 0; --i)
  {
    res += bits[i - 1] ? '1' : '0';
  }
  return res;
}

}  // namespace

// Yices2Term implementation

Yices2Term::Yices2Term(term_t t) : term(t) {}

std::size_t Yices2Term::hash() const
{
  // term_t is a unique id for the term.
  return static_cast<std::size_t>(term);
}

std::size_t Yices2Term::get_id() const
{
  return static_cast<std::size_t>(term);
}

bool Yices2Term::compare(const Term & absterm) const
{
  std::shared_ptr<Yices2Term> yterm =
      std::dynamic_pointer_cast<Yices2Term>(absterm);
  return yterm && term == yterm->term;
}

Op Yices2Term::get_op() const
{
  term_constructor_t tc = yices_term_constructor(term);
  switch (tc)
  {
    // composite terms
    case YICES_ITE_TERM: return Op(Op::Ite);
    case YICES_APP_TERM:
      // Yices applies an array the way it applies a function
      if (!Yices2InstanceRef::is_function(yices_term_child(term, 0)))
      {
        return Op(Op::Select);
      }
      return Op(Op::Apply);

    case YICES_EQ_TERM: return Op(Op::Equal);
    case YICES_DISTINCT_TERM: return Op(Op::Distinct);
    case YICES_NOT_TERM: return Op(Op::Not);
    case YICES_OR_TERM: return Op(Op::Or);
    case YICES_XOR_TERM: return Op(Op::Xor);
    case YICES_BV_DIV: return Op(Op::BVUdiv);
    case YICES_BV_REM: return Op(Op::BVUrem);
    case YICES_BV_SDIV: return Op(Op::BVSdiv);
    case YICES_BV_SREM: return Op(Op::BVSrem);
    case YICES_BV_SMOD: return Op(Op::BVSmod);
    case YICES_BV_SHL: return Op(Op::BVShl);
    case YICES_BV_LSHR: return Op(Op::BVLshr);
    case YICES_BV_ASHR: return Op(Op::BVAshr);
    case YICES_BV_GE_ATOM: return Op(Op::BVUge);
    case YICES_BV_SGE_ATOM: return Op(Op::BVSge);
    case YICES_ARITH_GE_ATOM: return Op(Op::Ge);
    case YICES_ABS: return Op(Op::Abs);
    case YICES_RDIV: return Op(Op::Div);
    case YICES_IDIV: return Op(Op::IntDiv);
    case YICES_IMOD: return Op(Op::Mod);
    // // sums
    // a single bit-vector monomial, (bv-mul c x), is still a sum, and reads
    // as BVMul over the coefficient and the term, as the arithmetic one does
    case YICES_BV_SUM:
      return num_children(term) == 1 ? Op(Op::BVMul) : Op(Op::BVAdd);
    case YICES_ARITH_FF_SUM: no_smt_switch_op(term);
    case YICES_ARITH_SUM:
      /* Arithmetic sums are represented as polynomials,
       * and something like (+ a (-b)) is actually
       * (+ a (* -1 b)), but the individual component
       * (* -1 b) is still of type YICES_ARITH_SUM. To transfer this
       * term, you need to construct the multiply.
       */
      return num_children(term) == 1 ? Op(Op::Mult) : Op(Op::Plus);
    // products
    // a bit-vector power, which no op gives, reads as BVMul over the base
    // and the rest of the power
    case YICES_POWER_PRODUCT:
      if (yices_term_is_bitvector(term))
      {
        return Op(Op::BVMul);
      }
      return num_children(term) == 1 ? Op(Op::Pow) : Op(Op::Mult);
    case YICES_UPDATE_TERM: return Op(Op::Store);
    case YICES_TUPLE_TERM: no_smt_switch_op(term);
    case YICES_FORALL_TERM: no_smt_switch_op(term);
    case YICES_LAMBDA_TERM: return Op();
    case YICES_BV_ARRAY: {
      std::uint32_t low = 0;
      std::uint32_t high = 0;
      if (extract_argument(term, low, high) != NULL_TERM)
      {
        return Op(Op::Extract, high, low);
      }
      // an array of Booleans otherwise, read as a concatenation of the
      // width-one vectors the iterator makes of them, split so that the two
      // children Concat takes are the top bit and the rest. One bit on its
      // own is the Ite that widens it.
      return num_children(term) == 1 ? Op(Op::Ite) : Op(Op::Concat);
    }
    case YICES_ARITH_ROOT_ATOM: no_smt_switch_op(term);
    case YICES_CEIL: no_smt_switch_op(term);
    case YICES_FLOOR: return Op(Op::To_Int);
    case YICES_IS_INT_ATOM: return Op(Op::Is_Int);
    case YICES_DIVIDES_ATOM: return divisible_op(term);
    // projections
    case YICES_SELECT_TERM: no_smt_switch_op(term);
    // a bit select is a Boolean, which no op gives for a bit-vector, so
    // it reads as that bit compared against one
    case YICES_BIT_TERM: return Op(Op::Equal);
    // atomic terms
    case YICES_BOOL_CONSTANT: return Op();
    case YICES_ARITH_CONSTANT: return Op();
    case YICES_ARITH_FF_CONSTANT: no_smt_switch_op(term);
    case YICES_BV_CONSTANT: return Op();
    case YICES_SCALAR_CONSTANT: return Op();
    case YICES_VARIABLE: return Op();
    case YICES_UNINTERPRETED_TERM: return Op();
    // reported for a term that is not valid, which this one is
    case YICES_CONSTRUCTOR_ERROR: Yices2InstanceRef::throw_error();
  }
  throw InternalException(
      "smt-switch has no operator for the Yices2 term constructor "
      + std::to_string(static_cast<int>(tc)));
}

Sort Yices2Term::get_sort() const
{
  return Sort(new Yices2Sort(yices_type_of_term(term),
                             Yices2InstanceRef::is_function(term)));
}

bool Yices2Term::is_symbol() const
{
  // A declared function is an uninterpreted term with no children too, so
  // the test below covers it.
  // A parameter is a symbol too, though not a symbolic constant.
  term_constructor_t tc = yices_term_constructor(term);
  return ((tc == YICES_UNINTERPRETED_TERM && num_children(term) == 0)
          || tc == YICES_VARIABLE);
}

bool Yices2Term::is_param() const
{
  return yices_term_constructor(term) == YICES_VARIABLE;
}

bool Yices2Term::is_symbolic_const() const
{
  // functions and parameters are not constants
  if (Yices2InstanceRef::is_function(term) || is_param())
  {
    return false;
  }

  return is_symbol();
}

bool Yices2Term::is_value() const
{
  term_constructor_t tc = yices_term_constructor(term);

  if (tc == YICES_UPDATE_TERM)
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

  // a lambda is how make_term writes a constant array, which is a value
  return (tc == YICES_BOOL_CONSTANT || tc == YICES_ARITH_CONSTANT
          || tc == YICES_BV_CONSTANT || tc == YICES_SCALAR_CONSTANT
          || tc == YICES_LAMBDA_TERM);
}

std::string Yices2Term::get_constructor_name() const
{
  throw IncorrectUsageException(
      "Only a constructor or a tester has a constructor name");
}

std::string Yices2Term::get_param_name() const
{
  if (!is_param())
  {
    throw IncorrectUsageException("Only a param has a param name");
  }
  return yices_get_term_name(term);
}

std::string Yices2Term::get_selector_name() const
{
  throw IncorrectUsageException("Only a selector has a selector name");
}

std::string Yices2Term::get_symbol_name() const
{
  if (!is_symbol() || is_param())
  {
    throw IncorrectUsageException(
        "Only a symbol that is not a param has a symbol name");
  }
  return yices_get_term_name(term);
}

std::uint64_t Yices2Term::to_int() const
{
  term_constructor_t tc = yices_term_constructor(term);
  if (tc == YICES_BV_CONSTANT)
  {
    return bits_to_uint64(to_bits());
  }
  else if (tc == YICES_ARITH_CONSTANT)
  {
    return smtlib::int_to_uint64(rational_const_text(term));
  }
  throw IncorrectUsageException(
      "Can't convert a term that is not a bit-vector or arithmetic constant "
      "to an integer");
}

std::int64_t Yices2Term::to_signed_int() const
{
  term_constructor_t tc = yices_term_constructor(term);
  if (tc == YICES_BV_CONSTANT)
  {
    return bits_to_int64(to_bits());
  }
  else if (tc == YICES_ARITH_CONSTANT)
  {
    return smtlib::int_to_int64(rational_const_text(term));
  }
  throw IncorrectUsageException(
      "Can't convert a term that is not a bit-vector or arithmetic constant "
      "to an integer");
}

std::string Yices2Term::to_bits() const
{
  if (yices_term_constructor(term) != YICES_BV_CONSTANT)
  {
    throw IncorrectUsageException(
        "Can't get a bitstring from a term that is not a bit-vector constant");
  }
  return bv_constant_to_bits(term);
}

bool Yices2Term::to_bool() const
{
  std::int32_t value;
  if (yices_term_constructor(term) != YICES_BOOL_CONSTANT
      || yices_bool_const_value(term, &value) != 0)
  {
    throw IncorrectUsageException("Can't convert " + to_string()
                                  + " to a Boolean: it is not a Boolean value");
  }
  return value != 0;
}

/* How many children smt-switch sees, which has to agree with get_op().
 * Yices keeps a sum or a product as a polynomial, so each component becomes
 * one synthesised child. A one-component sum or power product is the
 * exception: get_op() reads a sum as Mult or BVMul, whose children are the
 * coefficient and the term, an arithmetic product as Pow, whose children are
 * the base and the exponent, and a bit-vector product as BVMul, whose
 * children are the base and the power one lower.
 */
std::size_t Yices2Term::get_num_children() const
{
  std::uint32_t yices_children = num_children(term);
  if (yices_children == 0)
  {
    // atoms, and anything Yices does not consider composite, have none
    return 0;
  }
  term_constructor_t tc = yices_term_constructor(term);
  if (tc == YICES_LAMBDA_TERM)
  {
    // the base value, Yices keeping the bound variable alongside it
    return 1;
  }
  if (tc == YICES_DIVIDES_ATOM)
  {
    // the dividend, as get_op reads the divisor as the index
    return 1;
  }
  if (tc == YICES_BIT_TERM)
  {
    // the Equal reading: the width-one extract, and the one it meets
    return 2;
  }
  if (yices_term_is_projection(term))
  {
    // a projection reports one child, reachable only through proj_arg
    return 1;
  }
  std::uint32_t low = 0;
  std::uint32_t high = 0;
  if (tc == YICES_BV_ARRAY)
  {
    if (extract_argument(term, low, high) != NULL_TERM)
    {
      // get_op reads this as Extract, whose one child is the bitvector
      return 1;
    }
    // the Ite reading for one bit, and otherwise the two Concat takes
    return yices_children == 1 ? 3 : 2;
  }
  if (yices_children == 1
      && (yices_term_is_sum(term) || yices_term_is_bvsum(term)
          || yices_term_is_product(term)))
  {
    return 2;
  }
  return yices_children;
}

Term Yices2Term::get_child(std::size_t i) const
{
  // the index as Yices takes a child index
  const std::int32_t pos = backend::narrow<std::int32_t>(i, "a child position");
  term_t ret_term;

  if (yices_term_is_bvsum(term))
  {
    // each component is a bitvector coefficient times a term, and a constant
    // summand has no term at all: then the coefficient is the value
    std::uint32_t width = yices_term_bitsize(term);
    std::vector<std::int32_t> coeff(width);
    term_t component;
    // the BVMul reading has the one component's coefficient and term as its
    // children; rebuilding the product would give back this very term
    bool one_component = num_children(term) == 1;
    if (yices_bvsum_component(
            term, one_component ? 0 : pos, coeff.data(), &component)
        < 0)
    {
      Yices2InstanceRef::throw_error();
    }
    term_t y_coeff = yices_bvconst_from_array(width, coeff.data());
    if (one_component)
    {
      ret_term = pos == 0 ? y_coeff : component;
    }
    else
    {
      ret_term =
          component == NULL_TERM ? y_coeff : yices_bvmul(y_coeff, component);
    }
  }
  else if (yices_term_is_sum(term))
  {
    mpq_t coeff;
    mpq_init(coeff);
    term_t component;
    if (num_children(term) == 1)
    {
      // the Mult reading: the coefficient, then the term it multiplies
      if (yices_sum_component(term, 0, coeff, &component) < 0)
      {
        mpq_clear(coeff);
        Yices2InstanceRef::throw_error();
      }
      ret_term = pos == 0 ? yices_mpq(coeff) : component;
    }
    else
    {
      if (yices_sum_component(term, pos, coeff, &component) < 0)
      {
        mpq_clear(coeff);
        Yices2InstanceRef::throw_error();
      }
      ret_term = component == NULL_TERM
                     ? yices_mpq(coeff)
                     : yices_mul(yices_mpq(coeff), component);
    }
    mpq_clear(coeff);
  }
  else if (yices_term_is_product(term))
  {
    term_t component;
    std::uint32_t exponent;
    bool one_component = num_children(term) == 1;
    if (yices_product_component(
            term, one_component ? 0 : pos, &component, &exponent)
        < 0)
    {
      Yices2InstanceRef::throw_error();
    }
    bool is_bv = yices_term_is_bitvector(term);
    if (one_component && is_bv)
    {
      // the BVMul reading: the base, then the power one lower
      ret_term = pos == 0 || exponent == 2
                     ? component
                     : yices_bvpower(component, exponent - 1);
    }
    else if (one_component)
    {
      // the Pow reading: the base, then the exponent
      ret_term = pos == 0 ? component : yices_int64(exponent);
    }
    else if (exponent == 1)
    {
      // yices_power rejects an uninterpreted term, so an exponent of one is
      // the component itself rather than a power of it
      ret_term = component;
    }
    else
    {
      ret_term = is_bv ? yices_bvpower(component, exponent)
                       : yices_power(component, exponent);
    }
  }
  else if (yices_term_constructor(term) == YICES_LAMBDA_TERM)
  {
    // the body, after the bound variable Yices lists first
    ret_term = yices_term_child(term, 1);
  }
  else if (yices_term_constructor(term) == YICES_DIVIDES_ATOM)
  {
    // the dividend, after the divisor that get_op reads as the index
    ret_term = yices_term_child(term, 1);
  }
  else if (yices_term_constructor(term) == YICES_BIT_TERM)
  {
    // the Equal reading: ((_ extract i i) x) and then #b1
    std::uint32_t index = backend::from_solver<std::uint32_t>(
        yices_proj_index(term), "a bit index");
    ret_term = pos == 0 ? yices_bvextract(yices_proj_arg(term), index, index)
                        : yices_bvconst_one(1);
  }
  else if (yices_term_is_projection(term))
  {
    // yices_term_child rejects a projection
    ret_term = yices_proj_arg(term);
  }
  else if (yices_term_constructor(term) == YICES_BV_ARRAY)
  {
    std::uint32_t low = 0;
    std::uint32_t high = 0;
    term_t argument = extract_argument(term, low, high);
    std::uint32_t num_bits = num_children(term);
    if (num_bits == 0)
    {
      throw SolverException("Yices2 gave a bit-vector array with no bits");
    }
    if (argument != NULL_TERM)
    {
      ret_term = argument;
    }
    else if (num_bits == 1)
    {
      // the Ite reading: the Boolean, then the one and the zero it picks
      ret_term = pos == 0   ? yices_term_child(term, 0)
                 : pos == 1 ? yices_bvconst_one(1)
                            : yices_bvconst_zero(1);
    }
    else
    {
      // the Concat reading. Yices keeps the least significant bit first, so
      // the high child is the last one, and the low child is everything
      // below it, itself an array that is read the same way.
      std::vector<term_t> bits(num_bits);
      for (std::uint32_t bit = 0; bit < num_bits; bit++)
      {
        bits[bit] = yices_term_child(term, static_cast<std::int32_t>(bit));
      }
      ret_term = pos == 0 ? yices_bvarray(1, &bits[num_bits - 1])
                          : yices_bvarray(num_bits - 1, bits.data());
    }
  }
  else
  {
    ret_term = yices_term_child(term, pos);
  }

  if (ret_term == NULL_TERM)
  {
    Yices2InstanceRef::throw_error();
  }
  return std::make_shared<Yices2Term>(ret_term);
}

std::string Yices2Term::print_value_as(SortKind /* sk */) const
{
  if (!is_value())
  {
    throw IncorrectUsageException(
        "Can't use print_value_as on a term that is not a value");
  }
  return to_string();
}

std::string Yices2Term::to_string() const
{
  term_constructor_t tc = yices_term_constructor(term);
  if (tc == YICES_ARITH_CONSTANT)
  {
    // Yices prints a number as -5 or -1/2
    return smtlib::arith_value(get_sort()->get_kind(), yices2_to_string(term));
  }
  if (tc == YICES_BV_CONSTANT)
  {
    return "#b" + bv_constant_to_bits(term);
  }
  if (tc == YICES_LAMBDA_TERM)
  {
    // how make_term writes a constant array, its one child being the base
    // value
    return smtlib::const_array(get_sort()->to_string(),
                               (*begin())->to_string());
  }
  if (is_symbol())
  {
    const char * name = yices_get_term_name(term);
    if (name)
    {
      return smtlib::quote_symbol(name);
    }
  }

  // Everything else SMT-LIB writes as an op applied to the children. A term
  // that no op describes, such as a root atom MCSAT makes, has no SMT-LIB
  // text, and keeps Yices' own, as do a Boolean constant, which Yices
  // already prints as SMT-LIB does, and a term without a name.
  Op op;
  try
  {
    op = get_op();
  }
  catch (const NotImplementedException &)
  {
    return yices2_to_string(term);
  }
  if (op.is_null())
  {
    return yices2_to_string(term);
  }
  TermVec children;
  for (TermIter it = begin(); it != end(); ++it)
  {
    children.push_back(*it);
  }
  return smtlib::application(op, children);
}

// end Yices2Term implementation

}  // namespace smt
