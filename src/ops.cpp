/*!
 * \file ops.cpp
 * \brief All the builtin operators
 * \author Makai Mann
 * \author Clark Barrett
 * \author Áron Ricardo Perez-Lopez
 * \date 2019
 * \copyright See the LICENSE file in the top-level source directory.
 */
#include "smt-switch/ops.h"

#include <algorithm>
#include <array>
#include <climits>
#include <cstddef>
#include <cstdint>
#include <format>
#include <iterator>
#include <string>
#include <string_view>
#include <utility>

#include "smt-switch/exceptions.h"
#include "smt-switch/hash_utils.h"

namespace smt {

namespace {

using Theory = Op::Theory;

/** The SMT-LIB attribute that defines an operator's application to more
 *  than two arguments
 */
enum class Assoc
{
  NONE,
  LEFT,
  RIGHT,
  CHAINABLE,
  PAIRWISE,
};

/** What SMT-LIB defines for an operator */
struct KindInfo
{
  Op::Kind kind;
  std::string_view name;
  Theory theory;
  std::uint64_t num_indices;
  std::size_t min_arity;
  std::size_t max_arity;
  Assoc assoc = Assoc::NONE;
};

// one row per kind but Op::NONE, in the order of the enum
constexpr std::array<KindInfo, Op::num_kinds - 1> kind_info = { {
    { Op::And, "and", Theory::CORE, 0, 2, INT_MAX, Assoc::LEFT },
    { Op::Or, "or", Theory::CORE, 0, 2, INT_MAX, Assoc::LEFT },
    { Op::Xor, "xor", Theory::CORE, 0, 2, INT_MAX, Assoc::LEFT },
    { Op::Not, "not", Theory::CORE, 0, 1, 1 },
    { Op::Implies, "=>", Theory::CORE, 0, 2, INT_MAX, Assoc::RIGHT },
    { Op::Ite, "ite", Theory::CORE, 0, 3, 3 },
    { Op::Equal, "=", Theory::CORE, 0, 2, INT_MAX, Assoc::CHAINABLE },
    { Op::Distinct, "distinct", Theory::CORE, 0, 2, INT_MAX, Assoc::PAIRWISE },
    // at least the function and one argument
    // of course, to be well-sorted the number of arguments must
    // match the function domain
    { Op::Apply, "apply", Theory::UF, 0, 2, INT_MAX },
    { Op::Plus, "+", Theory::ARITH, 0, 2, INT_MAX, Assoc::LEFT },
    { Op::Minus, "-", Theory::ARITH, 0, 2, INT_MAX, Assoc::LEFT },
    { Op::Negate, "-", Theory::ARITH, 0, 1, 1 },
    { Op::Mult, "*", Theory::ARITH, 0, 2, INT_MAX, Assoc::LEFT },
    { Op::Div, "/", Theory::REALS, 0, 2, INT_MAX, Assoc::LEFT },
    { Op::Lt, "<", Theory::ARITH, 0, 2, INT_MAX, Assoc::CHAINABLE },
    { Op::Le, "<=", Theory::ARITH, 0, 2, INT_MAX, Assoc::CHAINABLE },
    { Op::Gt, ">", Theory::ARITH, 0, 2, INT_MAX, Assoc::CHAINABLE },
    { Op::Ge, ">=", Theory::ARITH, 0, 2, INT_MAX, Assoc::CHAINABLE },
    { Op::Mod, "mod", Theory::INTS, 0, 2, 2 },
    { Op::Abs, "abs", Theory::INTS, 0, 1, 1 },
    { Op::Pow, "**", Theory::INTS, 0, 2, 2 },
    { Op::IntDiv, "div", Theory::INTS, 0, 2, INT_MAX, Assoc::LEFT },
    { Op::Divisible, "divisible", Theory::INTS, 1, 1, 1 },
    { Op::To_Real, "to_real", Theory::REALS_INTS, 0, 1, 1 },
    { Op::To_Int, "to_int", Theory::REALS_INTS, 0, 1, 1 },
    { Op::Is_Int, "is_int", Theory::REALS_INTS, 0, 1, 1 },
    { Op::Concat, "concat", Theory::BITVECTORS, 0, 2, 2 },
    { Op::Extract, "extract", Theory::BITVECTORS, 2, 1, 1 },
    { Op::BVNot, "bvnot", Theory::BITVECTORS, 0, 1, 1 },
    { Op::BVNeg, "bvneg", Theory::BITVECTORS, 0, 1, 1 },
    { Op::BVAnd, "bvand", Theory::BITVECTORS, 0, 2, INT_MAX, Assoc::LEFT },
    { Op::BVOr, "bvor", Theory::BITVECTORS, 0, 2, INT_MAX, Assoc::LEFT },
    { Op::BVXor, "bvxor", Theory::BITVECTORS, 0, 2, INT_MAX, Assoc::LEFT },
    { Op::BVNand, "bvnand", Theory::BITVECTORS, 0, 2, 2 },
    { Op::BVNor, "bvnor", Theory::BITVECTORS, 0, 2, 2 },
    { Op::BVXnor, "bvxnor", Theory::BITVECTORS, 0, 2, 2 },
    { Op::BVAdd, "bvadd", Theory::BITVECTORS, 0, 2, INT_MAX, Assoc::LEFT },
    { Op::BVSub, "bvsub", Theory::BITVECTORS, 0, 2, 2 },
    { Op::BVMul, "bvmul", Theory::BITVECTORS, 0, 2, INT_MAX, Assoc::LEFT },
    { Op::BVUdiv, "bvudiv", Theory::BITVECTORS, 0, 2, 2 },
    { Op::BVSdiv, "bvsdiv", Theory::BITVECTORS, 0, 2, 2 },
    { Op::BVUrem, "bvurem", Theory::BITVECTORS, 0, 2, 2 },
    { Op::BVSrem, "bvsrem", Theory::BITVECTORS, 0, 2, 2 },
    { Op::BVSmod, "bvsmod", Theory::BITVECTORS, 0, 2, 2 },
    { Op::BVShl, "bvshl", Theory::BITVECTORS, 0, 2, 2 },
    { Op::BVAshr, "bvashr", Theory::BITVECTORS, 0, 2, 2 },
    { Op::BVLshr, "bvlshr", Theory::BITVECTORS, 0, 2, 2 },
    { Op::BVComp, "bvcomp", Theory::BITVECTORS, 0, 2, 2 },
    { Op::BVUlt, "bvult", Theory::BITVECTORS, 0, 2, 2 },
    { Op::BVUle, "bvule", Theory::BITVECTORS, 0, 2, 2 },
    { Op::BVUgt, "bvugt", Theory::BITVECTORS, 0, 2, 2 },
    { Op::BVUge, "bvuge", Theory::BITVECTORS, 0, 2, 2 },
    { Op::BVSlt, "bvslt", Theory::BITVECTORS, 0, 2, 2 },
    { Op::BVSle, "bvsle", Theory::BITVECTORS, 0, 2, 2 },
    { Op::BVSgt, "bvsgt", Theory::BITVECTORS, 0, 2, 2 },
    { Op::BVSge, "bvsge", Theory::BITVECTORS, 0, 2, 2 },
    { Op::Zero_Extend, "zero_extend", Theory::BITVECTORS, 1, 1, 1 },
    { Op::Sign_Extend, "sign_extend", Theory::BITVECTORS, 1, 1, 1 },
    { Op::Repeat, "repeat", Theory::BITVECTORS, 1, 1, 1 },
    { Op::Rotate_Left, "rotate_left", Theory::BITVECTORS, 1, 1, 1 },
    { Op::Rotate_Right, "rotate_right", Theory::BITVECTORS, 1, 1, 1 },
    { Op::UBV_To_Int, "ubv_to_int", Theory::BITVECTORS, 0, 1, 1 },
    { Op::SBV_To_Int, "sbv_to_int", Theory::BITVECTORS, 0, 1, 1 },
    { Op::Int_To_BV, "int_to_bv", Theory::BITVECTORS, 1, 1, 1 },
    { Op::StrLt, "str.<", Theory::STRINGS, 0, 2, INT_MAX, Assoc::CHAINABLE },
    { Op::StrLeq, "str.<=", Theory::STRINGS, 0, 2, INT_MAX, Assoc::CHAINABLE },
    { Op::StrLen, "str.len", Theory::STRINGS, 0, 1, 1 },
    { Op::StrConcat, "str.++", Theory::STRINGS, 0, 2, INT_MAX, Assoc::LEFT },
    { Op::StrSubstr, "str.substr", Theory::STRINGS, 0, 3, 3 },
    { Op::StrAt, "str.at", Theory::STRINGS, 0, 2, 2 },
    { Op::StrContains, "str.contains", Theory::STRINGS, 0, 2, 2 },
    { Op::StrIndexof, "str.indexof", Theory::STRINGS, 0, 3, 3 },
    { Op::StrReplace, "str.replace", Theory::STRINGS, 0, 3, 3 },
    { Op::StrReplaceAll, "str.replace_all", Theory::STRINGS, 0, 3, 3 },
    { Op::StrPrefixof, "str.prefixof", Theory::STRINGS, 0, 2, 2 },
    { Op::StrSuffixof, "str.suffixof", Theory::STRINGS, 0, 2, 2 },
    { Op::StrIsDigit, "str.is_digit", Theory::STRINGS, 0, 1, 1 },
    { Op::Select, "select", Theory::ARRAYS, 0, 2, 2 },
    { Op::Store, "store", Theory::ARRAYS, 0, 3, 3 },
    // A quantifier binds one parameter, so make_term nests one per parameter;
    // a logging term keeps the parameters as they were given.
    { Op::Forall, "forall", Theory::QUANTIFIERS, 0, 2, 2 },
    { Op::Exists, "exists", Theory::QUANTIFIERS, 0, 2, 2 },
    { Op::Apply_Selector, "apply_selector", Theory::DATATYPES, 0, 2, 2 },
    { Op::Apply_Tester, "apply_tester", Theory::DATATYPES, 0, 2, 2 },
    // a nullary constructor is applied to nothing but itself
    { Op::Apply_Constructor,
      "apply_constructor",
      Theory::DATATYPES,
      0,
      1,
      INT_MAX },
} };

constexpr bool rows_follow_enum()
{
  for (std::size_t i = 0; i < std::size(kind_info); ++i)
  {
    if (kind_info[i].kind != static_cast<Op::Kind>(i + 1))
    {
      return false;
    }
  }
  return true;
}
static_assert(rows_follow_enum(),
              "kind_info's rows must be in the order of Op::Kind");

/** The row of kind
 *  @param caller the public function asking, for the message
 *  @throws IncorrectUsageException for Op::NONE or an out-of-range value
 */
const KindInfo & info(Op::Kind kind, const char * caller)
{
  const auto i = static_cast<std::size_t>(kind);
  if (kind == Op::NONE || i >= Op::num_kinds)
  {
    throw IncorrectUsageException(
        std::format("{} got a kind that is not an operator: {}",
                    caller,
                    static_cast<int>(kind)));
  }
  return kind_info[i - 1];
}

/** @throws IncorrectUsageException unless kind takes given indices; Op::NONE
 * takes none
 */
void check_num_indices(Op::Kind kind, std::uint64_t given)
{
  const std::uint64_t expected =
      (kind == Op::NONE && given == 0) ? 0 : info(kind, "Op").num_indices;
  if (given != expected)
  {
    throw IncorrectUsageException(
        std::format("{} takes {} {}, not {}",
                    kind,
                    expected,
                    expected == 1 ? "index" : "indices",
                    given));
  }
}

}  // namespace

std::string to_string(Op::Kind kind)
{
  if (kind == Op::NONE)
  {
    return "null";
  }
  return std::string(info(kind, "to_string").name);
}

std::ostream & operator<<(std::ostream & output, Op::Kind kind)
{
  return output << to_string(kind);
}

Op::Indices::Indices(std::uint64_t index0) : values{ { index0, 0 } }, count(1)
{
}

Op::Indices::Indices(std::uint64_t index0, std::uint64_t index1)
    : values{ { index0, index1 } }, count(2)
{
}

std::size_t Op::Indices::size() const { return count; }

bool Op::Indices::empty() const { return count == 0; }

std::uint64_t Op::Indices::operator[](std::size_t i) const
{
  if (i >= count)
  {
    throw IncorrectUsageException(std::format("Op has no index {}", i));
  }
  return values[i];
}

std::array<std::uint64_t, 2>::const_iterator Op::Indices::begin() const
{
  return values.cbegin();
}

std::array<std::uint64_t, 2>::const_iterator Op::Indices::end() const
{
  return std::next(values.cbegin(), count);
}

bool Op::Indices::operator==(const Indices & other) const
{
  return std::ranges::equal(*this, other);
}

bool Op::Indices::operator!=(const Indices & other) const
{
  return !(*this == other);
}

Op::Op(Kind kind) : kind_(kind) { check_num_indices(kind, 0); }

Op::Op(Kind kind, std::uint64_t index0) : indices(index0), kind_(kind)
{
  check_num_indices(kind, 1);
}

Op::Op(Kind kind, std::uint64_t index0, std::uint64_t index1)
    : indices(index0, index1), kind_(kind)
{
  check_num_indices(kind, 2);
}

Op::Kind Op::kind() const { return kind_; }

std::pair<std::size_t, std::size_t> Op::arity() const
{
  const KindInfo & row = info(kind_, "Op::arity");
  return { row.min_arity, row.max_arity };
}

Op::Theory Op::theory() const { return info(kind_, "Op::theory").theory; }

bool Op::is_null() const { return kind_ == NONE; }

bool Op::is_apply() const
{
  return kind_ == Apply || kind_ == Apply_Constructor || kind_ == Apply_Selector
         || kind_ == Apply_Tester;
}

bool Op::is_left_assoc() const
{
  return info(kind_, "Op::is_left_assoc").assoc == Assoc::LEFT;
}

bool Op::is_right_assoc() const
{
  return info(kind_, "Op::is_right_assoc").assoc == Assoc::RIGHT;
}

bool Op::is_chainable() const
{
  return info(kind_, "Op::is_chainable").assoc == Assoc::CHAINABLE;
}

bool Op::is_pairwise() const
{
  return info(kind_, "Op::is_pairwise").assoc == Assoc::PAIRWISE;
}

bool Op::is_variadic() const
{
  return info(kind_, "Op::is_variadic").assoc != Assoc::NONE;
}

std::string Op::to_string() const
{
  if (indices.empty())
  {
    return smt::to_string(kind_);
  }
  if (indices.size() == 1)
  {
    return std::format("(_ {} {})", smt::to_string(kind_), indices[0]);
  }
  return std::format(
      "(_ {} {} {})", smt::to_string(kind_), indices[0], indices[1]);
}

bool operator==(Op o1, Op o2)
{
  return o1.kind() == o2.kind() && o1.indices == o2.indices;
}

bool operator!=(Op o1, Op o2) { return !(o1 == o2); }

std::ostream & operator<<(std::ostream & output, const Op o)
{
  output << o.to_string();
  return output;
}

}  // namespace smt

namespace std {

std::size_t hash<smt::Op>::operator()(const smt::Op o) const
{
  // the kind and the indices, which == compares
  std::size_t h = hash<smt::Op::Kind>{}(o.kind());
  for (std::uint64_t index : o.indices)
  {
    smt::backend::hash_combine(h, index);
  }
  return h;
}

format_context::iterator formatter<smt::Op::Kind>::format(
    smt::Op::Kind kind, format_context & ctx) const
{
  if (kind == smt::Op::NONE
      || static_cast<std::size_t>(kind) < smt::Op::num_kinds)
  {
    return formatter<string_view>::format(smt::to_string(kind), ctx);
  }
  return formatter<string_view>::format(to_string(static_cast<int>(kind)), ctx);
}

format_context::iterator formatter<smt::Op>::format(smt::Op o,
                                                    format_context & ctx) const
{
  return formatter<string_view>::format(o.to_string(), ctx);
}

}  // namespace std
