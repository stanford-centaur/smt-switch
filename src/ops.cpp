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
#include <cstddef>
#include <cstdint>
#include <format>
#include <functional>
#include <ranges>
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

// Shorthands for the table
using enum Op::Kind;
using enum Theory;
constexpr std::size_t unbounded = Op::unbounded_arity;

// one row per kind but Op::NONE, in the order of the enum
constexpr std::array<KindInfo, Op::num_kinds - 1> kind_info = { {
    { And, "and", CORE, 0, 2, unbounded, Assoc::LEFT },
    { Or, "or", CORE, 0, 2, unbounded, Assoc::LEFT },
    { Xor, "xor", CORE, 0, 2, unbounded, Assoc::LEFT },
    { Not, "not", CORE, 0, 1, 1 },
    { Implies, "=>", CORE, 0, 2, unbounded, Assoc::RIGHT },
    { Ite, "ite", CORE, 0, 3, 3 },
    { Equal, "=", CORE, 0, 2, unbounded, Assoc::CHAINABLE },
    { Distinct, "distinct", CORE, 0, 2, unbounded, Assoc::PAIRWISE },
    // at least the function and one argument
    // of course, to be well-sorted the number of arguments must
    // match the function domain
    { Apply, "apply", UF, 0, 2, unbounded },
    { Plus, "+", ARITH, 0, 2, unbounded, Assoc::LEFT },
    { Minus, "-", ARITH, 0, 2, unbounded, Assoc::LEFT },
    { Negate, "-", ARITH, 0, 1, 1 },
    { Mult, "*", ARITH, 0, 2, unbounded, Assoc::LEFT },
    { Div, "/", REALS, 0, 2, unbounded, Assoc::LEFT },
    { Lt, "<", ARITH, 0, 2, unbounded, Assoc::CHAINABLE },
    { Le, "<=", ARITH, 0, 2, unbounded, Assoc::CHAINABLE },
    { Gt, ">", ARITH, 0, 2, unbounded, Assoc::CHAINABLE },
    { Ge, ">=", ARITH, 0, 2, unbounded, Assoc::CHAINABLE },
    { Mod, "mod", INTS, 0, 2, 2 },
    { Abs, "abs", INTS, 0, 1, 1 },
    { Pow, "**", INTS, 0, 2, 2 },
    { IntDiv, "div", INTS, 0, 2, unbounded, Assoc::LEFT },
    { Divisible, "divisible", INTS, 1, 1, 1 },
    { To_Real, "to_real", REALS_INTS, 0, 1, 1 },
    { To_Int, "to_int", REALS_INTS, 0, 1, 1 },
    { Is_Int, "is_int", REALS_INTS, 0, 1, 1 },
    { Concat, "concat", BITVECTORS, 0, 2, 2 },
    { Extract, "extract", BITVECTORS, 2, 1, 1 },
    { BVNot, "bvnot", BITVECTORS, 0, 1, 1 },
    { BVNeg, "bvneg", BITVECTORS, 0, 1, 1 },
    { BVAnd, "bvand", BITVECTORS, 0, 2, unbounded, Assoc::LEFT },
    { BVOr, "bvor", BITVECTORS, 0, 2, unbounded, Assoc::LEFT },
    { BVXor, "bvxor", BITVECTORS, 0, 2, unbounded, Assoc::LEFT },
    { BVNand, "bvnand", BITVECTORS, 0, 2, 2 },
    { BVNor, "bvnor", BITVECTORS, 0, 2, 2 },
    { BVXnor, "bvxnor", BITVECTORS, 0, 2, 2 },
    { BVAdd, "bvadd", BITVECTORS, 0, 2, unbounded, Assoc::LEFT },
    { BVSub, "bvsub", BITVECTORS, 0, 2, 2 },
    { BVMul, "bvmul", BITVECTORS, 0, 2, unbounded, Assoc::LEFT },
    { BVUdiv, "bvudiv", BITVECTORS, 0, 2, 2 },
    { BVSdiv, "bvsdiv", BITVECTORS, 0, 2, 2 },
    { BVUrem, "bvurem", BITVECTORS, 0, 2, 2 },
    { BVSrem, "bvsrem", BITVECTORS, 0, 2, 2 },
    { BVSmod, "bvsmod", BITVECTORS, 0, 2, 2 },
    { BVShl, "bvshl", BITVECTORS, 0, 2, 2 },
    { BVAshr, "bvashr", BITVECTORS, 0, 2, 2 },
    { BVLshr, "bvlshr", BITVECTORS, 0, 2, 2 },
    { BVComp, "bvcomp", BITVECTORS, 0, 2, 2 },
    { BVUlt, "bvult", BITVECTORS, 0, 2, 2 },
    { BVUle, "bvule", BITVECTORS, 0, 2, 2 },
    { BVUgt, "bvugt", BITVECTORS, 0, 2, 2 },
    { BVUge, "bvuge", BITVECTORS, 0, 2, 2 },
    { BVSlt, "bvslt", BITVECTORS, 0, 2, 2 },
    { BVSle, "bvsle", BITVECTORS, 0, 2, 2 },
    { BVSgt, "bvsgt", BITVECTORS, 0, 2, 2 },
    { BVSge, "bvsge", BITVECTORS, 0, 2, 2 },
    { Zero_Extend, "zero_extend", BITVECTORS, 1, 1, 1 },
    { Sign_Extend, "sign_extend", BITVECTORS, 1, 1, 1 },
    { Repeat, "repeat", BITVECTORS, 1, 1, 1 },
    { Rotate_Left, "rotate_left", BITVECTORS, 1, 1, 1 },
    { Rotate_Right, "rotate_right", BITVECTORS, 1, 1, 1 },
    { UBV_To_Int, "ubv_to_int", BITVECTORS, 0, 1, 1 },
    { SBV_To_Int, "sbv_to_int", BITVECTORS, 0, 1, 1 },
    { Int_To_BV, "int_to_bv", BITVECTORS, 1, 1, 1 },
    { StrLt, "str.<", STRINGS, 0, 2, unbounded, Assoc::CHAINABLE },
    { StrLeq, "str.<=", STRINGS, 0, 2, unbounded, Assoc::CHAINABLE },
    { StrLen, "str.len", STRINGS, 0, 1, 1 },
    { StrConcat, "str.++", STRINGS, 0, 2, unbounded, Assoc::LEFT },
    { StrSubstr, "str.substr", STRINGS, 0, 3, 3 },
    { StrAt, "str.at", STRINGS, 0, 2, 2 },
    { StrContains, "str.contains", STRINGS, 0, 2, 2 },
    { StrIndexof, "str.indexof", STRINGS, 0, 3, 3 },
    { StrReplace, "str.replace", STRINGS, 0, 3, 3 },
    { StrReplaceAll, "str.replace_all", STRINGS, 0, 3, 3 },
    { StrPrefixof, "str.prefixof", STRINGS, 0, 2, 2 },
    { StrSuffixof, "str.suffixof", STRINGS, 0, 2, 2 },
    { StrIsDigit, "str.is_digit", STRINGS, 0, 1, 1 },
    { Select, "select", ARRAYS, 0, 2, 2 },
    { Store, "store", ARRAYS, 0, 3, 3 },
    // A quantifier binds one parameter, so make_term nests one per parameter;
    // a logging term keeps the parameters as they were given.
    { Forall, "forall", QUANTIFIERS, 0, 2, 2 },
    { Exists, "exists", QUANTIFIERS, 0, 2, 2 },
    { Apply_Selector, "apply_selector", DATATYPES, 0, 2, 2 },
    { Apply_Tester, "apply_tester", DATATYPES, 0, 2, 2 },
    // a nullary constructor is applied to nothing but itself
    { Apply_Constructor, "apply_constructor", DATATYPES, 0, 1, unbounded },
} };

static_assert(
    std::ranges::equal(kind_info,
                       std::views::iota(1, static_cast<int>(Op::num_kinds)),
                       {},
                       &KindInfo::kind),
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
