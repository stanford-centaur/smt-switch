/*!
 * \file sort_inference.cpp
 * \brief Utility functions for checking sortedness and computing the expected
 *        sort when building a term
 * \author Makai Mann
 * \date 2020
 * \copyright See the LICENSE file in the top-level source directory.
 *
 * It defines Op::check_sortedness and Op::compute_sort, beside the sort
 * rules of each operator they look up.
 */
#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <format>
#include <functional>
#include <limits>
#include <memory>
#include <ranges>
#include <string>
#include <utility>
#include <vector>

#include "smt-switch/exceptions.h"
#include "smt-switch/ops.h"
#include "smt-switch/smt_defs.h"
#include "smt-switch/solver.h"
#include "smt-switch/solver_utils.h"
#include "smt-switch/sort.h"
#include "smt-switch/term.h"

namespace smt {

namespace {

/** @return true iff the sorts are all the same, so true for none */
bool all_equal(const SortVec & sorts)
{
  return std::ranges::adjacent_find(sorts, std::ranges::not_equal_to{})
         == sorts.end();
}

/** @return true iff the sorts have exactly these kinds, in this order */
bool kinds_are(const SortVec & sorts, std::initializer_list<SortKind> kinds)
{
  return std::ranges::equal(sorts, kinds, {}, &AbsSort::get_kind);
}

/** @return the first sort, the one an operator like Select or Apply reads
 *          its result sort from
 *  @throws IncorrectUsageException if it is not of kind sk
 */
Sort first_sort_of_kind(Op op, const SortVec & sorts, SortKind sk)
{
  if (sorts[0]->get_kind() != sk)
  {
    throw IncorrectUsageException(
        std::format("{} needs a first argument of sort kind {}, but got {}",
                    op,
                    sk,
                    sorts[0]));
  }
  return sorts[0];
}

/** @return the width of an Extract op's result from an argument of width
 *          width
 *  @throws IncorrectUsageException unless width > upper >= lower
 */
std::uint64_t extract_width(Op op, std::uint64_t width)
{
  const std::uint64_t upper = op.indices[0];
  const std::uint64_t lower = op.indices[1];
  if (lower > upper || upper >= width)
  {
    throw IncorrectUsageException(std::format(
        "{} needs width > upper >= lower, but its argument has width {}",
        op,
        width));
  }
  return upper - lower + 1;
}

/** @return the width of op's bit-vector result: a * b for Repeat, and
 *          a + b for Concat and the extensions
 *  @throws IncorrectUsageException if it does not fit in 64 bits
 */
std::uint64_t result_width(Op op, std::uint64_t a, std::uint64_t b)
{
  constexpr std::uint64_t max = std::numeric_limits<std::uint64_t>::max();
  const bool product = op.kind() == Op::Repeat;
  if (product ? a != 0 && b > max / a : b > max - a)
  {
    throw IncorrectUsageException(
        std::format("{} would be wider than {} bits", op, max));
  }
  return product ? a * b : a + b;
}

/** How check_sortedness checks an operator's argument sorts */
enum class SortCheck
{
  BOOL,
  ITE,
  ARITH_EQUAL,
  APPLY,
  ARITHMETIC,
  INT,
  REAL,
  BV,
  EQ_BV,
  STRING,
  SUBSTR,
  CHARAT,
  INDEXOF,
  SELECT,
  STORE,
  QUANTIFIER,
  SELECTOR,
  TESTER,
  CONSTRUCTOR,
};

/** How compute_sort computes the sort of an operator's application */
enum class SortComputation
{
  BOOL,
  ITE,
  APPLY,
  ARITHMETIC,
  SAME,
  REAL,
  INT,
  CONCAT,
  EXTRACT,
  SINGLE_BIT,
  EXTEND,
  REPEAT,
  INT_TO_BV,
  STRING,
  SELECT,
  STORE,
  SELECTOR,
  CONSTRUCTOR,
};

/** The sort rules of an operator */
struct KindSortInfo
{
  Op::Kind kind;
  SortCheck check;
  SortComputation computation;
};

// one row per kind but Op::NONE, in the order of the enum
constexpr std::array<KindSortInfo, Op::num_kinds - 1> kind_sort_info = { {
    { Op::And, SortCheck::BOOL, SortComputation::BOOL },
    { Op::Or, SortCheck::BOOL, SortComputation::BOOL },
    { Op::Xor, SortCheck::BOOL, SortComputation::BOOL },
    { Op::Not, SortCheck::BOOL, SortComputation::BOOL },
    { Op::Implies, SortCheck::BOOL, SortComputation::BOOL },
    { Op::Ite, SortCheck::ITE, SortComputation::ITE },
    { Op::Equal, SortCheck::ARITH_EQUAL, SortComputation::BOOL },
    { Op::Distinct, SortCheck::ARITH_EQUAL, SortComputation::BOOL },
    { Op::Apply, SortCheck::APPLY, SortComputation::APPLY },
    { Op::Plus, SortCheck::ARITHMETIC, SortComputation::ARITHMETIC },
    { Op::Minus, SortCheck::ARITHMETIC, SortComputation::ARITHMETIC },
    { Op::Negate, SortCheck::ARITHMETIC, SortComputation::SAME },
    { Op::Mult, SortCheck::ARITHMETIC, SortComputation::ARITHMETIC },
    { Op::Div, SortCheck::ARITHMETIC, SortComputation::REAL },
    { Op::Lt, SortCheck::ARITHMETIC, SortComputation::BOOL },
    { Op::Le, SortCheck::ARITHMETIC, SortComputation::BOOL },
    { Op::Gt, SortCheck::ARITHMETIC, SortComputation::BOOL },
    { Op::Ge, SortCheck::ARITHMETIC, SortComputation::BOOL },
    { Op::Mod, SortCheck::INT, SortComputation::INT },
    // technically Abs/Pow only defined for integers in
    // SMT-LIB but not sure if that's true for all solvers
    // might also be good to be forward looking
    { Op::Abs, SortCheck::INT, SortComputation::SAME },
    { Op::Pow, SortCheck::INT, SortComputation::SAME },
    { Op::IntDiv, SortCheck::INT, SortComputation::INT },
    { Op::Divisible, SortCheck::INT, SortComputation::BOOL },
    { Op::To_Real, SortCheck::INT, SortComputation::REAL },
    { Op::To_Int, SortCheck::REAL, SortComputation::INT },
    { Op::Is_Int, SortCheck::REAL, SortComputation::BOOL },
    { Op::Concat, SortCheck::BV, SortComputation::CONCAT },
    { Op::Extract, SortCheck::BV, SortComputation::EXTRACT },
    { Op::BVNot, SortCheck::BV, SortComputation::SAME },
    { Op::BVNeg, SortCheck::BV, SortComputation::SAME },
    { Op::BVAnd, SortCheck::EQ_BV, SortComputation::SAME },
    { Op::BVOr, SortCheck::EQ_BV, SortComputation::SAME },
    { Op::BVXor, SortCheck::EQ_BV, SortComputation::SAME },
    { Op::BVNand, SortCheck::EQ_BV, SortComputation::SAME },
    { Op::BVNor, SortCheck::EQ_BV, SortComputation::SAME },
    { Op::BVXnor, SortCheck::EQ_BV, SortComputation::SAME },
    { Op::BVAdd, SortCheck::EQ_BV, SortComputation::SAME },
    { Op::BVSub, SortCheck::EQ_BV, SortComputation::SAME },
    { Op::BVMul, SortCheck::EQ_BV, SortComputation::SAME },
    { Op::BVUdiv, SortCheck::EQ_BV, SortComputation::SAME },
    { Op::BVSdiv, SortCheck::EQ_BV, SortComputation::SAME },
    { Op::BVUrem, SortCheck::EQ_BV, SortComputation::SAME },
    { Op::BVSrem, SortCheck::EQ_BV, SortComputation::SAME },
    { Op::BVSmod, SortCheck::EQ_BV, SortComputation::SAME },
    { Op::BVShl, SortCheck::EQ_BV, SortComputation::SAME },
    { Op::BVAshr, SortCheck::EQ_BV, SortComputation::SAME },
    { Op::BVLshr, SortCheck::EQ_BV, SortComputation::SAME },
    { Op::BVComp, SortCheck::EQ_BV, SortComputation::SINGLE_BIT },
    { Op::BVUlt, SortCheck::EQ_BV, SortComputation::BOOL },
    { Op::BVUle, SortCheck::EQ_BV, SortComputation::BOOL },
    { Op::BVUgt, SortCheck::EQ_BV, SortComputation::BOOL },
    { Op::BVUge, SortCheck::EQ_BV, SortComputation::BOOL },
    { Op::BVSlt, SortCheck::EQ_BV, SortComputation::BOOL },
    { Op::BVSle, SortCheck::EQ_BV, SortComputation::BOOL },
    { Op::BVSgt, SortCheck::EQ_BV, SortComputation::BOOL },
    { Op::BVSge, SortCheck::EQ_BV, SortComputation::BOOL },
    { Op::Zero_Extend, SortCheck::BV, SortComputation::EXTEND },
    { Op::Sign_Extend, SortCheck::BV, SortComputation::EXTEND },
    { Op::Repeat, SortCheck::BV, SortComputation::REPEAT },
    { Op::Rotate_Left, SortCheck::BV, SortComputation::SAME },
    { Op::Rotate_Right, SortCheck::BV, SortComputation::SAME },
    { Op::UBV_To_Int, SortCheck::BV, SortComputation::INT },
    { Op::SBV_To_Int, SortCheck::BV, SortComputation::INT },
    { Op::Int_To_BV, SortCheck::INT, SortComputation::INT_TO_BV },
    { Op::StrLt, SortCheck::STRING, SortComputation::BOOL },
    { Op::StrLeq, SortCheck::STRING, SortComputation::BOOL },
    { Op::StrLen, SortCheck::STRING, SortComputation::INT },
    { Op::StrConcat, SortCheck::STRING, SortComputation::STRING },
    { Op::StrSubstr, SortCheck::SUBSTR, SortComputation::STRING },
    { Op::StrAt, SortCheck::CHARAT, SortComputation::STRING },
    { Op::StrContains, SortCheck::STRING, SortComputation::BOOL },
    { Op::StrIndexof, SortCheck::INDEXOF, SortComputation::INT },
    { Op::StrReplace, SortCheck::STRING, SortComputation::STRING },
    { Op::StrReplaceAll, SortCheck::STRING, SortComputation::STRING },
    { Op::StrPrefixof, SortCheck::STRING, SortComputation::BOOL },
    { Op::StrSuffixof, SortCheck::STRING, SortComputation::BOOL },
    { Op::StrIsDigit, SortCheck::STRING, SortComputation::BOOL },
    { Op::Select, SortCheck::SELECT, SortComputation::SELECT },
    { Op::Store, SortCheck::STORE, SortComputation::STORE },
    { Op::Forall, SortCheck::QUANTIFIER, SortComputation::BOOL },
    { Op::Exists, SortCheck::QUANTIFIER, SortComputation::BOOL },
    { Op::Apply_Selector, SortCheck::SELECTOR, SortComputation::SELECTOR },
    { Op::Apply_Tester, SortCheck::TESTER, SortComputation::BOOL },
    { Op::Apply_Constructor,
      SortCheck::CONSTRUCTOR,
      SortComputation::CONSTRUCTOR },
} };

static_assert(
    std::ranges::equal(kind_sort_info,
                       std::views::iota(1, static_cast<int>(Op::num_kinds)),
                       {},
                       &KindSortInfo::kind),
    "kind_sort_info's rows must be in the order of Op::Kind");

/** The sort rules of kind
 *  @param caller the public function asking, for the message
 *  @throws IncorrectUsageException for Op::NONE or an out-of-range value
 */
const KindSortInfo & sort_info(Op::Kind kind, const char * caller)
{
  auto i = static_cast<std::size_t>(kind);
  if (kind == Op::NONE || i >= Op::num_kinds)
  {
    throw IncorrectUsageException(
        std::format("{} got a kind that is not an operator: {}",
                    caller,
                    static_cast<int>(kind)));
  }
  return kind_sort_info[i - 1];
}

bool check_sorts(SortCheck check, const SortVec & sorts)
{
  using enum SortCheck;
  switch (check)
  {
    case BOOL: return std::ranges::all_of(sorts, &AbsSort::is_boolean);
    case ITE:
      return sorts.size() == 3 && sorts[0]->is_boolean()
             && sorts[1] == sorts[2];
    case ARITH_EQUAL:
      // the same sort, or Ints and Reals mixed
      return all_equal(sorts)
             || std::ranges::all_of(
                 sorts, backend::has_kind(SortKind::INT, SortKind::REAL));
    case APPLY:
      // the function, then as many arguments as its domain has, matching it
      return !sorts.empty() && sorts[0]->get_kind() == SortKind::FUNCTION
             && std::ranges::equal(sorts[0]->get_domain_sorts(),
                                   std::views::drop(sorts, 1));
    case ARITHMETIC:
      return std::ranges::all_of(
          sorts, backend::has_kind(SortKind::INT, SortKind::REAL));
    case INT:
      return std::ranges::all_of(sorts, backend::has_kind(SortKind::INT));
    case REAL:
      return std::ranges::all_of(sorts, backend::has_kind(SortKind::REAL));
    case BV: return std::ranges::all_of(sorts, backend::has_kind(SortKind::BV));
    case EQ_BV:
      return !sorts.empty() && sorts[0]->get_kind() == SortKind::BV
             && all_equal(sorts);
    case STRING:
      return std::ranges::all_of(sorts, backend::has_kind(SortKind::STRING));
    case SUBSTR:
      return kinds_are(sorts,
                       { SortKind::STRING, SortKind::INT, SortKind::INT });
    case CHARAT: return kinds_are(sorts, { SortKind::STRING, SortKind::INT });
    case INDEXOF:
      return kinds_are(sorts,
                       { SortKind::STRING, SortKind::STRING, SortKind::INT });
    case SELECT:
      return sorts.size() == 2 && sorts[0]->get_kind() == SortKind::ARRAY
             && sorts[1] == sorts[0]->get_indexsort();
    case STORE:
      return sorts.size() == 3 && sorts[0]->get_kind() == SortKind::ARRAY
             && sorts[1] == sorts[0]->get_indexsort()
             && sorts[2] == sorts[0]->get_elemsort();
    case QUANTIFIER:
      // the bound variable, then a Bool body; unlike check_sortedness over
      // terms, this cannot check that the first argument is a parameter
      return sorts.size() == 2 && sorts[1]->is_boolean();
    case SELECTOR:
      // the selector, then the datatype term it reads
      return kinds_are(sorts, { SortKind::SELECTOR, SortKind::DATATYPE });
    case TESTER:
      // the tester, then the datatype term it tests
      return kinds_are(sorts, { SortKind::TESTER, SortKind::DATATYPE });
    case CONSTRUCTOR:
      // the constructor, then its arguments, which only the backend checks
      return !sorts.empty() && sorts[0]->get_kind() == SortKind::CONSTRUCTOR;
  }
  throw InternalException("check_sorts got an out-of-range SortCheck");
}

Sort result_sort(SortComputation computation,
                 Op op,
                 const std::shared_ptr<const AbsSmtSolver> & solver,
                 const SortVec & sorts)
{
  using enum SortComputation;
  switch (computation)
  {
    case BOOL: return solver->make_sort(SortKind::BOOL);
    case ITE: return sorts[1];
    case APPLY:
      return first_sort_of_kind(op, sorts, SortKind::FUNCTION)
          ->get_codomain_sort();
    case ARITHMETIC:
      // over an Int and a Real, every solver of both makes the term a Real
      return std::ranges::any_of(sorts, backend::has_kind(SortKind::REAL))
                 ? solver->make_sort(SortKind::REAL)
                 : sorts[0];
    case SAME: return sorts[0];
    case REAL: return solver->make_sort(SortKind::REAL);
    case INT: return solver->make_sort(SortKind::INT);
    case CONCAT:
      return solver->make_sort(
          SortKind::BV,
          result_width(op, sorts[0]->get_width(), sorts[1]->get_width()));
    case EXTRACT:
      return solver->make_sort(SortKind::BV,
                               extract_width(op, sorts[0]->get_width()));
    case SINGLE_BIT: return solver->make_sort(SortKind::BV, 1);
    case EXTEND:
    case REPEAT:
      return solver->make_sort(
          SortKind::BV, result_width(op, sorts[0]->get_width(), op.indices[0]));
    case INT_TO_BV: return solver->make_sort(SortKind::BV, op.indices[0]);
    case STRING: return solver->make_sort(SortKind::STRING);
    case SELECT:
      return first_sort_of_kind(op, sorts, SortKind::ARRAY)->get_elemsort();
    case STORE: return first_sort_of_kind(op, sorts, SortKind::ARRAY);
    case SELECTOR:
    case CONSTRUCTOR: return sorts[0]->get_codomain_sort();
  }
  throw InternalException("result_sort got an out-of-range SortComputation");
}

}  // namespace

bool Op::check_sortedness(const TermVec & terms) const
{
  if (kind_ == Op::Forall || kind_ == Op::Exists)
  {
    // A quantifier binds one parameter in a Boolean body. Whether the first
    // argument is a parameter is not visible from the sorts.
    return terms.size() == 2 && terms[0]->is_param()
           && terms[1]->get_sort()->is_boolean();
  }

  SortVec sorts;
  sorts.reserve(terms.size());
  for (auto t : terms)
  {
    sorts.push_back(t->get_sort());
  }
  return check_sortedness(sorts);
}

bool Op::check_sortedness(const SortVec & sorts) const
{
  const auto min_max_arity = arity();
  const auto num_args = sorts.size();
  if (num_args < min_max_arity.first || num_args > min_max_arity.second)
  {
    // wrong number of arguments
    return false;
  }

  return check_sorts(sort_info(kind_, "check_sortedness").check, sorts);
}

Sort Op::compute_sort(const std::shared_ptr<const AbsSmtSolver> & solver,
                      const TermVec & terms) const
{
  SortVec sorts;
  for (auto t : terms)
  {
    sorts.push_back(t->get_sort());
  }
  return compute_sort(solver, sorts);
}

Sort Op::compute_sort(const std::shared_ptr<const AbsSmtSolver> & solver,
                      const SortVec & sorts) const
{
  // Only too few arguments are refused, since a backend may take more than
  // SMT-LIB defines, such as a quantifier binding several params.
  const auto min_arity = arity().first;
  if (sorts.size() < min_arity)
  {
    throw IncorrectUsageException(
        std::format("{} takes at least {} arguments, but got {}",
                    to_string(),
                    min_arity,
                    sorts.size()));
  }
  return result_sort(
      sort_info(kind_, "compute_sort").computation, *this, solver, sorts);
}

}  // namespace smt
