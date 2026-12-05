/*!
 * \file boolector_solver.cpp
 * \brief Boolector implementation of AbsSmtSolver
 * \author Makai Mann
 * \date 2019
 * \copyright See the LICENSE file in the top-level source directory.
 */
#include "smt-switch/boolector_solver.h"

#include <boolector.h>

extern "C" {
#include <btorcore.h>
#include <btornode.h>
}

#include <algorithm>
#include <chrono>
#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "smt-switch/boolector_sort.h"
#include "smt-switch/boolector_term.h"
#include "smt-switch/exceptions.h"
#include "smt-switch/ops.h"
#include "smt-switch/option_utils.h"
#include "smt-switch/solver_enums.h"
#include "smt-switch/solver_utils.h"
#include "smt-switch/sort.h"
#include "smt-switch/term.h"
#include "smt-switch/term_translator.h"
#include "smt-switch/text_utils.h"

namespace smt {

namespace {

/** Refuses op applied to num_args arguments, which Boolector has no operator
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
  throw NotImplementedException("Boolector does not support the operator "
                                + op.to_string());
}

/** The node of op applied to one argument in a single Boolector call
 *  @throws as throw_unsupported where Boolector has none
 */
BoolectorNode * unary_op(Btor * btor, const Op & op, BoolectorNode * a)
{
  switch (op.kind())
  {
    case Op::Not: return boolector_not(btor, a);
    case Op::Extract:
      return boolector_slice(btor,
                             a,
                             backend::narrow_index(op, op.indices[0]),
                             backend::narrow_index(op, op.indices[1]));
    case Op::BVNot: return boolector_not(btor, a);
    case Op::BVNeg: return boolector_neg(btor, a);
    case Op::Zero_Extend:
      return boolector_uext(btor, a, backend::narrow_index(op, op.indices[0]));
    case Op::Sign_Extend:
      return boolector_sext(btor, a, backend::narrow_index(op, op.indices[0]));
    case Op::Repeat:
      if (op.indices[0] < 1)
      {
        throw IncorrectUsageException("Can't create repeat with index < 1");
      }
      return boolector_repeat(
          btor, a, backend::narrow_index(op, op.indices[0]));
    case Op::Rotate_Left:
      return boolector_roli(btor, a, backend::narrow_index(op, op.indices[0]));
    case Op::Rotate_Right:
      return boolector_rori(btor, a, backend::narrow_index(op, op.indices[0]));
    default: throw_unsupported(op, 1);
  }
}

/** The node of op applied to two arguments in a single Boolector call
 *  @throws as throw_unsupported where Boolector has none
 */
BoolectorNode * binary_op(Btor * btor,
                          const Op & op,
                          BoolectorNode * a,
                          BoolectorNode * b)
{
  switch (op.kind())
  {
    case Op::And: return boolector_and(btor, a, b);
    case Op::Or: return boolector_or(btor, a, b);
    case Op::Xor: return boolector_xor(btor, a, b);
    case Op::Implies: return boolector_implies(btor, a, b);
    case Op::Equal: return boolector_eq(btor, a, b);
    case Op::Distinct: return boolector_ne(btor, a, b);
    case Op::Concat: return boolector_concat(btor, a, b);
    case Op::BVAnd: return boolector_and(btor, a, b);
    case Op::BVOr: return boolector_or(btor, a, b);
    case Op::BVXor: return boolector_xor(btor, a, b);
    case Op::BVNand: return boolector_nand(btor, a, b);
    case Op::BVNor: return boolector_nor(btor, a, b);
    case Op::BVXnor: return boolector_xnor(btor, a, b);
    case Op::BVAdd: return boolector_add(btor, a, b);
    case Op::BVSub: return boolector_sub(btor, a, b);
    case Op::BVMul: return boolector_mul(btor, a, b);
    case Op::BVUdiv: return boolector_udiv(btor, a, b);
    case Op::BVSdiv: return boolector_sdiv(btor, a, b);
    case Op::BVUrem: return boolector_urem(btor, a, b);
    case Op::BVSrem: return boolector_srem(btor, a, b);
    case Op::BVSmod: return boolector_smod(btor, a, b);
    case Op::BVShl: return boolector_sll(btor, a, b);
    case Op::BVAshr: return boolector_sra(btor, a, b);
    case Op::BVLshr: return boolector_srl(btor, a, b);
    case Op::BVComp: return boolector_eq(btor, a, b);
    case Op::BVUlt: return boolector_ult(btor, a, b);
    case Op::BVUle: return boolector_ulte(btor, a, b);
    case Op::BVUgt: return boolector_ugt(btor, a, b);
    case Op::BVUge: return boolector_ugte(btor, a, b);
    case Op::BVSlt: return boolector_slt(btor, a, b);
    case Op::BVSle: return boolector_slte(btor, a, b);
    case Op::BVSgt: return boolector_sgt(btor, a, b);
    case Op::BVSge: return boolector_sgte(btor, a, b);
    case Op::Select: return boolector_read(btor, a, b);
    default: throw_unsupported(op, 2);
  }
}

/** The model of an array from boolector_array_assignment, freed when it
 *  goes out of scope
 */
struct ScopedArrayModel
{
  ScopedArrayModel(Btor * b, BoolectorNode * arr);
  ~ScopedArrayModel();
  ScopedArrayModel(const ScopedArrayModel &) = delete;
  ScopedArrayModel & operator=(const ScopedArrayModel &) = delete;

  Btor * btor;
  char ** indices = nullptr;
  char ** values = nullptr;
  uint32_t size = 0;
};

ScopedArrayModel::ScopedArrayModel(Btor * b, BoolectorNode * arr) : btor(b)
{
  boolector_array_assignment(btor, arr, &indices, &values, &size);
}

ScopedArrayModel::~ScopedArrayModel()
{
  if (size)
  {
    boolector_free_array_assignment(btor, indices, values, size);
  }
}

}  // namespace

/* BoolectorSolver implementation */

BoolectorSolver::BoolectorSolver()
    : AbsSmtSolver(solvers::BTOR), btor(std::make_shared<BoolectorInstance>())
{
  // Boolector exits the process on an abort condition unless given an abort
  // callback, so throw instead. The callback is global, not per instance.
  auto throw_exception = [](const char * msg) -> void {
    std::string text(msg);
    // Boolector ends every abort message with a newline, and its argument
    // checks with a second one.
    while (!text.empty() && text.back() == '\n')
    {
      text.pop_back();
    }
    // An abort names the source file it comes from: the API's argument
    // checks are in boolector.c, Boolector's own failures, such as running
    // out of memory, elsewhere.
    if (text.rfind("[boolector] ", 0) == 0)
    {
      throw IncorrectUsageException(text);
    }
    throw SolverException(text);
  };
  boolector_set_abort(throw_exception);
  boolector_set_term(btor->get(), reached_deadline, this);
}

BoolectorSolver::~BoolectorSolver()
{
  // a handle from get_btor() can outlive this solver, so its instance must
  // not call back into it
  boolector_set_term(btor->get(), nullptr, nullptr);
}

std::shared_ptr<Btor> BoolectorSolver::get_btor()
{
  // shares ownership of the instance, so the handle keeps it alive
  return std::shared_ptr<Btor>(btor, btor->get());
}

BoolectorSort BoolectorSolver::btor_sort(const Sort & s) const
{
  std::shared_ptr<BoolectorSortBase> bs =
      backend::pointer_cast<BoolectorSortBase>(s);
  if (bs->btor != btor)
  {
    backend::throw_bad_pointer(s);
  }
  return bs->sort;
}

int32_t BoolectorSolver::reached_deadline(void * solver)
{
  const BoolectorSolver * s = static_cast<const BoolectorSolver *>(solver);
  if (s->time_limit == std::chrono::duration<double>::zero())
  {
    return 0;
  }
  return std::chrono::steady_clock::now() >= s->deadline;
}

void BoolectorSolver::set_opt(const std::string option, const std::string value)
{
  if (option == "produce-models")
  {
    boolector_set_opt(btor->get(),
                      BTOR_OPT_MODEL_GEN,
                      backend::options::to_bool(option, value));
  }
  else if (option == "incremental")
  {
    bool on = backend::options::to_bool(option, value);
    if (!on && unsat_assumptions)
    {
      throw NotImplementedException(
          "Boolector gives unsat assumptions only when incremental, so it "
          "cannot turn off incremental while produce-unsat-assumptions is on");
    }
    boolector_set_opt(btor->get(), BTOR_OPT_INCREMENTAL, on);
    incremental_off = !on;
  }
  else if (option == "produce-unsat-assumptions")
  {
    // Boolector gives unsat assumptions whenever it is incremental, so
    // turning them off leaves Boolector as it is and get_unsat_assumptions
    // refuses instead.
    if (!backend::options::to_bool(option, value))
    {
      unsat_assumptions = false;
      return;
    }
    if (incremental_off)
    {
      throw NotImplementedException(
          "Boolector gives unsat assumptions only when incremental, which was "
          "turned off");
    }
    boolector_set_opt(btor->get(), BTOR_OPT_INCREMENTAL, 1);
    unsat_assumptions = true;
  }
  else if (option == "base-context-1")
  {
    if (backend::options::to_bool(option, value))
    {
      base_context_1 = true;
      // pushed directly, so that the context level counts only the caller's
      boolector_push(btor->get(), 1);
    }
  }
  else if (option == "time-limit")
  {
    time_limit = backend::options::to_time_limit(value);
  }
  else
  {
    BtorOption opt;
    for (opt = boolector_first_opt(btor->get());
         boolector_has_opt(btor->get(), opt);
         opt = boolector_next_opt(btor->get(), opt))
    {
      if (option == boolector_get_opt_lng(btor->get(), opt))
      {
        break;
      }
    }
    if (!boolector_has_opt(btor->get(), opt))
    {
      throw NotImplementedException("Boolector does not support the option "
                                    + option);
    }

    // Boolector takes every option value as a 32-bit unsigned integer.
    std::uint64_t number = 0;
    if (value == "true")
    {
      number = 1;
    }
    else if (value != "false")
    {
      number = backend::options::to_nat(option, value);
    }
    if (!backend::fits_in<std::uint32_t>(number))
    {
      throw IncorrectUsageException(
          "Boolector takes true, false or a number from 0 to 4294967295 for "
          "the option "
          + option + ", not " + value);
    }
    boolector_set_opt(btor->get(), opt, static_cast<std::uint32_t>(number));
  }
}

void BoolectorSolver::set_logic(const std::string logic)
{
  if (!smtlib::is_logic(logic))
  {
    throw IncorrectUsageException(logic + " is not an SMT-LIB logic");
  }
  // ALL, BV, and QF_ followed by A and UF, in that order, where present, and
  // then BV, as the boolector binary accepts
  if (logic == "ALL" || logic == "BV")
  {
    return;
  }
  std::string_view rest = logic;
  if (rest.substr(0, 3) == "QF_")
  {
    rest.remove_prefix(3);
    for (std::string_view theory : { "A", "UF" })
    {
      if (rest.substr(0, theory.size()) == theory)
      {
        rest.remove_prefix(theory.size());
      }
    }
    if (rest == "BV")
    {
      return;
    }
  }
  throw NotImplementedException("Boolector does not support the logic "
                                + logic);
}

Term BoolectorSolver::make_term(bool b) const
{
  if (b)
  {
    return std::make_shared<BoolectorTerm>(btor,
                                           boolector_const(btor->get(), "1"));
  }
  else
  {
    return std::make_shared<BoolectorTerm>(btor,
                                           boolector_const(btor->get(), "0"));
  }
}

Term BoolectorSolver::make_term(int64_t i, const Sort & sort) const
{
  BoolectorSort bs = btor_sort(sort);
  // note: give the constant value a null Op
  if (backend::fits_in<int32_t>(i))
  {
    return std::make_shared<BoolectorTerm>(
        btor, boolector_int(btor->get(), static_cast<int32_t>(i), bs));
  }
  // boolector_int takes an int32_t, so write out the bits it would give a
  // wider value: truncated to the width, or sign-extended to it
  uint64_t width = sort->get_width();
  std::string bits(width, '0');
  for (uint64_t k = 0; k < width; ++k)
  {
    bool bit = k < 64 ? (static_cast<uint64_t>(i) >> k) & 1 : i < 0;
    bits[width - 1 - k] = bit ? '1' : '0';
  }
  return std::make_shared<BoolectorTerm>(
      btor, boolector_const(btor->get(), bits.c_str()));
}

Term BoolectorSolver::make_term(std::string val,
                                const Sort & sort,
                                uint64_t base) const
{
  // Boolector's own string constructors ignore the sort in base 2, read a
  // minus differently in base 16 and accept malformed numerals, so write
  // out the bits of the value and build that
  std::string bits = bv_value_to_bits(val, base, sort);
  return std::make_shared<BoolectorTerm>(
      btor, boolector_const(btor->get(), bits.c_str()));
}

Term BoolectorSolver::make_term(const Term & val, const Sort & sort) const
{
  if (sort->get_kind() == SortKind::ARRAY)
  {
    std::shared_ptr<BoolectorTerm> bt =
        backend::pointer_cast<BoolectorTerm>(val);
    return std::make_shared<BoolectorTerm>(
        btor, boolector_const_array(btor->get(), btor_sort(sort), bt->node));
  }
  else
  {
    throw IncorrectUsageException("Can't make a constant array of sort "
                                  + sort->to_string()
                                  + ", which is not an array sort");
  }
}

void BoolectorSolver::do_assert(const Term & t)
{
  std::shared_ptr<BoolectorTerm> bt = backend::pointer_cast<BoolectorTerm>(t);
  boolector_assert(btor->get(), bt->node);
  assertions.push_back(t);
}

Result BoolectorSolver::check_sat()
{
  last_assumptions.clear();
  return solve();
}

Result BoolectorSolver::do_check_sat_assuming(const TermVec & assumptions)
{
  // Every assumption is unwrapped before any is assumed: one assumed before
  // a refused one would still hold for the next check.
  std::vector<BoolectorNode *> nodes;
  nodes.reserve(assumptions.size());
  for (const Term & a : assumptions)
  {
    nodes.push_back(backend::pointer_cast<BoolectorTerm>(a)->node);
  }
  // SMT-LIB allows one check_sat_assuming without incremental
  if (!boolector_get_opt(btor->get(), BTOR_OPT_INCREMENTAL))
  {
    throw NotImplementedException(
        "Boolector can only check under assumptions when incremental");
  }
  last_assumptions = assumptions;
  for (BoolectorNode * node : nodes)
  {
    boolector_assume(btor->get(), node);
  }

  return solve();
}

Result BoolectorSolver::solve()
{
  if (time_limit != std::chrono::duration<double>::zero())
  {
    deadline =
        std::chrono::steady_clock::now()
        + std::chrono::duration_cast<std::chrono::steady_clock::duration>(
            time_limit);
    // Boolector latches termination and has no API to clear it, so without
    // this every query after the first timeout would answer unknown.
    btor->get()->cbs.term.done = 0;
  }
  // SMT-LIB allows any number of checks without incremental
  if (!boolector_get_opt(btor->get(), BTOR_OPT_INCREMENTAL)
      && btor->get()->btor_sat_btor_called > 0)
  {
    throw NotImplementedException(
        "Boolector can only check more than once when incremental");
  }

  int32_t res = boolector_sat(btor->get());
  if (res == BOOLECTOR_SAT)
  {
    return Result::sat();
  }
  else if (res == BOOLECTOR_UNSAT)
  {
    return Result::unsat();
  }
  else if (btor->get()->cbs.term.done)
  {
    return Result::unknown("Time limit reached.");
  }
  else
  {
    return Result::unknown();
  }
}

void BoolectorSolver::do_push(uint64_t num)
{
  // SMT-LIB allows push without incremental
  if (!boolector_get_opt(btor->get(), BTOR_OPT_INCREMENTAL))
  {
    throw NotImplementedException("Boolector can only push when incremental");
  }
  boolector_push(btor->get(), backend::narrow_levels(num));
  scope_starts.insert(scope_starts.end(), num, assertions.size());
}

void BoolectorSolver::do_pop(uint64_t num)
{
  boolector_pop(btor->get(), backend::narrow_levels(num));
  assertions.resize(scope_starts[scope_starts.size() - num]);
  scope_starts.resize(scope_starts.size() - num);
}

Term BoolectorSolver::get_value(const Term & t) const
{
  Term result;
  std::shared_ptr<BoolectorTerm> bt = backend::pointer_cast<BoolectorTerm>(t);
  Sort sort = t->get_sort();
  SortKind sk = sort->get_kind();
  if ((sk == SortKind::BV) || (sk == SortKind::BOOL))
  {
    const char * assignment = boolector_bv_assignment(btor->get(), bt->node);
    BoolectorNode * bc;
    try
    {
      bc = boolector_const(btor->get(), assignment);
    }
    catch (...)
    {
      boolector_free_bv_assignment(btor->get(), assignment);
      throw;
    }
    boolector_free_bv_assignment(btor->get(), assignment);
    // note: give the constant value a null Op
    result = std::make_shared<BoolectorTerm>(btor, bc);
  }
  else if (sk == SortKind::ARRAY)
  {
    Term base;
    UnorderedTermMap entries = get_array_values(t, base);
    result = make_term(base, sort);
    for (const auto & [index, element] : entries)
    {
      result = make_term(Op::Store, result, index, element);
    }
  }
  else if (sk == SortKind::FUNCTION)
  {
    throw NotImplementedException(
        "Getting the value of a function is not implemented for Boolector");
  }
  else
  {
    throw IncorrectUsageException("Can't get the value of a term of sort kind "
                                  + to_string(sk));
  }
  return result;
}

UnorderedTermMap BoolectorSolver::get_array_values(const Term & arr,
                                                   Term & out_const_base) const
{
  Sort arrsort = arr->get_sort();

  // assume base is zero
  // if it's not, it will be changed below
  out_const_base = make_term(0, arrsort->get_elemsort());

  UnorderedTermMap assignments;

  std::shared_ptr<BoolectorTerm> barr =
      backend::pointer_cast<BoolectorTerm>(arr);

  ScopedArrayModel model(btor->get(), barr->node);
  TermVec values;
  values.reserve(model.size);
  std::for_each_n(model.values, model.size, [&](const char * v) {
    values.push_back(
        std::make_shared<BoolectorTerm>(btor, boolector_const(btor->get(), v)));
  });
  auto value = values.begin();
  std::for_each_n(model.indices, model.size, [&](const char * i) {
    if (std::string(i) == "*")
    {
      out_const_base = *value;
    }
    else
    {
      Term index = std::make_shared<BoolectorTerm>(
          btor, boolector_const(btor->get(), i));
      assignments[index] = *value;
    }
    ++value;
  });
  return assignments;
}

void BoolectorSolver::get_unsat_assumptions(UnorderedTermSet & out) const
{
  if (!unsat_assumptions)
  {
    throw IncorrectUsageException(
        "get_unsat_assumptions needs produce-unsat-assumptions");
  }
  // an assertion after the check invalidates its assignments
  if (btor->get()->last_sat_result != BTOR_RESULT_UNSAT
      || !btor->get()->valid_assignments)
  {
    throw IncorrectUsageException(
        "Boolector has no unsat assumptions unless the last check was unsat");
  }
  for (const Term & a : last_assumptions)
  {
    if (boolector_failed(btor->get(),
                         backend::pointer_cast<BoolectorTerm>(a)->node))
    {
      out.insert(a);
    }
  }
}

Sort BoolectorSolver::make_sort(const std::string /* name */,
                                uint64_t /* arity */) const
{
  throw NotImplementedException("Uninterpreted sorts are not supported by "
                                + to_string(get_kind()));
}

Sort BoolectorSolver::make_sort(SortKind sk) const
{
  if (sk == SortKind::BOOL)
  {
    return std::make_shared<BoolectorBVSort>(
        btor, boolector_bool_sort(btor->get()), 1);
  }
  else
  {
    std::string msg("Boolector does not support sort ");
    msg += to_string(sk);
    throw NotImplementedException(msg);
  }
}

Sort BoolectorSolver::make_sort(SortKind sk, uint64_t size) const
{
  if (sk == SortKind::BV)
  {
    return std::make_shared<BoolectorBVSort>(
        btor,
        boolector_bitvec_sort(btor->get(), backend::narrow_width(size)),
        size);
  }
  else
  {
    throw IncorrectUsageException("Can't make a sort of kind " + to_string(sk)
                                  + " from an integer");
  }
}

Sort BoolectorSolver::make_sort(SortKind sk, const SortVec & sorts) const
{
  if (sk == SortKind::FUNCTION)
  {
    if (sorts.size() < 2)
    {
      throw IncorrectUsageException("A function sort needs at least two sorts");
    }

    Sort returnsort = sorts.back();
    BoolectorSort btor_return_sort = btor_sort(returnsort);

    // arity is one less, because last sort is return sort
    uint32_t arity = backend::narrow_num_args(sorts.size() - 1);
    std::vector<BoolectorSort> btor_sorts;
    btor_sorts.reserve(arity);
    for (size_t i = 0; i < arity; i++)
    {
      btor_sorts.push_back(btor_sort(sorts[i]));
    }

    SortVec domain_sorts(sorts.begin(), sorts.end() - 1);
    BoolectorSort btor_fun_sort = boolector_fun_sort(
        btor->get(), btor_sorts.data(), arity, btor_return_sort);
    return std::make_shared<BoolectorUFSort>(
        btor, btor_fun_sort, domain_sorts, returnsort);
  }
  else if (sk == SortKind::ARRAY && sorts.size() == 2)
  {
    BoolectorSort bs = boolector_array_sort(
        btor->get(), btor_sort(sorts[0]), btor_sort(sorts[1]));
    return std::make_shared<BoolectorArraySort>(btor, bs, sorts[0], sorts[1]);
  }
  else
  {
    throw IncorrectUsageException("Can't make a sort of kind " + to_string(sk)
                                  + " from " + std::to_string(sorts.size())
                                  + " sorts");
  }
}

Sort BoolectorSolver::make_sort(const Sort & /* sort_con */,
                                const SortVec & /* sorts */) const
{
  throw NotImplementedException("Uninterpreted sorts are not supported by "
                                + to_string(get_kind()));
}

Term BoolectorSolver::make_symbol(const std::string name,
                                  const Sort & sort) const
{
  // check that name is available, which btor_node_set_symbol below does not
  if (symbol_table.find(name) != symbol_table.end())
  {
    throw IncorrectUsageException("Symbol " + name + " has already been used");
  }
  // params are named this way, in the table symbols share
  if (backend::is_internal_name(name))
  {
    throw IncorrectUsageException("Symbol name " + name + " starts with "
                                  + std::string(backend::INTERNAL_NAME_PREFIX)
                                  + ", which is reserved for internal use");
  }

  BoolectorSort bs = btor_sort(sort);

  // The symbol is made without a name and named afterwards: Boolector names a
  // symbol made after its n-th push or pop BTOR_<n>@<name>, so that a name can
  // be declared again after a pop, but symbol_table keeps a name taken at
  // every context level.
  SortKind sk = sort->get_kind();
  BoolectorNode * n;
  if (sk == SortKind::ARRAY)
  {
    n = boolector_array(btor->get(), bs, nullptr);
  }
  else if (sk == SortKind::FUNCTION)
  {
    n = boolector_uf(btor->get(), bs, nullptr);
  }
  else
  {
    n = boolector_var(btor->get(), bs, nullptr);
  }
  // note: giving the symbol a null Op
  Term term = std::make_shared<BoolectorTerm>(btor, n);
  btor_node_set_symbol(
      btor->get(), BTOR_IMPORT_BOOLECTOR_NODE(n), name.c_str());
  symbol_table[name] = term;
  return term;
}

Term BoolectorSolver::get_symbol(const std::string & name) const
{
  auto it = symbol_table.find(name);
  if (it == symbol_table.end())
  {
    throw IncorrectUsageException("Symbol named " + name + " does not exist");
  }
  return it->second;
}

Term BoolectorSolver::make_param(const std::string name,
                                 const Sort & sort) const
{
  // Boolector keeps one table of names for params and variables, so a param
  // named as given would make a symbol with the same name refused. The
  // instance records the name instead, and the symbol Boolector prints for
  // the param is an internal name after its node id, which Boolector never
  // gives another node. Without a symbol Boolector would print p and the
  // node id, which a user symbol can be named.
  BoolectorNode * n = boolector_param(btor->get(), btor_sort(sort), nullptr);
  Term param = std::make_shared<BoolectorTerm>(btor, n);
  btor->set_param_name(n, name);
  std::string symbol = backend::internal_name(
      "param",
      backend::from_solver<std::uint64_t>(boolector_get_node_id(btor->get(), n),
                                          "a node id"));
  btor_node_set_symbol(
      btor->get(), BTOR_IMPORT_BOOLECTOR_NODE(n), symbol.c_str());
  return param;
}

Term BoolectorSolver::make_term(Op op, const TermVec & terms) const
{
  size_t size = terms.size();
  if (!size)
  {
    throw IncorrectUsageException("Can't apply " + op.to_string()
                                  + " to zero terms");
  }
  else if (op.kind() == Op::Forall || op.kind() == Op::Exists)
  {
    check_quantifier_binders(op, terms);
  }

  std::vector<BoolectorNode *> nodes;
  nodes.reserve(size);
  for (const auto & t : terms)
  {
    nodes.push_back(backend::pointer_cast<BoolectorTerm>(t)->node);
  }

  BoolectorNode * btor_res = nullptr;
  if (size == 1)
  {
    btor_res = unary_op(btor->get(), op, nodes[0]);
  }
  else if (op.kind() == Op::Apply)
  {
    // the first term is the function, applied to the rest
    btor_res = boolector_apply(
        btor->get(), &nodes[1], backend::narrow_num_args(size - 1), nodes[0]);
  }
  else if (op.kind() == Op::Forall || op.kind() == Op::Exists)
  {
    // The last term is the body, bound by the rest, the innermost last.
    // Boolector refuses a param a quantifier already binds, so innermost
    // params already bound by a quantifier of this kind over this body are
    // taken as that quantifier, and only the params outside it are bound.
    const BtorNodeKind kind =
        op.kind() == Op::Forall ? BTOR_FORALL_NODE : BTOR_EXISTS_NODE;
    uint32_t num_params =
        backend::narrow<uint32_t>(size - 1, "a number of params");
    BtorNode * body = BTOR_IMPORT_BOOLECTOR_NODE(nodes.back());
    while (num_params > 0)
    {
      // a param is never negated, so it is its own real address
      BtorNode * param = BTOR_IMPORT_BOOLECTOR_NODE(nodes[num_params - 1]);
      if (!btor_node_param_is_bound(param))
      {
        break;
      }
      BtorNode * binder = btor_node_param_get_binder(param);
      if (binder->kind != kind
          || binder->e[1] != btor_simplify_exp(btor->get(), body))
      {
        break;
      }
      body = binder;
      --num_params;
    }

    if (num_params == size - 1)
    {
      btor_res = op.kind() == Op::Forall
                     ? boolector_forall(
                           btor->get(), nodes.data(), num_params, nodes.back())
                     : boolector_exists(
                           btor->get(), nodes.data(), num_params, nodes.back());
    }
    else
    {
      // The quantifier may be held only inside another, and both a result
      // and a body passed to Boolector need an external reference. The
      // term owns it, so it is released even if Boolector throws below.
      body = btor_node_copy(btor->get(), body);
      btor_node_inc_ext_ref_counter(btor->get(), body);
      Term quantifier = std::make_shared<BoolectorTerm>(
          btor, BTOR_EXPORT_BOOLECTOR_NODE(body));
      if (!num_params)
      {
        return quantifier;
      }
      BoolectorNode * btor_body = BTOR_EXPORT_BOOLECTOR_NODE(body);
      btor_res = op.kind() == Op::Forall
                     ? boolector_forall(
                           btor->get(), nodes.data(), num_params, btor_body)
                     : boolector_exists(
                           btor->get(), nodes.data(), num_params, btor_body);
    }
  }
  else if (size == 2)
  {
    btor_res = binary_op(btor->get(), op, nodes[0], nodes[1]);
  }
  else if (size == 3 && op.kind() == Op::Ite)
  {
    btor_res = boolector_cond(btor->get(), nodes[0], nodes[1], nodes[2]);
  }
  else if (size == 3 && op.kind() == Op::Store)
  {
    btor_res = boolector_write(btor->get(), nodes[0], nodes[1], nodes[2]);
  }
  else
  {
    return make_nary_term(op, terms);
  }

  return std::make_shared<BoolectorTerm>(btor, btor_res);
}

void BoolectorSolver::do_reset()
{
  // forget the symbols, so that their names can be declared again; terms
  // still held from before keep the old instance alive
  symbol_table.clear();
  // a handle from get_btor() keeps the old instance, which then runs
  // without this solver's time limit
  boolector_set_term(btor->get(), nullptr, nullptr);
  btor = std::make_shared<BoolectorInstance>();
  boolector_set_term(btor->get(), reached_deadline, this);
  // the new instance starts at context 0 with default options, so the
  // bookkeeping for the old one goes too
  base_context_1 = false;
  unsat_assumptions = false;
  incremental_off = false;
  time_limit = std::chrono::duration<double>::zero();
  assertions.clear();
  scope_starts.clear();
  last_assumptions.clear();
}

void BoolectorSolver::do_reset_assertions()
{
  if (!base_context_1)
  {
    throw NotImplementedException(
        "Boolector does not support reset_assertions unless the option "
        "base-context-1 is true, which does all solving at context 1 and can "
        "cost performance");
  }
  else
  {
    // pop the contexts, and the hidden base context under them
    boolector_pop(btor->get(), backend::narrow_levels(get_context_level() + 1));
    // push the base context back
    boolector_push(btor->get(), 1);
    assertions.clear();
    scope_starts.clear();
  }
}

void BoolectorSolver::dump_smt2(std::string filename) const
{
  // Boolector dumps only the assertions at context 0, so they are all
  // asserted there in a fresh instance, which Boolector dumps
  auto fresh = std::make_shared<BoolectorSolver>();
  TermTranslator to_fresh(fresh);
  for (const Term & a : assertions)
  {
    fresh->assert_formula(to_fresh.transfer_term(a));
  }
  FILE * file = fopen(filename.c_str(), "w");
  if (!file)
  {
    throw SystemException("Cannot open " + filename + " for writing");
  }
  try
  {
    boolector_dump_smt2(fresh->btor->get(), file);
  }
  catch (...)
  {
    fclose(file);
    throw;
  }
  // closing flushes the rest, which can fail as well
  bool write_failed = ferror(file) != 0;
  if (fclose(file) != 0 || write_failed)
  {
    throw SystemException("Cannot write " + filename);
  }
}

/* end BoolectorSolver implementation */

}  // namespace smt
