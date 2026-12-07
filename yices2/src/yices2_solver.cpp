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

#include <signal.h>  // IWYU pragma: keep (POSIX names)
#include <sys/time.h>
#include <sys/types.h>
#include <yices.h>

#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstddef>
#include <cstdint>
#include <fstream>
#include <memory>
#include <ratio>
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
#include "smt-switch/yices2_term.h"

// IWYU pragma: no_include <csignal>

namespace smt {

using namespace std::chrono_literals;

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
      std::int32_t b = 0;
      if (yices_val_get_bool(model, &node, &b) < 0)
      {
        Yices2InstanceRef::throw_error();
      }
      return solver.make_term(b != 0);
    }
    case YVAL_BV: {
      std::uint32_t width = yices_val_bitsize(model, &node);
      std::vector<std::int32_t> bits(width);
      if (yices_val_get_bv(model, &node, bits.data()) < 0)
      {
        Yices2InstanceRef::throw_error();
      }
      // bits[0] is the low-order bit, so read the array back to front
      std::string digits;
      for (std::uint32_t pos = width; pos > 0; pos--)
      {
        digits += bits[pos - 1] ? '1' : '0';
      }
      return solver.make_term(digits, sort, 2);
    }
    case YVAL_RATIONAL: {
      std::int64_t num = 0;
      std::uint64_t den = 0;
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

}  // namespace

/* Yices2Solver implementation */

Yices2Solver::Yices2Solver()
    : AbsSmtSolver(solvers::YICES2), config(yices_new_config())
{
}

Yices2Solver::~Yices2Solver() { yices_free_config(config); }

void Yices2Solver::check_option(const std::string & option,
                                const std::string & value)
{
  if (option == "produce-models" || option == "produce-unsat-assumptions")
  {
    if (!backend::options::to_bool(option, value))
    {
      throw NotImplementedException("Yices2 cannot turn off " + option);
    }
  }
  else if (option == "incremental"
           || option == "produce-unsat-model-interpolants")
  {
    backend::options::to_bool(option, value);
  }
  else if (option == "time-limit")
  {
    backend::options::to_time_limit(value);
  }
  else
  {
    throw NotImplementedException("Yices2 does not support the option "
                                  + option);
  }
}

void Yices2Solver::set_opt(const std::string option, const std::string value)
{
  check_option(option, value);
  if (option == "incremental")
  {
    if (ctx)
    {
      throw IncorrectUsageException(
          "Yices2 can only set incremental before the first assertion, "
          "check or push");
    }
    yices_set_config(config, "mode", value == "true" ? "push-pop" : "one-shot");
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
    if (yices_set_config(config, "model-interpolation", value.c_str()) < 0)
    {
      Yices2InstanceRef::throw_error();
    }
  }
}

std::string Yices2Solver::yices_logic(const std::string & logic)
{
  if (!smtlib::is_logic(logic))
  {
    throw IncorrectUsageException(logic + " is not an SMT-LIB logic");
  }
  // Yices cannot copy a configuration, so try the logic on a scratch one
  // first; a logic Yices rejects, such as one this build does not support,
  // then leaves the caller's configuration as it was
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
      return yices_logic("QF_NIA");
    }
    throw NotImplementedException("Yices2 cannot use logic " + logic + ": "
                                  + get_yices2_error());
  }
  yices_free_context(scratch_ctx);
  return logic;
}

void Yices2Solver::set_logic(const std::string logic)
{
  if (ctx)
  {
    throw IncorrectUsageException(
        "Yices2 can only set the logic before the first assertion, check or "
        "push");
  }
  logic_ = yices_logic(logic);
  yices_default_config_for_logic(config, logic_.c_str());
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
  const std::uint32_t num_assumps = backend::narrow<std::uint32_t>(
      y_assumps.size(), "a number of assumptions");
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

void Yices2Solver::do_push(std::uint64_t num)
{
  if (yices_context_status(get_context().get()) == YICES_STATUS_UNSAT)
  {
    scope_starts.insert(scope_starts.end(), num, assertions.size());
    pushes_after_unsat += num;
    return;
  }

  for (std::size_t i = 0; i < num; ++i)
  {
    if (yices_push(get_context().get()) < 0)
    {
      // undo the levels this call pushed before the refused one
      for (std::size_t j = 0; j < i; ++j)
      {
        yices_pop(get_context().get());
      }
      Yices2InstanceRef::throw_error();
    }
  }
  scope_starts.insert(scope_starts.end(), num, assertions.size());
}

void Yices2Solver::do_pop(std::uint64_t num)
{
  for (std::size_t i = 0; i < num; ++i)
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
  std::int32_t err_code = yices_get_unsat_core(ctx.get(), &ycore);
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

void Yices2Solver::do_reset()
{
  // only this solver's own state: yices_reset would delete the terms,
  // contexts and configurations of every other solver too
  ctx.reset();
  yices_free_config(config);
  config = yices_new_config();
  reset_terms();
  pushes_after_unsat = 0;
  time_limit = {};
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

// helpers
void Yices2Solver::timelimit_start()
{
  if (time_limit != 0s)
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
    // macOS's setitimer refuses more, so a longer limit is cut to this
    constexpr backend::options::TimeLimit max_timer = 100000000s;
    const backend::options::TimeLimit limit = std::min(time_limit, max_timer);
    // The timer stores the limit as whole seconds and the microseconds left
    // over, each in a type of its own, whose sizes differ between systems.
    const auto seconds =
        std::chrono::duration_cast<std::chrono::duration<time_t>>(limit);
    const auto microseconds = std::chrono::duration_cast<
        std::chrono::duration<suseconds_t, std::micro>>(limit - seconds);
    itimerval timer{};
    timer.it_value.tv_sec = seconds.count();
    timer.it_value.tv_usec = microseconds.count();
    // a timer of zero is disarmed rather than fired, so a positive limit
    // under a microsecond waits one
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
  if (time_limit != 0s)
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
