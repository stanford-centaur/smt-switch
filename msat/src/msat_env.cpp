/*!
 * \file msat_env.cpp
 * \brief A MathSAT environment, with what the backend keeps about it
 * \author Áron Ricardo Perez-Lopez
 * \date 2026
 * \copyright See the LICENSE file in the top-level source directory.
 */
#include "smt-switch/msat_env.h"

#include <mathsat.h>

#include <chrono>
#include <compare>
#include <cstddef>
#include <string>
#include <utility>
#include <vector>

#include "smt-switch/exceptions.h"
#include "smt-switch/hash_utils.h"
#include "smt-switch/name_utils.h"

namespace smt {

using namespace std::chrono_literals;

namespace {

/** The end of a query's time limit, and whether MathSAT was stopped at it */
struct Deadline
{
  std::chrono::steady_clock::time_point time;
  bool reached;
};

/** Termination test: tells MathSAT to stop once the deadline passes
 *  @param deadline the running query's Deadline
 */
int reached_deadline(void * deadline)
{
  Deadline * d = static_cast<Deadline *>(deadline);
  if (std::chrono::steady_clock::now() >= d->time)
  {
    d->reached = true;
  }
  return d->reached;
}

}  // namespace

MsatEnv::MsatEnv(msat_env environment, msat_config config)
    : env(environment), cfg(config)
{
}

MsatEnv::~MsatEnv()
{
  msat_destroy_env(env);
  msat_destroy_config(cfg);
}

const msat_env & MsatEnv::get() const { return env; }

msat_env & MsatEnv::get() { return env; }

std::size_t MsatEnv::InstanceKeyHash::operator()(const InstanceKey & key) const
{
  std::size_t h = std::hash<std::string>{}(key.first);
  for (std::size_t id : key.second)
  {
    backend::hash_combine(h, id);
  }
  return h;
}

msat_type MsatEnv::add_instance(const std::string & name,
                                const std::vector<msat_type> & params)
{
  InstanceKey key{ name, {} };
  key.second.reserve(params.size());
  for (msat_type p : params)
  {
    key.second.push_back(msat_type_id(p));
  }
  auto it = uninterp_sort_cache.find(key);
  if (it != uninterp_sort_cache.end())
  {
    return it->second;
  }
  msat_type t = msat_get_simple_type(
      env, backend::internal_name("sort", count++).c_str());
  uninterp_sort_cache.emplace(std::move(key), t);
  uninterp_sort_info.emplace(msat_type_id(t), SortInstance{ name, params });
  return t;
}

bool MsatEnv::is_instance(msat_type t) const
{
  return uninterp_sort_info.contains(msat_type_id(t));
}

std::string MsatEnv::get_instance_name(msat_type t) const
{
  auto it = uninterp_sort_info.find(msat_type_id(t));
  if (it == uninterp_sort_info.end())
  {
    return type_repr(t);
  }
  return it->second.name;
}

std::vector<msat_type> MsatEnv::get_instance_params(msat_type t) const
{
  auto it = uninterp_sort_info.find(msat_type_id(t));
  if (it == uninterp_sort_info.end())
  {
    return {};
  }
  return it->second.params;
}

std::string MsatEnv::to_smtlib2_term(msat_term t) const
{
  char * text = msat_to_smtlib2_term(env, t);
  if (!text)
  {
    throw SolverException("MathSAT failed to print a term");
  }
  std::string res(text);
  msat_free(text);
  return res;
}

std::string MsatEnv::type_repr(msat_type t)
{
  char * text = msat_type_repr(t);
  if (!text)
  {
    throw SolverException("MathSAT failed to print a sort");
  }
  std::string res(text);
  msat_free(text);
  return res;
}

msat_result MsatEnv::solve(const std::vector<msat_term> & labels,
                           backend::options::TimeLimit time_limit,
                           bool & timed_out)
{
  const bool limited = time_limit > 0s;
  Deadline deadline{ .time = std::chrono::steady_clock::now() + time_limit,
                     .reached = false };
  // installed for this query only, as the environment can outlive the
  // solver or interpolator, which owns the time limit
  if (limited && msat_set_termination_test(env, reached_deadline, &deadline))
  {
    throw SolverException("MathSAT refused the time limit");
  }
  // mathsat wants the assumptions as a non-const pointer, but only reads them
  msat_result res =
      labels.empty()
          ? msat_solve(env)
          : msat_solve_with_assumptions(
                env, const_cast<msat_term *>(labels.data()), labels.size());
  if (limited)
  {
    msat_set_termination_test(env, nullptr, nullptr);
  }
  timed_out = deadline.reached;
  return res;
}

}  // namespace smt
