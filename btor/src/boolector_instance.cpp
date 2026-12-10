/*!
 * \file boolector_instance.cpp
 * \brief A Boolector instance with what smt-switch keeps about it
 * \author Áron Ricardo Perez-Lopez
 * \date 2026
 * \copyright See the LICENSE file in the top-level source directory.
 */
#include "smt-switch/boolector_instance.h"

#include <boolector.h>

#include <chrono>
#include <compare>
#include <cstdint>
#include <memory>
#include <string>
#include <utility>

#include "smt-switch/exceptions.h"

namespace smt {

namespace {

/** Termination callback: tells Boolector to stop once the deadline passes.
 *  Registered for the instance's whole life, because Boolector hands it to
 *  the SAT solver only when that is first created.
 *  @param deadline the instance's deadline
 */
std::int32_t reached_deadline(void * deadline)
{
  return std::chrono::steady_clock::now()
         >= *static_cast<const std::chrono::steady_clock::time_point *>(
             deadline);
}

}  // namespace

BoolectorInstance::BoolectorInstance()
    : deadline(std::make_unique<std::chrono::steady_clock::time_point>(
          std::chrono::steady_clock::time_point::max())),
      btor(boolector_new())
{
  boolector_set_term(btor.get(), reached_deadline, deadline.get());
}

void BoolectorInstance::set_deadline(std::chrono::steady_clock::time_point d)
{
  *deadline = d;
}

void BoolectorInstance::Deleter::operator()(Btor * instance) const
{
  boolector_release_all(instance);
  boolector_delete(instance);
}

Btor * BoolectorInstance::get() const { return btor.get(); }

void BoolectorInstance::set_param_name(BoolectorNode * param,
                                       const std::string & name)
{
  param_names[boolector_get_node_id(btor.get(), param)] = name;
}

const std::string & BoolectorInstance::get_param_name(
    BoolectorNode * param) const
{
  auto it = param_names.find(boolector_get_node_id(btor.get(), param));
  if (it == param_names.end())
  {
    throw InternalException("A Boolector param has no recorded name");
  }
  return it->second;
}

}  // namespace smt
