/*!
 * \file boolector_instance.cpp
 * \brief A Boolector instance with what smt-switch keeps about it
 * \author Áron Ricardo Perez-Lopez
 * \date 2026
 * \copyright See the LICENSE file in the top-level source directory.
 */
#include "smt-switch/boolector_instance.h"

#include <boolector.h>

#include <string>
#include <utility>

#include "smt-switch/exceptions.h"

namespace smt {

BoolectorInstance::BoolectorInstance() : btor(boolector_new()) {}

BoolectorInstance::~BoolectorInstance()
{
  boolector_release_all(btor);
  boolector_delete(btor);
}

Btor * BoolectorInstance::get() const { return btor; }

void BoolectorInstance::set_param_name(BoolectorNode * param,
                                       const std::string & name)
{
  param_names[boolector_get_node_id(btor, param)] = name;
}

const std::string & BoolectorInstance::get_param_name(
    BoolectorNode * param) const
{
  auto it = param_names.find(boolector_get_node_id(btor, param));
  if (it == param_names.end())
  {
    throw InternalException("A Boolector param has no recorded name");
  }
  return it->second;
}

}  // namespace smt
