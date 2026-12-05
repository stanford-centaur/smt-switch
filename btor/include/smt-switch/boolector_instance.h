/*!
 * \file boolector_instance.h
 * \brief A Boolector instance with what smt-switch keeps about it
 * \author Áron Ricardo Perez-Lopez
 * \date 2026
 * \copyright See the LICENSE file in the top-level source directory.
 */
#ifndef SMT_SWITCH_BOOLECTOR_INSTANCE_H
#define SMT_SWITCH_BOOLECTOR_INSTANCE_H

#include <btortypes.h>

#include <cstdint>
#include <string>
#include <unordered_map>

namespace smt {

class BoolectorInstance
{
 public:
  /** Makes a new Boolector instance */
  BoolectorInstance();
  BoolectorInstance(const BoolectorInstance &) = delete;
  BoolectorInstance & operator=(const BoolectorInstance &) = delete;
  /** Releases every node and sort made in the instance, then deletes it */
  ~BoolectorInstance();

  /** @return the Boolector instance */
  Btor * get() const;

  /** Records the name a param was made with. Boolector keeps one table of
   *  names for params and variables, so a param cannot carry it as its
   *  symbol.
   *  @param param the param
   *  @param name the name it was made with
   */
  void set_param_name(BoolectorNode * param, const std::string & name);

  /** @param param a param
   *  @return the name set_param_name recorded for it
   *  @throws InternalException if set_param_name recorded none
   */
  const std::string & get_param_name(BoolectorNode * param) const;

 private:
  Btor * btor;
  // the names params were made with, by node id
  std::unordered_map<std::int32_t, std::string> param_names = {};
};

}  // namespace smt

#endif  // SMT_SWITCH_BOOLECTOR_INSTANCE_H
