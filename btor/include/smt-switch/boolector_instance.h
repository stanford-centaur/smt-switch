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

#include <chrono>
#include <cstdint>
#include <memory>
#include <string>
#include <unordered_map>

namespace smt {

class BoolectorInstance
{
 public:
  /** Makes a new Boolector instance, which stops a query once its deadline
   *  passes
   */
  BoolectorInstance();

  /** @return the Boolector instance */
  Btor * get() const;

  /** Sets when Boolector stops the running query
   *  @param d the deadline, or time_point::max() to let queries run until
   *         they end
   */
  void set_deadline(std::chrono::steady_clock::time_point d);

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
  /** Releases every node and sort made in an instance, then deletes it */
  struct Deleter
  {
    void operator()(Btor * instance) const;
  };
  using BtorPointer = std::unique_ptr<Btor, Deleter>;

  // on the heap, as Boolector's termination callback holds its address
  std::unique_ptr<std::chrono::steady_clock::time_point> deadline;
  BtorPointer btor;
  // the names params were made with, by node id
  std::unordered_map<std::int32_t, std::string> param_names = {};
};

}  // namespace smt

#endif  // SMT_SWITCH_BOOLECTOR_INSTANCE_H
