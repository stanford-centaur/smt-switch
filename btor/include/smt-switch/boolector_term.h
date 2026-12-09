/*!
 * \file boolector_term.h
 * \brief Boolector implementation of AbsTerm
 * \author Makai Mann
 * \date 2019
 * \copyright See the LICENSE file in the top-level source directory.
 */
#ifndef SMT_SWITCH_BOOLECTOR_TERM_H
#define SMT_SWITCH_BOOLECTOR_TERM_H

#include <btortypes.h>

extern "C" {
#include <btorcore.h>
#include <btornode.h>
#include <utils/btornodeiter.h>
}

#include <cstddef>
#include <cstdint>
#include <memory>
#include <optional>
#include <string>
#include <vector>

#include "smt-switch/boolector_instance.h"
#include "smt-switch/smt_defs.h"
#include "smt-switch/term.h"

namespace smt {

class BoolectorTerm : public AbsTerm
{
 public:
  BoolectorTerm(const std::shared_ptr<BoolectorInstance> & b,
                BoolectorNode * n);
  std::size_t hash() const override;
  std::size_t get_id() const override;
  bool compare(const Term & absterm) const override;
  Op get_op() const override;
  Sort get_sort() const override;
  bool is_symbol() const override;
  bool is_param() const override;
  bool is_symbolic_const() const override;
  bool is_value() const override;
  std::string to_string() const override;
  std::string get_constructor_name() const override;
  std::string get_param_name() const override;
  std::string get_selector_name() const override;
  std::string get_symbol_name() const override;
  std::uint64_t to_int() const override;
  std::int64_t to_signed_int() const override;
  std::string to_bits() const override;
  bool to_bool() const override;

  // Getters for solver-specific objects
  // for interacting with third-party Boolector-specific software

  BoolectorNode * get_btor_node() const;

 protected:
  std::size_t get_num_children() const override;
  Term get_child(std::size_t i) const override;

  /** Releases an external reference to a node */
  struct BoolectorNodeReleaser
  {
    std::shared_ptr<BoolectorInstance> instance;
    void operator()(BoolectorNode * n) const;
  };
  using NodePointer = std::unique_ptr<BoolectorNode, BoolectorNodeReleaser>;

  /** Releases an internal reference to a node */
  struct BtorNodeReleaser
  {
    std::shared_ptr<BoolectorInstance> instance;
    void operator()(BtorNode * n) const;
  };

  // keeps the instance alive for as long as this object is
  std::shared_ptr<BoolectorInstance> btor;
  // the actual API level node that is used
  NodePointer node;
  // true iff the node was made as a symbol, fixed at construction because
  // Boolector overwrites the kind of a symbol it substitutes
  bool symbol = false;
  // for storing nodes before iterating; this object holds a reference to
  // each, so they stay alive while they are listed
  mutable std::vector<std::unique_ptr<BtorNode, BtorNodeReleaser>>
      children = {};
  // the id of the node the children were collected from, while they can be
  // reused: Boolector can substitute the node after they are collected
  mutable std::optional<std::int32_t> children_source = {};

  // helpers
  // Returns the node the term simplifies to now, keeping any inversion, or
  // the node itself for a symbol.
  BtorNode * simplified_node() const;
  // Returns the real address of simplified_node(), whose kind gives the
  // operator and whose arguments give the children.
  BtorNode * real_node() const;
  bool is_const_array() const;
  bool is_negated() const;
  void collect_children() const;

  friend class BoolectorSolver;
};

}  // namespace smt

#endif  // SMT_SWITCH_BOOLECTOR_TERM_H
