/*!
 * \file z3_datatype.h
 * \brief Z3 implementations of the datatype interfaces
 * \author Tung-Che Chang
 * \date 2024
 * \copyright See the LICENSE file in the top-level source directory.
 */
#ifndef SMT_SWITCH_Z3_DATATYPE_H
#define SMT_SWITCH_Z3_DATATYPE_H

#include <z3++.h>

#include <cstddef>
#include <memory>
#include <string>
#include <utility>
#include <vector>

#include "smt-switch/datatype.h"
#include "smt-switch/smt_defs.h"
#include "smt-switch/z3_context.h"

namespace smt {

class Z3DatatypeDecl : public AbsDatatypeDecl
{
 public:
  explicit Z3DatatypeDecl(std::string n);
  std::string get_name() const override;

 protected:
  friend class Z3Solver;
  std::string name;
  std::vector<DatatypeConstructorDecl> consvec = {};
  // whether it was used for a sort; Z3 would give the same sort back for
  // the name, however the constructors changed
  bool used = false;
};

class Z3DatatypeConstructorDecl : public AbsDatatypeConstructorDecl
{
 public:
  Z3DatatypeConstructorDecl(const std::shared_ptr<Z3Context> & ctx,
                            std::string name);
  std::string get_name() const override;
  std::size_t hash() const override;
  bool compare(const DatatypeConstructorDecl &) const override;
  bool less(const DatatypeConstructorDecl & d) const override;

 protected:
  friend class Z3Solver;

  // declared before the sorts, so they are released while the context lives
  std::shared_ptr<Z3Context> c;
  std::string constructorname;
  std::string datatypename = "";
  // the selectors added; a null sort stands for one added with
  // add_selector_self
  std::vector<std::pair<std::string, z3::sort>> selectors = {};
};

class Z3Datatype : public AbsDatatype
{
 public:
  Z3Datatype(const std::shared_ptr<Z3Context> & ctx, z3::sort s);
  std::size_t get_num_constructors() const override;
  std::size_t get_num_selectors(std::string name) const override;
  std::vector<std::string> get_constructor_names() const override;
  std::vector<std::string> get_selector_names(
      const std::string & cons) const override;
  Sort get_selector_sort(const std::string & cons,
                         const std::string & sel) const override;
  std::string get_name() const override;
  std::size_t hash() const override;
  bool compare(const Datatype & d) const override;
  bool less(const Datatype & d) const override;

 private:
  // declared before datatype, so that it is released while the context lives
  std::shared_ptr<Z3Context> c;

  z3::sort datatype;
  friend class Z3Solver;
};

}  // namespace smt

#endif  // SMT_SWITCH_Z3_DATATYPE_H
