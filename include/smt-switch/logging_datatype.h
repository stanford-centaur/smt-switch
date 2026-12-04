/*!
 * \file logging_datatype.h
 * \brief Datatype declarations as a LoggingSolver records them
 * \author Áron Ricardo Perez-Lopez
 * \date 2026
 * \copyright See the LICENSE file in the top-level source directory.
 *
 * A logging solver hands these out in place of the wrapped solver's own
 * declarations. They remember each constructor and selector, so that the
 * constructor, selector and tester terms of the datatype can be given
 * logging sorts. The datatype of a logging datatype sort reads its
 * selectors' sorts back from them.
 */
#ifndef SMT_SWITCH_LOGGING_DATATYPE_H
#define SMT_SWITCH_LOGGING_DATATYPE_H

#include <cstddef>
#include <memory>
#include <string>
#include <vector>

#include "smt-switch/datatype.h"
#include "smt-switch/smt_defs.h"

namespace smt {

/** A selector as declared: its name, and its logging sort, which is null
 *  for one declared with add_selector_self */
struct LoggingSelectorDecl
{
  std::string name;
  Sort sort;
};

class LoggingDatatypeConstructorDecl : public AbsDatatypeConstructorDecl
{
 public:
  LoggingDatatypeConstructorDecl(DatatypeConstructorDecl wrapped,
                                 std::string n);
  std::string get_name() const override;
  std::size_t hash() const override;
  bool compare(const DatatypeConstructorDecl & d) const override;
  bool less(const DatatypeConstructorDecl & d) const override;

 protected:
  DatatypeConstructorDecl wrapped_decl;  ///< the underlying declaration
  std::string name;
  std::vector<LoggingSelectorDecl> selectors = {};

  friend class LoggingSolver;
  friend class LoggingDatatype;
};

class LoggingDatatypeDecl : public AbsDatatypeDecl
{
 public:
  LoggingDatatypeDecl(DatatypeDecl wrapped, std::string n);
  std::string get_name() const override;

 protected:
  DatatypeDecl wrapped_decl;  ///< the underlying declaration
  std::string name;
  std::vector<std::shared_ptr<LoggingDatatypeConstructorDecl>>
      constructors = {};

  friend class LoggingSolver;
  friend class LoggingDatatype;
};

/** The datatype of a logging datatype sort, which gives its selectors the
 *  logging sorts they were declared with */
class LoggingDatatype : public AbsDatatype
{
 public:
  /** @param wrapped the underlying datatype
   *  @param s the logging datatype sort, which a selector declared with
   *  add_selector_self has
   *  @param d the declaration s was made from */
  LoggingDatatype(Datatype wrapped,
                  Sort s,
                  std::shared_ptr<LoggingDatatypeDecl> d);
  std::size_t get_num_constructors() const override;
  std::size_t get_num_selectors(std::string cons) const override;
  std::vector<std::string> get_constructor_names() const override;
  std::vector<std::string> get_selector_names(
      const std::string & cons) const override;
  Sort get_selector_sort(const std::string & cons,
                         const std::string & sel) const override;
  std::string get_name() const override;
  std::size_t hash() const override;
  bool compare(const Datatype & d) const override;
  bool less(const Datatype & d) const override;

 protected:
  Datatype wrapped_datatype;  ///< the underlying datatype
  Sort sort;
  std::shared_ptr<LoggingDatatypeDecl> decl;
};

}  // namespace smt

#endif  // SMT_SWITCH_LOGGING_DATATYPE_H
