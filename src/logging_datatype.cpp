/*!
 * \file logging_datatype.cpp
 * \brief Datatype declarations as a LoggingSolver records them
 * \author Áron Ricardo Perez-Lopez
 * \date 2026
 * \copyright See the LICENSE file in the top-level source directory.
 */
#include "smt-switch/logging_datatype.h"

#include <algorithm>
#include <cstddef>
#include <format>
#include <memory>
#include <string>
#include <utility>
#include <vector>

#include "smt-switch/exceptions.h"
#include "smt-switch/solver_utils.h"

namespace smt {

LoggingDatatypeConstructorDecl::LoggingDatatypeConstructorDecl(
    DatatypeConstructorDecl wrapped, std::string n)
    : wrapped_decl(std::move(wrapped)), name(std::move(n))
{
}

std::string LoggingDatatypeConstructorDecl::get_name() const { return name; }

std::size_t LoggingDatatypeConstructorDecl::hash() const
{
  return std::hash<DatatypeConstructorDecl>{}(wrapped_decl);
}

bool LoggingDatatypeConstructorDecl::compare(
    const DatatypeConstructorDecl & d) const
{
  std::shared_ptr<LoggingDatatypeConstructorDecl> other =
      std::dynamic_pointer_cast<LoggingDatatypeConstructorDecl>(d);
  return other && wrapped_decl == other->wrapped_decl;
}

bool LoggingDatatypeConstructorDecl::less(
    const DatatypeConstructorDecl & d) const
{
  return wrapped_decl < backend::pointer_cast<LoggingDatatypeConstructorDecl>(d)
                            ->wrapped_decl;
}

LoggingDatatypeDecl::LoggingDatatypeDecl(DatatypeDecl wrapped, std::string n)
    : wrapped_decl(std::move(wrapped)), name(std::move(n))
{
}

std::string LoggingDatatypeDecl::get_name() const { return name; }

LoggingDatatype::LoggingDatatype(Datatype wrapped,
                                 Sort s,
                                 std::shared_ptr<LoggingDatatypeDecl> d)
    : wrapped_datatype(std::move(wrapped)),
      sort(std::move(s)),
      decl(std::move(d))
{
}

std::size_t LoggingDatatype::get_num_constructors() const
{
  return wrapped_datatype->get_num_constructors();
}

std::size_t LoggingDatatype::get_num_selectors(std::string cons) const
{
  return wrapped_datatype->get_num_selectors(std::move(cons));
}

std::vector<std::string> LoggingDatatype::get_constructor_names() const
{
  return wrapped_datatype->get_constructor_names();
}

std::vector<std::string> LoggingDatatype::get_selector_names(
    const std::string & cons) const
{
  return wrapped_datatype->get_selector_names(cons);
}

Sort LoggingDatatype::get_selector_sort(const std::string & cons,
                                        const std::string & sel) const
{
  const auto con = std::ranges::find(
      decl->constructors, cons, &LoggingDatatypeConstructorDecl::name);
  if (con == decl->constructors.end())
  {
    throw IncorrectUsageException(
        std::format("Constructor {} not found", cons));
  }
  const auto selector =
      std::ranges::find((*con)->selectors, sel, &LoggingSelectorDecl::name);
  if (selector == (*con)->selectors.end())
  {
    throw IncorrectUsageException(
        std::format("Constructor {} has no selector {}", cons, sel));
  }
  return selector->sort ? selector->sort : sort;
}

std::string LoggingDatatype::get_name() const
{
  return wrapped_datatype->get_name();
}

std::size_t LoggingDatatype::hash() const
{
  return std::hash<Datatype>{}(wrapped_datatype);
}

bool LoggingDatatype::compare(const Datatype & d) const
{
  std::shared_ptr<LoggingDatatype> other =
      std::dynamic_pointer_cast<LoggingDatatype>(d);
  return other && wrapped_datatype == other->wrapped_datatype;
}

bool LoggingDatatype::less(const Datatype & d) const
{
  return wrapped_datatype
         < backend::pointer_cast<LoggingDatatype>(d)->wrapped_datatype;
}

}  // namespace smt
