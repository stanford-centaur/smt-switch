/*!
 * \file solver_enums.cpp
 * \brief Printing and converting the solver and interpolator kinds
 * \author Makai Mann
 * \date 2020
 * \copyright See the LICENSE file in the top-level source directory.
 */
#include "smt-switch/solver_enums.h"

#include <format>
#include <sstream>
#include <string>

#include "smt-switch/exceptions.h"

namespace smt {

namespace solvers {

std::ostream & operator<<(std::ostream & o, Kind kind)
{
  switch (kind)
  {
    case BTOR: return o << "BTOR";
    case BZLA: return o << "BZLA";
    case CVC5: return o << "CVC5";
    case GENERIC: return o << "GENERIC";
    case MSAT: return o << "MSAT";
    case YICES2: return o << "YICES2";
    case Z3: return o << "Z3";
  }
  throw InternalException(
      std::format("Unknown solver kind: {}", static_cast<int>(kind)));
}

std::string to_string(Kind kind)
{
  std::ostringstream ostr;
  ostr << kind;
  return ostr.str();
}

}  // namespace solvers

namespace interpolators {

solvers::Kind solver_kind(Kind kind)
{
  switch (kind)
  {
    case BZLA: return solvers::BZLA;
    case CVC5: return solvers::CVC5;
    case MSAT: return solvers::MSAT;
    case YICES2: return solvers::YICES2;
  }
  throw InternalException(
      std::format("Unknown interpolator kind: {}", static_cast<int>(kind)));
}

std::ostream & operator<<(std::ostream & o, Kind kind)
{
  return o << solver_kind(kind);
}

std::string to_string(Kind kind)
{
  std::ostringstream ostr;
  ostr << kind;
  return ostr.str();
}

}  // namespace interpolators

}  // namespace smt

namespace std {

format_context::iterator formatter<smt::solvers::Kind>::format(
    smt::solvers::Kind kind, format_context & ctx) const
{
  try
  {
    return formatter<string_view>::format(smt::solvers::to_string(kind), ctx);
  }
  catch (const smt::InternalException &)
  {
    return formatter<string_view>::format(to_string(static_cast<int>(kind)),
                                          ctx);
  }
}

format_context::iterator formatter<smt::interpolators::Kind>::format(
    smt::interpolators::Kind kind, format_context & ctx) const
{
  try
  {
    return formatter<string_view>::format(smt::interpolators::to_string(kind),
                                          ctx);
  }
  catch (const smt::InternalException &)
  {
    return formatter<string_view>::format(to_string(static_cast<int>(kind)),
                                          ctx);
  }
}

}  // namespace std
