/*!
 * \file cvc5_term_builder.cpp
 * \brief cvc5 implementation of AbsTermBuilder
 * \author Makai Mann
 * \author Áron Ricardo Perez-Lopez
 * \date 2019
 * \copyright See the LICENSE file in the top-level source directory.
 */
#include "smt-switch/cvc5_term_builder.h"

#include <cvc5/cvc5.h>

#include <cstddef>
#include <cstdint>
#include <memory>
#include <string>
#include <utility>
#include <vector>

#include "smt-switch/cvc5_datatype.h"
#include "smt-switch/cvc5_sort.h"
#include "smt-switch/cvc5_term.h"
#include "smt-switch/datatype.h"
#include "smt-switch/exceptions.h"
#include "smt-switch/ops.h"
#include "smt-switch/solver_utils.h"
#include "smt-switch/sort.h"
#include "smt-switch/term.h"

namespace smt {

namespace {

// The cvc5 sort of a term of sort s. cvc5 accepts a sort constructor there
// and goes on with it, so it is refused here.
cvc5::Sort term_sort(const Sort & s)
{
  auto cs = backend::pointer_cast<Cvc5Sort>(s)->get_cvc5_sort();
  if (cs.isUninterpretedSortConstructor())
  {
    throw IncorrectUsageException("Sort constructor "
                                  + s->get_uninterpreted_name()
                                  + " is not a term sort until it is applied");
  }
  return cs;
}

}  // namespace

Cvc5TermBuilder::Cvc5TermBuilder() : tm(std::make_shared<cvc5::TermManager>())
{
}

Term Cvc5TermBuilder::make_term(bool b) const
try
{
  return std::make_shared<Cvc5Term>(tm->mkBoolean(b));
}
catch (cvc5::CVC5ApiException & e)
{
  rethrow_cvc5_error(e);
}

Term Cvc5TermBuilder::make_term(std::int64_t i, const Sort & sort) const
try
{
  SortKind sk = sort->get_kind();
  cvc5::Term c;

  if (sk == SortKind::INT)
  {
    c = tm->mkInteger(i);
  }
  else if (sk == SortKind::REAL)
  {
    c = tm->mkReal(i);
  }
  else if (sk == SortKind::BV)
  {
    // cvc5 uses unsigned integers for mkBitVector
    // to avoid casting issues, always use a string in base 10
    std::string sval = std::to_string(i);
    c = tm->mkBitVector(backend::narrow_width(sort->get_width()), sval, 10);
  }
  else
  {
    throw IncorrectUsageException("Can't make a numeric constant of sort "
                                  + sort->to_string());
  }

  return std::make_shared<Cvc5Term>(c);
}
catch (cvc5::CVC5ApiException & e)
{
  // pretty safe to assume that an error is due to incorrect usage
  throw IncorrectUsageException(e.what());
}

Term Cvc5TermBuilder::make_term(const std::string & s,
                                bool useEscSequences,
                                const Sort & sort) const
try
{
  SortKind sk = sort->get_kind();
  cvc5::Term c;

  if (sk == SortKind::STRING)
  {
    c = tm->mkString(s, useEscSequences);
  }
  else
  {
    throw IncorrectUsageException("Can't make a string constant of sort "
                                  + sort->to_string());
  }

  return std::make_shared<Cvc5Term>(c);
}
catch (cvc5::CVC5ApiException & e)
{
  throw IncorrectUsageException(e.what());
}

Term Cvc5TermBuilder::make_term(const std::wstring & s, const Sort & sort) const
try
{
  SortKind sk = sort->get_kind();
  cvc5::Term c;

  if (sk == SortKind::STRING)
  {
    c = tm->mkString(std::u32string(s.begin(), s.end()));
  }
  else
  {
    throw IncorrectUsageException("Can't make a string constant of sort "
                                  + sort->to_string());
  }

  return std::make_shared<Cvc5Term>(c);
}
catch (cvc5::CVC5ApiException & e)
{
  throw IncorrectUsageException(e.what());
}

Term Cvc5TermBuilder::make_term(const std::string & val,
                                const Sort & sort,
                                std::uint64_t base) const
try
{
  SortKind sk = sort->get_kind();
  cvc5::Term c;

  if ((sk == SortKind::INT) || (sk == SortKind::REAL))
  {
    std::string decimal = arith_value_to_decimal(sk, val, base);
    if (sk == SortKind::INT)
    {
      c = tm->mkInteger(decimal);
    }
    else
    {
      c = tm->mkReal(decimal);
    }
  }
  else if (sk == SortKind::BV)
  {
    std::uint32_t width = backend::narrow_width(sort->get_width());
    c = width <= 64
            ? tm->mkBitVector(width, bv_value_to_uint64(val, base, width))
            : tm->mkBitVector(width, bv_value_to_bits(val, base, sort), 2);
  }
  else
  {
    throw IncorrectUsageException("Can't make a numeric constant of sort "
                                  + sort->to_string());
  }

  return std::make_shared<Cvc5Term>(c);
}
catch (cvc5::CVC5ApiException & e)
{
  // pretty safe to assume that an error is due to incorrect usage
  throw IncorrectUsageException(e.what());
}

Term Cvc5TermBuilder::make_term(const Term & val, const Sort & sort) const
{
  std::shared_ptr<Cvc5Term> cterm = backend::pointer_cast<Cvc5Term>(val);
  std::shared_ptr<Cvc5Sort> csort = backend::pointer_cast<Cvc5Sort>(sort);
  cvc5::Term const_arr = tm->mkConstArray(csort->sort, cterm->term);
  return std::make_shared<Cvc5Term>(const_arr);
}

Sort Cvc5TermBuilder::make_sort(const std::string & name,
                                std::uint64_t arity) const
try
{
  // as cvc5::Solver::declareSort does, which needs a solver
  return std::make_shared<Cvc5Sort>(
      arity == 0 ? tm->mkUninterpretedSort(name)
                 : tm->mkUninterpretedSortConstructorSort(arity, name));
}
catch (cvc5::CVC5ApiException & e)
{
  rethrow_cvc5_error(e);
}

Sort Cvc5TermBuilder::make_sort(SortKind sk) const
try
{
  if (sk == SortKind::BOOL)
  {
    return std::make_shared<Cvc5Sort>(tm->getBooleanSort());
  }
  else if (sk == SortKind::INT)
  {
    return std::make_shared<Cvc5Sort>(tm->getIntegerSort());
  }
  else if (sk == SortKind::REAL)
  {
    return std::make_shared<Cvc5Sort>(tm->getRealSort());
  }
  else if (sk == SortKind::STRING)
  {
    return std::make_shared<Cvc5Sort>(tm->getStringSort());
  }
  else
  {
    throw IncorrectUsageException("Can't make a sort of kind " + to_string(sk)
                                  + " without arguments");
  }
}
catch (cvc5::CVC5ApiException & e)
{
  rethrow_cvc5_error(e);
}

Sort Cvc5TermBuilder::make_sort(SortKind sk, std::uint64_t size) const
try
{
  if (sk == SortKind::BV)
  {
    return std::make_shared<Cvc5Sort>(
        tm->mkBitVectorSort(backend::narrow_width(size)));
  }
  else
  {
    throw IncorrectUsageException("Can't make a sort of kind " + to_string(sk)
                                  + " from an integer");
  }
}
catch (cvc5::CVC5ApiException & e)
{
  rethrow_cvc5_error(e);
}

Sort Cvc5TermBuilder::make_sort(SortKind sk, const SortVec & sorts) const
try
{
  if (sk == SortKind::FUNCTION)
  {
    if (sorts.size() < 2)
    {
      throw IncorrectUsageException("A function sort needs at least two sorts");
    }

    // arity is one less, because last sort is return sort
    std::size_t arity = sorts.size() - 1;

    std::vector<cvc5::Sort> csorts;
    csorts.reserve(arity);
    cvc5::Sort csort;
    for (std::size_t i = 0; i < arity; i++)
    {
      csort = term_sort(sorts[i]);
      csorts.push_back(csort);
    }

    csort = term_sort(sorts.back());
    cvc5::Sort cfunsort = tm->mkFunctionSort(csorts, csort);
    return std::make_shared<Cvc5Sort>(cfunsort);
  }
  else if (sk == SortKind::ARRAY && sorts.size() == 2)
  {
    return std::make_shared<Cvc5Sort>(
        tm->mkArraySort(term_sort(sorts[0]), term_sort(sorts[1])));
  }
  else
  {
    throw IncorrectUsageException("Can't make a sort of kind " + to_string(sk)
                                  + " from " + std::to_string(sorts.size())
                                  + " sorts");
  }
}
catch (cvc5::CVC5ApiException & e)
{
  rethrow_cvc5_error(e);
}

Sort Cvc5TermBuilder::make_sort(const Sort & sort_con,
                                const SortVec & sorts) const
{
  cvc5::Sort csort_con = backend::pointer_cast<Cvc5Sort>(sort_con)->sort;
  if (!csort_con.isUninterpretedSortConstructor())
  {
    throw IncorrectUsageException("Sort " + sort_con->to_string()
                                  + " is not a sort constructor");
  }

  std::size_t numsorts = sorts.size();
  std::size_t arity = csort_con.getUninterpretedSortConstructorArity();
  if (numsorts != arity)
  {
    throw IncorrectUsageException("Expected " + std::to_string(arity)
                                  + " sort arguments to " + csort_con.toString()
                                  + " but got " + std::to_string(numsorts));
  }

  std::vector<cvc5::Sort> csorts;
  csorts.reserve(sorts.size());
  cvc5::Sort csort;
  for (std::uint32_t i = 0; i < arity; i++)
  {
    csort = term_sort(sorts[i]);
    csorts.push_back(csort);
  }

  try
  {
    return std::make_shared<Cvc5Sort>(csort_con.instantiate(csorts));
  }
  catch (cvc5::CVC5ApiException & e)
  {
    rethrow_cvc5_error(e);
  }
}

Term Cvc5TermBuilder::make_symbol(const std::string & name,
                                  const Sort & sort) const
{
  // check that name is available
  // to make cvc5 behave the same as other solvers
  if (symbol_table.find(name) != symbol_table.end())
  {
    throw IncorrectUsageException("Symbol " + name + " has already been used");
  }

  try
  {
    auto t = tm->mkConst(term_sort(sort), name);
    Term res = std::make_shared<smt::Cvc5Term>(t);
    symbol_table[name] = res;
    return res;
  }
  catch (cvc5::CVC5ApiException & e)
  {
    rethrow_cvc5_error(e);
  }
}

Term Cvc5TermBuilder::get_symbol(const std::string & name) const
{
  auto it = symbol_table.find(name);
  if (it == symbol_table.end())
  {
    throw IncorrectUsageException("Symbol named " + name + " does not exist");
  }
  return it->second;
}

Term Cvc5TermBuilder::make_param(const std::string & name,
                                 const Sort & sort) const
try
{
  auto t = tm->mkVar(term_sort(sort), name);
  return std::make_shared<smt::Cvc5Term>(t);
}
catch (cvc5::CVC5ApiException & e)
{
  rethrow_cvc5_error(e);
}

Sort Cvc5TermBuilder::make_sort(const DatatypeDecl & d) const
{
  return make_datatype_sorts({ d })[0];
}

DatatypeDecl Cvc5TermBuilder::make_datatype_decl(const std::string & s) const
try
{
  return std::make_shared<Cvc5DatatypeDecl>(tm->mkDatatypeDecl(s));
}
catch (cvc5::CVC5ApiException & e)
{
  rethrow_cvc5_error(e);
}

DatatypeConstructorDecl Cvc5TermBuilder::make_datatype_constructor_decl(
    const std::string & s) const
try
{
  return std::make_shared<Cvc5DatatypeConstructorDecl>(
      tm->mkDatatypeConstructorDecl(s), s);
}
catch (cvc5::CVC5ApiException & e)
{
  rethrow_cvc5_error(e);
}

void Cvc5TermBuilder::add_constructor(DatatypeDecl & dt,
                                      const DatatypeConstructorDecl & con) const
try
{
  std::shared_ptr<Cvc5DatatypeDecl> cdt =
      backend::pointer_cast<Cvc5DatatypeDecl>(dt);
  std::shared_ptr<Cvc5DatatypeConstructorDecl> ccon =
      backend::pointer_cast<Cvc5DatatypeConstructorDecl>(con);
  cdt->datatypedecl.addConstructor(ccon->datatypeconstructordecl);
  cdt->constructors.push_back(ccon);
}
catch (cvc5::CVC5ApiException & e)
{
  rethrow_cvc5_error(e);
}

void Cvc5TermBuilder::add_selector(DatatypeConstructorDecl & dt,
                                   const std::string & name,
                                   const Sort & s) const
try
{
  std::shared_ptr<Cvc5DatatypeConstructorDecl> cdt =
      backend::pointer_cast<Cvc5DatatypeConstructorDecl>(dt);
  auto cs = term_sort(s);
  cdt->datatypeconstructordecl.addSelector(name, cs);
  cdt->selectors.emplace_back(name, cs);
}
catch (cvc5::CVC5ApiException & e)
{
  rethrow_cvc5_error(e);
}

void Cvc5TermBuilder::add_selector_self(DatatypeConstructorDecl & dt,
                                        const std::string & name) const
try
{
  std::shared_ptr<Cvc5DatatypeConstructorDecl> cdt =
      backend::pointer_cast<Cvc5DatatypeConstructorDecl>(dt);
  cdt->datatypeconstructordecl.addSelectorSelf(name);
  cdt->selectors.emplace_back(name, cvc5::Sort());
}
catch (cvc5::CVC5ApiException & e)
{
  rethrow_cvc5_error(e);
}

Term Cvc5TermBuilder::get_constructor(const Sort & s, std::string name) const
try
{
  std::shared_ptr<Cvc5Sort> cs = backend::pointer_cast<Cvc5Sort>(s);
  cvc5::Datatype dt = cs->get_cvc5_datatype();
  for (std::size_t i = 0; i != dt.getNumConstructors(); i++)
  {
    cvc5::DatatypeConstructor ct = dt[i];
    if (ct.getName() == name)
    {
      return std::make_shared<Cvc5Term>(ct.getTerm());
    }
  }
  throw IncorrectUsageException(name + " is not a constructor of "
                                + cs->sort.toString());
}
catch (cvc5::CVC5ApiException & e)
{
  rethrow_cvc5_error(e);
}

Term Cvc5TermBuilder::get_tester(const Sort & s, std::string name) const
try
{
  std::shared_ptr<Cvc5Sort> cs = backend::pointer_cast<Cvc5Sort>(s);
  cvc5::Datatype dt = cs->get_cvc5_datatype();
  for (std::size_t i = 0; i != dt.getNumConstructors(); i++)
  {
    cvc5::DatatypeConstructor ct = dt[i];
    if (ct.getName() == name)
    {
      return std::make_shared<Cvc5Term>(ct.getTesterTerm());
    }
  }
  throw IncorrectUsageException(name + " is not a constructor of "
                                + cs->sort.toString());
}
catch (cvc5::CVC5ApiException & e)
{
  rethrow_cvc5_error(e);
}

Term Cvc5TermBuilder::get_selector(const Sort & s,
                                   std::string con,
                                   std::string name) const
try
{
  std::shared_ptr<Cvc5Sort> cs = backend::pointer_cast<Cvc5Sort>(s);
  cvc5::Datatype dt = cs->get_cvc5_datatype();
  for (std::size_t i = 0; i != dt.getNumConstructors(); i++)
  {
    cvc5::DatatypeConstructor ct = dt[i];
    if (ct.getName() != con)
    {
      continue;
    }
    for (std::size_t j = 0; j != ct.getNumSelectors(); j++)
    {
      cvc5::DatatypeSelector sel = ct[j];
      if (sel.getName() == name)
      {
        return std::make_shared<Cvc5Term>(sel.getTerm());
      }
    }
  }
  throw IncorrectUsageException(name + " is not a selector of constructor "
                                + con + " of " + cs->sort.toString());
}
catch (cvc5::CVC5ApiException & e)
{
  rethrow_cvc5_error(e);
}

cvc5::DatatypeDecl Cvc5TermBuilder::fresh_datatype_decl(
    const Cvc5DatatypeDecl & d) const
{
  auto fresh = tm->mkDatatypeDecl(d.get_name());
  for (const auto & con : d.constructors)
  {
    auto fresh_con = tm->mkDatatypeConstructorDecl(con->name);
    for (const auto & sel : con->selectors)
    {
      if (sel.second.isNull())
      {
        fresh_con.addSelectorSelf(sel.first);
      }
      else
      {
        fresh_con.addSelector(sel.first, sel.second);
      }
    }
    fresh.addConstructor(fresh_con);
  }
  return fresh;
}

SortVec Cvc5TermBuilder::make_datatype_sorts(
    const std::vector<DatatypeDecl> & decls) const
try
{
  SortVec dt_sorts;
  dt_sorts.reserve(decls.size());

  std::vector<std::shared_ptr<Cvc5DatatypeDecl>> cvc5_decl_wrappers;
  std::vector<cvc5::DatatypeDecl> cvc5_decls;
  cvc5_decls.reserve(decls.size());
  for (const auto & d : decls)
  {
    auto cd = backend::pointer_cast<Cvc5DatatypeDecl>(d);
    // as SMT-LIB declares a datatype once
    if (cd->used)
    {
      throw IncorrectUsageException("Datatype declaration " + cd->get_name()
                                    + " was used for a sort already");
    }
    cvc5_decl_wrappers.push_back(cd);
    cvc5_decls.push_back(fresh_datatype_decl(*cd));
  }

  for (const auto & csort : tm->mkDatatypeSorts(cvc5_decls))
  {
    dt_sorts.push_back(std::make_shared<Cvc5Sort>(csort));
  }
  for (const auto & cd : cvc5_decl_wrappers)
  {
    cd->used = true;
  }
  return dt_sorts;
}
catch (cvc5::CVC5ApiException & e)
{
  rethrow_cvc5_error(e);
}

Term Cvc5TermBuilder::make_term(Op op, const TermVec & terms) const
{
  if (terms.empty())
  {
    throw IncorrectUsageException("Can't apply " + op.to_string()
                                  + " to zero terms");
  }
  else if (op.kind() == Op::Forall || op.kind() == Op::Exists)
  {
    check_quantifier_binders(op, terms);
  }
  else if (op.kind() == Op::Divisible && op.indices[0] < 1)
  {
    throw IncorrectUsageException(
        "Can't apply divisible with an index less than 1");
  }
  // Operators that SMT-LIB applies to more than two arguments, but that cvc5
  // only applies to two
  else if (terms.size() > 2
           && (op.kind() == Op::StrLt || op.kind() == Op::StrLeq))
  {
    return make_nary_term(op, terms);
  }

  try
  {
    std::vector<cvc5::Term> cterms;
    cterms.reserve(terms.size());
    std::shared_ptr<Cvc5Term> cterm;
    for (auto t : terms)
    {
      cterm = backend::pointer_cast<Cvc5Term>(t);
      cterms.push_back(cterm->term);
    }
    // cvc5 solves a power only for a constant nonnegative exponent
    if (op.kind() == Op::Pow && cterms.size() == 2
        && (!cterms[1].isIntegerValue()
            || cterms[1].getIntegerValue().front() == '-'))
    {
      throw NotImplementedException(
          "cvc5 can only raise to a constant non-negative integer exponent");
    }
    return std::make_shared<Cvc5Term>(*tm, op, cterms);
  }
  catch (cvc5::CVC5ApiException & e)
  {
    throw IncorrectUsageException(e.what());
  }
}

Term Cvc5TermBuilder::substitute(
    const Term & term, const UnorderedTermMap & substitution_map) const
try
{
  std::vector<cvc5::Term> keys;
  std::vector<cvc5::Term> values;
  keys.reserve(substitution_map.size());
  values.reserve(substitution_map.size());

  for (const auto & elem : substitution_map)
  {
    keys.push_back(backend::pointer_cast<Cvc5Term>(elem.first)->term);
    values.push_back(backend::pointer_cast<Cvc5Term>(elem.second)->term);
  }

  cvc5::Term cterm = backend::pointer_cast<Cvc5Term>(term)->term;
  return std::make_shared<Cvc5Term>(cterm.substitute(keys, values));
}
catch (const cvc5::CVC5ApiException & e)
{
  rethrow_cvc5_error(e);
}

std::shared_ptr<cvc5::TermManager> Cvc5TermBuilder::get_term_manager()
{
  return tm;
}

void Cvc5TermBuilder::reset_terms()
{
  symbol_table.clear();
  tm = std::make_shared<cvc5::TermManager>();
}

// cvc5 raises CVC5ApiException for a call its API does not allow, and its
// subclass CVC5ApiUnsupportedException for one it does not support.
void Cvc5TermBuilder::rethrow_cvc5_error(const cvc5::CVC5ApiException & e)
{
  if (dynamic_cast<const cvc5::CVC5ApiUnsupportedException *>(&e))
  {
    throw NotImplementedException(e.what());
  }
  throw IncorrectUsageException(e.what());
}

}  // namespace smt
