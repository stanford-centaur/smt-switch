/*!
 * \file term_builder.cpp
 * \brief Abstract interface for building the terms and sorts of a backend
 * \author Makai Mann
 * \author Áron Ricardo Perez-Lopez
 * \date 2026
 * \copyright See the LICENSE file in the top-level source directory.
 */
#include "smt-switch/term_builder.h"

#include <algorithm>
#include <cstddef>
#include <iterator>
#include <memory>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

#include "smt-switch/exceptions.h"
#include "smt-switch/ops.h"
#include "smt-switch/smt_defs.h"
#include "smt-switch/sort.h"
#include "smt-switch/term.h"

namespace smt {

namespace {

// boolean ops and the bit-vector ops that mean the same, looked up from
// either side to swap one for the other
constexpr std::pair<Op::Kind, Op::Kind> bool_bv_ops[] = {
  { Op::And, Op::BVAnd },
  { Op::Or, Op::BVOr },
  { Op::Xor, Op::BVXor },
  { Op::Not, Op::BVNot },
  { Op::Equal, Op::BVComp }
};

/* A value term as another sort */
Term cast_value(const AbsTermBuilder & term_builder,
                const Term & term,
                const Sort & sort)
{
  SortKind sk = sort->get_kind();
  Sort cur_sort = term->get_sort();
  SortKind cur_sk = cur_sort->get_kind();

  if (sk == SortKind::BOOL && cur_sk == SortKind::BV)
  {
    if (term->is_value() && cur_sort->get_width() == 1)
    {
      return term_builder.make_term(term->to_int() == 1);
    }
    throw NotImplementedException("Cannot interpret " + term->to_string()
                                  + " as a bool.");
  }
  else if (sk == SortKind::BV && cur_sk == SortKind::BOOL)
  {
    if (sort->get_width() != 1)
    {
      throw NotImplementedException("Cannot interpret " + term->to_string()
                                    + " as " + sort->to_string());
    }

    if (term->is_value())
    {
      return term_builder.make_term(term->to_bool() ? 1 : 0, sort);
    }
    throw NotImplementedException("Cannot interpret " + term->to_string()
                                  + " as " + sort->to_string());
  }
  else if (sk == SortKind::REAL && cur_sk == SortKind::INT)
  {
    return term_builder.make_term(Op::To_Real, term);
  }
  else if (sk == SortKind::ARRAY)
  {
    // this is a constant array
    // the only value that has SortKind ARRAY
    // make constant array by recursing on the element value
    return term_builder.make_term(
        cast_value(term_builder, *(term->begin()), sort->get_elemsort()), sort);
  }
  else
  {
    throw NotImplementedException("Interpreting " + term->to_string() + " as "
                                  + sort->to_string()
                                  + " is not yet implemented.");
  }
}

}  // namespace

Term AbsTermBuilder::make_term(const std::string & /* s */,
                               bool /* useEscSequences */,
                               const Sort & /* sort */) const
{
  throw NotImplementedException("Strings are not supported by this backend");
}

Term AbsTermBuilder::make_term(const std::wstring & /* s */,
                               const Sort & /* sort */) const
{
  throw NotImplementedException("Strings are not supported by this backend");
}

DatatypeDecl AbsTermBuilder::make_datatype_decl(
    const std::string & /* s */) const
{
  throw NotImplementedException("Datatypes are not supported by this backend");
}

DatatypeConstructorDecl AbsTermBuilder::make_datatype_constructor_decl(
    const std::string & /* s */) const
{
  throw NotImplementedException("Datatypes are not supported by this backend");
}

void AbsTermBuilder::add_constructor(
    DatatypeDecl & /* dt */, const DatatypeConstructorDecl & /* con */) const
{
  throw NotImplementedException("Datatypes are not supported by this backend");
}

void AbsTermBuilder::add_selector(DatatypeConstructorDecl & /* dt */,
                                  const std::string & /* name */,
                                  const Sort & /* s */) const
{
  throw NotImplementedException("Datatypes are not supported by this backend");
}

void AbsTermBuilder::add_selector_self(DatatypeConstructorDecl & /* dt */,
                                       const std::string & /* name */) const
{
  throw NotImplementedException("Datatypes are not supported by this backend");
}

Sort AbsTermBuilder::make_sort(const DatatypeDecl & /* d */) const
{
  throw NotImplementedException("Datatypes are not supported by this backend");
}

SortVec AbsTermBuilder::make_datatype_sorts(
    const std::vector<DatatypeDecl> & /* decls */) const
{
  throw NotImplementedException(
      "make_datatype_sorts is not implemented by this backend");
}

Sort AbsTermBuilder::make_datatype_sort(const DatatypeDecl & decl) const
{
  SortVec datatype_sorts = make_datatype_sorts({ decl });
  if (datatype_sorts.size() != 1)
  {
    throw SolverException("make_datatype_sorts gave "
                          + std::to_string(datatype_sorts.size())
                          + " sorts for one datatype declaration");
  }
  return datatype_sorts[0];
}

Term AbsTermBuilder::get_constructor(const Sort & /* s */,
                                     std::string /* name */) const
{
  throw NotImplementedException("Datatypes are not supported by this backend");
}

Term AbsTermBuilder::get_tester(const Sort & /* s */,
                                std::string /* name */) const
{
  throw NotImplementedException("Datatypes are not supported by this backend");
}

Term AbsTermBuilder::get_selector(const Sort & /* s */,
                                  std::string /* con */,
                                  std::string /* name */) const
{
  throw NotImplementedException("Datatypes are not supported by this backend");
}

Term AbsTermBuilder::substitute(const Term & term,
                                const UnorderedTermMap & substitution_map) const
{
  // each term's result once it is known; a term is rebuilt the second time
  // it comes off the stack, after its children
  UnorderedTermMap cache;
  UnorderedTermSet visited;
  TermVec to_visit{ term };
  TermVec cached_children;
  Term t;
  while (to_visit.size())
  {
    t = to_visit.back();
    to_visit.pop_back();
    if (cache.find(t) != cache.end())
    {
      continue;
    }
    // a key is replaced whole, whatever it is made of
    auto it = substitution_map.find(t);
    if (it != substitution_map.end())
    {
      cache[t] = it->second;
      continue;
    }
    if (visited.insert(t).second)
    {
      to_visit.push_back(t);
      for (auto c : t)
      {
        to_visit.push_back(c);
      }
      continue;
    }
    cached_children.clear();
    for (auto c : t)
    {
      cached_children.push_back(cache.at(c));
    }

    // const arrays have children but don't need to be rebuilt
    // (they're constructed in a particular way anyway)
    cache[t] = cached_children.size() && !t->is_value()
                   ? make_term(t->get_op(), cached_children)
                   : t;
  }

  return cache.at(term);
}

TermVec AbsTermBuilder::substitute_terms(
    const TermVec & terms, const UnorderedTermMap & substitution_map) const
{
  TermVec res;
  res.reserve(terms.size());
  for (auto t : terms)
  {
    res.push_back(substitute(t, substitution_map));
  }
  return res;
}

Term AbsTermBuilder::cast_term(const Term & term, const Sort & sort) const
{
  Sort cur_sort = term->get_sort();
  if (cur_sort == sort)
  {
    // nothing to do
    return term;
  }
  else if (term->is_value())
  {
    return cast_value(*this, term, sort);
  }

  SortKind sk = sort->get_kind();
  SortKind cur_sk = cur_sort->get_kind();

  if (sk == SortKind::BV && cur_sk == SortKind::BOOL)
  {
    return make_term(Op::Ite, term, make_term(1, sort), make_term(0, sort));
  }
  else if (sk == SortKind::BOOL && cur_sk == SortKind::BV)
  {
    return make_term(Op::Equal, term, make_term(1, cur_sort));
  }
  else if (sk == SortKind::INT && cur_sk == SortKind::REAL)
  {
    return make_term(Op::To_Int, term);
  }
  else if (sk == SortKind::REAL && cur_sk == SortKind::INT)
  {
    return make_term(Op::To_Real, term);
  }
  else
  {
    throw NotImplementedException("Cannot interpret " + term->to_string()
                                  + " as " + sort->to_string());
  }
}

Term AbsTermBuilder::cast_op(const Op & op, const TermVec & terms) const
{
  if (op.check_sortedness(terms))
  {
    return make_term(op, terms);
  }

  Op::Kind op_kind = op.kind();

  // priority is turning bitvector operations to boolean operations
  // Heuristic, because boolector represents everything with bit-vector
  // operators, the most common scenario is turning bitvector ops to
  // boolean

  const auto * bool_bv_begin = std::begin(bool_bv_ops);
  const auto * bool_bv_end = std::end(bool_bv_ops);
  auto bool_is_po = [op_kind](const auto & ops) {
    return ops.first == op_kind;
  };
  auto bv_is_po = [op_kind](const auto & ops) { return ops.second == op_kind; };
  const auto * as_bool = std::find_if(bool_bv_begin, bool_bv_end, bv_is_po);
  const auto * as_bv = std::find_if(bool_bv_begin, bool_bv_end, bool_is_po);

  // case 1 -- bitvector to boolean op
  if (as_bool != bool_bv_end)
  {
    TermVec casted_children;
    casted_children.reserve(terms.size());
    Sort boolsort = make_sort(SortKind::BOOL);
    for (auto t : terms)
    {
      casted_children.push_back(cast_term(t, boolsort));
    }
    return make_term(as_bool->first, casted_children);
  }
  // case 2 -- boolean to bitvector op
  else if (as_bv != bool_bv_end)
  {
    TermVec casted_children;
    casted_children.reserve(terms.size());
    Sort bv1sort = make_sort(SortKind::BV, 1);
    for (auto t : terms)
    {
      casted_children.push_back(cast_term(t, bv1sort));
    }
    return make_term(as_bv->second, casted_children);
  }
  // case 3 -- cast all bit-vectors to booleans
  // a boolean operator that can't be converted to a bit-vector operator easily
  // (easily meaning by just switching the operator)
  else if (op_kind == Op::Implies)
  {
    TermVec casted_children;
    casted_children.reserve(terms.size());
    Sort boolsort = make_sort(SortKind::BOOL);
    for (auto t : terms)
    {
      casted_children.push_back(cast_term(t, boolsort));
    }
    return make_term(op_kind, casted_children);
  }
  // case 4 -- cast all booleans to bitvectors
  else if (op.theory() == Op::Theory::BITVECTORS)
  {
    TermVec casted_children;
    casted_children.reserve(terms.size());
    Sort bv1sort = make_sort(SortKind::BV, 1);
    for (auto t : terms)
    {
      if (t->get_sort()->get_kind() == SortKind::BOOL)
      {
        casted_children.push_back(cast_term(t, bv1sort));
      }
      else
      {
        // expecting a bit-vector
        casted_children.push_back(t);
      }
    }
    return make_term(op, casted_children);
  }
  // case 5 -- special case for Ite
  else if (op_kind == Op::Ite)
  {
    Sort boolsort = make_sort(SortKind::BOOL);
    Term cond = cast_term(terms[0], boolsort);

    Term ifbranch = terms[1];
    Term elsebranch = terms[2];

    SortKind ifsk = ifbranch->get_sort()->get_kind();
    SortKind elsesk = elsebranch->get_sort()->get_kind();
    if (ifsk == SortKind::INT && elsesk == SortKind::REAL)
    {
      // MathSAT and Yices2 make an integer-valued Real an Int, so an Ite
      // over Reals can have one branch of each; widen rather than truncate
      ifbranch = cast_term(ifbranch, elsebranch->get_sort());
    }
    else if (ifbranch->get_sort() != elsebranch->get_sort())
    {
      // arbitrarily deciding to cast to the ifbranch sort
      elsebranch = cast_term(elsebranch, ifbranch->get_sort());
    }

    return make_term(Op::Ite, cond, ifbranch, elsebranch);
  }
  // case 7 -- special case for ARRAY select
  else if (op_kind == Op::Select)
  {
    // assuming the array itself doesn't need to be casted
    // only the index
    // we have no support for or issue with that
    return make_term(
        Op::Select,
        terms[0],
        cast_term(terms[1], terms[0]->get_sort()->get_indexsort()));
  }
  // case 8 -- special case for ARRAY store
  else if (op_kind == Op::Store)
  {
    // assuming the array itself doesn't need to be casted
    // only the index
    // we have no support for or issue with that
    Sort arrsort = terms[0]->get_sort();
    return make_term(Op::Store,
                     terms[0],
                     cast_term(terms[1], arrsort->get_indexsort()),
                     cast_term(terms[2], arrsort->get_elemsort()));
  }
  // case 9 -- special case for FUNCTION
  else if (op_kind == Op::Apply)
  {
    Sort funsort = terms[0]->get_sort();
    // assuming the function itself does not need to be cast
    TermVec casted_children;
    casted_children.reserve(terms.size());
    casted_children.push_back(terms[0]);
    SortVec domain_sorts = funsort->get_domain_sorts();
    if (terms.size() != domain_sorts.size() + 1)
    {
      throw IncorrectUsageException("Can't apply " + terms[0]->to_string()
                                    + " of sort " + funsort->to_string()
                                    + " to " + std::to_string(terms.size() - 1)
                                    + " arguments");
    }
    for (std::size_t i = 1; i < terms.size(); ++i)
    {
      casted_children.push_back(cast_term(terms[i], domain_sorts[i - 1]));
    }
    return make_term(Op::Apply, casted_children);
  }
  // case 10 -- a quantifier, whose body is a bit-vector of width one in a
  // solver that aliases the two
  else if (op_kind == Op::Forall || op_kind == Op::Exists)
  {
    TermVec casted_children(terms.begin(), terms.end() - 1);
    casted_children.push_back(
        cast_term(terms.back(), make_sort(SortKind::BOOL)));
    return make_term(op, casted_children);
  }
  // default case
  else
  {
    std::string msg("Cannot cast this operation: (");
    msg += op.to_string();
    for (auto t : terms)
    {
      msg += " " + t->to_string();
    }
    msg += ")";
    throw NotImplementedException(msg);
  }
}

Term AbsTermBuilder::make_nary_term(const Op & op, const TermVec & terms) const
{
  std::size_t size = terms.size();
  if (size < 2)
  {
    throw IncorrectUsageException("Can't apply " + op.to_string() + " to "
                                  + std::to_string(size) + " terms.");
  }
  Term res;
  if (op.is_left_assoc())
  {
    res = terms[0];
    for (std::size_t i = 1; i < size; ++i)
    {
      res = make_term(op, res, terms[i]);
    }
  }
  else if (op.is_right_assoc())
  {
    res = terms[size - 1];
    for (std::size_t i = 1; i < size; ++i)
    {
      res = make_term(op, terms[size - 1 - i], res);
    }
  }
  else
  {
    TermVec conjuncts;
    if (op.is_chainable())
    {
      for (std::size_t i = 0; i + 1 < size; ++i)
      {
        conjuncts.push_back(make_term(op, terms[i], terms[i + 1]));
      }
    }
    else if (op.is_pairwise())
    {
      for (std::size_t i = 0; i < size; ++i)
      {
        for (std::size_t j = i + 1; j < size; ++j)
        {
          conjuncts.push_back(make_term(op, terms[i], terms[j]));
        }
      }
    }
    else
    {
      throw IncorrectUsageException("Can't apply " + op.to_string() + " to "
                                    + std::to_string(size) + " terms.");
    }
    res = conjuncts.size() == 1 ? conjuncts[0] : make_term(Op::And, conjuncts);
  }
  return res;
}

void AbsTermBuilder::check_quantifier_binders(const Op & op,
                                              const TermVec & terms)
{
  if (terms.size() < 2)
  {
    throw IncorrectUsageException(op.to_string()
                                  + " needs one or more params and a body");
  }
  for (std::size_t i = 0; i + 1 < terms.size(); ++i)
  {
    if (!terms[i]->is_param())
    {
      throw IncorrectUsageException(op.to_string() + " can only bind a param, "
                                    + "but got " + terms[i]->to_string());
    }
  }
}

}  // namespace smt
