/*!
 * \file z3-classes.cpp
 * \brief Tests that the Z3 backend hands out its own datatype classes
 * \author Áron Ricardo Perez-Lopez
 * \date 2026
 * \copyright See the LICENSE file in the top-level source directory.
 */
#include <gtest/gtest.h>

#include <memory>
#include <string>

#include "smt-switch/datatype.h"
#include "smt-switch/smt_defs.h"
#include "smt-switch/solver.h"
#include "smt-switch/sort.h"
#include "smt-switch/z3_datatype.h"
#include "smt-switch/z3_factory.h"

namespace smt::tests {

namespace {

TEST(Z3Classes, DatatypeClassesAreZ3s)
{
  SmtSolver s = Z3SolverFactory::create(false);
  DatatypeConstructorDecl cons = s->make_datatype_constructor_decl("c");
  DatatypeDecl decl = s->make_datatype_decl("D");
  s->add_constructor(decl, cons);
  Sort dt = s->make_sort(decl);

  EXPECT_NE(std::dynamic_pointer_cast<Z3DatatypeConstructorDecl>(cons),
            nullptr);
  EXPECT_NE(std::dynamic_pointer_cast<Z3DatatypeDecl>(decl), nullptr);
  EXPECT_NE(std::dynamic_pointer_cast<Z3Datatype>(dt->get_datatype()), nullptr);
}

}  // namespace

}  // namespace smt::tests
