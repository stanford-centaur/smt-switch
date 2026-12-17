enable_testing()

# The tests are C++17, the standard external users may build with while
# smt-switch itself is C++20, so that the headers they include are held to it.
set(CMAKE_CXX_STANDARD 17)

# Which solvers were built, and where. Read only by the tests, so
# defined only for them rather than for the whole project.
add_compile_definitions(${SOLVER_COMPILE_DEFINITIONS})

# The test sources are exempt from some warnings that GoogleTest itself triggers.
add_compile_options("$<$<COMPILE_LANGUAGE:CXX>:-Wno-global-constructors>")
add_compile_options("$<$<AND:$<COMPILE_LANGUAGE:CXX>,$<CXX_COMPILER_ID:GNU>>:-Wno-effc++>")

# The generic solver drives a solver's executable rather than the library the
# rest of the suite links, so it has to be found separately. A provisioned
# copy, or one given with --<solver>-dir, keeps it under the solver's root; a
# system-installed one has it on the PATH, which find_program searches after
# the hint. Leaves <variable> empty for test_paths.h when none is found, so
# that the tests can leave the solver out instead of failing; a path set with
# -D<VARIABLE> is used as given.
function(smt_switch_find_solver_binary enabled package name variable)
  if(NOT ${enabled})
    return()
  endif()
  find_program(${variable} NAMES ${name} HINTS "${${package}_ROOT}/bin")
  if(NOT ${variable})
    # rather than the <variable>-NOTFOUND find_program leaves
    set(${variable} "" PARENT_SCOPE)
    message(STATUS "No ${name} executable found, so the generic solver tests skip it")
  endif()
endfunction()

smt_switch_find_solver_binary(BUILD_BITWUZLA Bitwuzla bitwuzla BITWUZLA_BINARY)
smt_switch_find_solver_binary(BUILD_BTOR Boolector boolector BOOLECTOR_BINARY)
smt_switch_find_solver_binary(BUILD_CVC5 cvc5 cvc5 CVC5_BINARY)
smt_switch_find_solver_binary(BUILD_MSAT MathSAT mathsat MATHSAT_BINARY)
smt_switch_find_solver_binary(BUILD_YICES2 Yices2 yices-smt2 YICES2_BINARY)
smt_switch_find_solver_binary(BUILD_Z3 Z3 z3 Z3_BINARY)

# The paths reach the tests through a generated header rather than compile
# definitions, which CMake drops when they contain a #. The header holds them
# as raw string literals, which take any text but their own terminator.
set(SMTLIB_TEST_RESOURCE_DIR "${CMAKE_CURRENT_SOURCE_DIR}/smt2")
foreach(
  path_variable
  SMTLIB_TEST_RESOURCE_DIR
  BITWUZLA_BINARY
  BOOLECTOR_BINARY
  CVC5_BINARY
  MATHSAT_BINARY
  YICES2_BINARY
  Z3_BINARY
)
  string(FIND "${${path_variable}}" ")path\"" terminator)
  if(NOT terminator EQUAL -1)
    message(
      FATAL_ERROR
      "The tests cannot use ${${path_variable}} because it contains the "
      "sequence )path\". Move it to a path that does not contain this "
      "sequence, or configure without the tests (--without-tests or "
      "-DBUILD_TESTS=OFF)."
    )
  endif()
endforeach()
configure_file(test_paths.h.in test_paths.h @ONLY)
include_directories("${CMAKE_CURRENT_BINARY_DIR}")

option(SYSTEM_GTEST "Should we try to use the system GTest" ON)
if(SYSTEM_GTEST)
  find_package(GTest 1.14 CONFIG)
else()
  set(GTest_FOUND FALSE)
endif()

if(NOT GTest_FOUND)
  include(FetchContent)
  set(INSTALL_GTEST OFF)
  # Give extracted files the time of extraction, so that changing the URL
  # rebuilds GoogleTest. CMake before 3.24 has neither the policy nor the
  # DOWNLOAD_EXTRACT_TIMESTAMP option.
  if(POLICY CMP0135)
    cmake_policy(SET CMP0135 NEW)
  endif()
  FetchContent_Declare(
    googletest
    URL "https://github.com/google/googletest/archive/refs/tags/v1.18.0.tar.gz"
    URL_HASH "SHA256=6e3191c1455468b3fc35a417fb565c1c5071aee1b7e7f85e30cf48a98d37d8b5"
  )
  # GoogleTest is added below as a subdirectory and would inherit this
  # directory's warning flags, which it does not build clean under.
  smt_switch_drop_warning_options(original_options)
  FetchContent_MakeAvailable(googletest)
  set_directory_properties(PROPERTIES COMPILE_OPTIONS "${original_options}")
endif()

# Names enumerators in test case names, for enums without a printer that
# gives valid GoogleTest names
include(FetchContent)
FetchContent_Declare(
  magic_enum
  URL "https://github.com/Neargye/magic_enum/archive/refs/tags/v0.9.7.tar.gz"
  URL_HASH "SHA256=b403d3dad4ef542fdc3024fa37d3a6cedb4ad33c72e31b6d9bab89dcaf69edf7"
)
FetchContent_MakeAvailable(magic_enum)
# Its header does not build clean under the tests' warning flags. CMake
# before 3.25 has no SYSTEM option for FetchContent_Declare.
get_target_property(magic_enum_includes magic_enum INTERFACE_INCLUDE_DIRECTORIES)
set_target_properties(
  magic_enum
  PROPERTIES INTERFACE_SYSTEM_INCLUDE_DIRECTORIES "${magic_enum_includes}"
)

# Static, because a shared library would carry its own copy of a static
# GTest, and the tests would work only while the linker happens to resolve
# their GTest symbols to that copy rather than to a second one.
add_library(exec-utils STATIC "${PROJECT_SOURCE_DIR}/tests/exec_utils.cpp")
target_include_directories(exec-utils PUBLIC "${CMAKE_CURRENT_SOURCE_DIR}")
target_link_libraries(exec-utils PRIVATE GTest::gmock)

# Gives the tests smt-switch and the backends to link. When those are
# static, this is a shared library holding them whole, so that the solvers
# are linked once rather than into every test. Linking the archives instead
# would pull in only what something in the library uses, and each test
# would then need a second copy for the rest. Otherwise it only links them.
get_target_property(_smt_switch_type smt-switch TYPE)
if(_smt_switch_type STREQUAL "STATIC_LIBRARY")
  add_library(test-solvers SHARED $<TARGET_OBJECTS:smt-switch>)
  foreach(_backend IN LISTS SOLVER_BACKEND_LIBS)
    target_sources(test-solvers PRIVATE $<TARGET_OBJECTS:${_backend}>)
  endforeach()
  target_link_libraries(test-solvers PRIVATE ${SOLVER_BACKEND_LIBS} Threads::Threads)
  target_include_directories(
    test-solvers
    PUBLIC $<TARGET_PROPERTY:smt-switch,INTERFACE_INCLUDE_DIRECTORIES>
  )
  target_compile_features(test-solvers PUBLIC cxx_std_17)
else()
  add_library(test-solvers INTERFACE)
  target_link_libraries(test-solvers INTERFACE smt-switch ${SOLVER_BACKEND_LIBS})
endif()

# add solver-specific test directories

if(BUILD_BITWUZLA)
  add_subdirectory(bzla)
endif()

if(BUILD_BTOR)
  add_subdirectory(btor)
endif()

if(BUILD_CVC5)
  add_subdirectory(cvc5)
endif()

if(BUILD_MSAT)
  add_subdirectory(msat)
endif()

if(BUILD_YICES2)
  add_subdirectory(yices2)
endif()

if(BUILD_Z3)
  add_subdirectory(z3)
endif()

add_subdirectory(portfolio)

# general tests

# The helpers for tests over solvers. The backend tests that link a backend
# directly use exec-utils alone, because test-solvers would give them the
# backend a second time.
add_library(
  testing-utils
  STATIC
  "${PROJECT_SOURCE_DIR}/tests/available_solvers.cpp"
  "${PROJECT_SOURCE_DIR}/tests/solver_test.cpp"
  "${PROJECT_SOURCE_DIR}/tests/term_utils.cpp"
)
target_include_directories(testing-utils PUBLIC "${CMAKE_CURRENT_SOURCE_DIR}")
target_link_libraries(testing-utils PUBLIC test-solvers GTest::gtest)

macro(switch_add_test name)
  add_executable(${name} "${PROJECT_SOURCE_DIR}/tests/${name}.cpp")
  target_link_libraries(${name} PRIVATE testing-utils)
  target_link_libraries(${name} PRIVATE GTest::gtest_main)
  add_test(NAME ${name}_test COMMAND ${name})
endmacro()

switch_add_test(test-array)
switch_add_test(test-bv)
switch_add_test(test-disjointset)
switch_add_test(test-dt)
switch_add_test(test-generic-solver)
switch_add_test(test-generic-sort)
switch_add_test(test-generic-term)
switch_add_test(test-int)
switch_add_test(test-itp)
switch_add_test(test-logging-solver)
switch_add_test(test-op-definitions)
switch_add_test(test-op-round-trip)
switch_add_test(test-printing)
switch_add_test(test-real)
switch_add_test(test-sorting-network)
switch_add_test(test-str)
switch_add_test(test-term-translation)
switch_add_test(test-time-limit)
switch_add_test(test-unsat-core)
switch_add_test(test-unsat-core-reducer)
switch_add_test(test-variadic-ops)

target_link_libraries(test-dt PRIVATE GTest::gmock)
target_link_libraries(test-generic-sort PRIVATE GTest::gmock)
target_link_libraries(test-printing PRIVATE exec-utils)

# Linked to a shared libsmt-switch alone, so that every backend it reaches
# is one that create_solver loaded. A static one is linked with them all.
add_executable(test-solver-factory "${PROJECT_SOURCE_DIR}/tests/test-solver-factory.cpp")
if(_smt_switch_type STREQUAL "STATIC_LIBRARY")
  target_link_libraries(test-solver-factory PRIVATE test-solvers)
else()
  target_link_libraries(test-solver-factory PRIVATE smt-switch)
endif()
target_link_libraries(test-solver-factory PRIVATE GTest::gtest_main)
add_test(NAME test-solver-factory_test COMMAND test-solver-factory)

if(BUILD_SMTLIB_READER)
  switch_add_test(test-smtlib-reader)
  target_link_libraries(test-smtlib-reader PRIVATE smt-switch-smtlib)
endif()

add_subdirectory(unit)
