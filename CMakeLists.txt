cmake_minimum_required(VERSION 3.16)

# Name each library once on the link line for linkers that do not need
# repeats, such as Apple's, which warns about them.
if(POLICY CMP0156)
  cmake_policy(SET CMP0156 NEW)
endif()
# Keep the first occurrence of a static library when dropping repeats.
if(POLICY CMP0179)
  cmake_policy(SET CMP0179 NEW)
endif()

project(smt-switch)

# C++20 unless -DCMAKE_CXX_STANDARD= asks for more, older is refused. The
# installed headers stay C++17, which smt-switch requires of external users.
set(cxx_standards_too_old 98 11 14 17)
if(NOT DEFINED CMAKE_CXX_STANDARD)
  set(CMAKE_CXX_STANDARD 20)
elseif(CMAKE_CXX_STANDARD IN_LIST cxx_standards_too_old)
  message(FATAL_ERROR "smt-switch is C++20; CMAKE_CXX_STANDARD is ${CMAKE_CXX_STANDARD}")
endif()
set(CMAKE_CXX_STANDARD_REQUIRED ON)
set(CMAKE_CXX_EXTENSIONS OFF)
set(CMAKE_EXPORT_COMPILE_COMMANDS ON)
set(CMAKE_INSTALL_MESSAGE LAZY)
set(CMAKE_POSITION_INDEPENDENT_CODE ON)

list(APPEND CMAKE_MODULE_PATH "${PROJECT_SOURCE_DIR}/cmake")

# Defined for every file smt-switch compiles. The core headers mark themselves
# IWYU-private only when this is undefined, so external users are steered to
# "smt-switch/smt.h" while smt-switch's own files, which smt.h itself includes,
# may include each header directly.
add_compile_definitions(SMT_SWITCH_INTERNAL)

# Everyone is told, only a build that asks is stopped. What an umbrella covers
# changes between compiler releases, so a warning arriving with a newer
# compiler should leave an ordinary source build compiling and merely a little
# noisier; it takes configure.sh --strict to turn the same warning into an
# error.
option(SMT_SWITCH_STRICT "Treat compiler warnings as errors" OFF)
include(CompilerWarnings)

########################### Identify the current version ########################
# Function to parse and validate a version string
# Returns TRUE if valid, FALSE otherwise
function(parse_version_string VERSION_STR)
  # Remove 'v' prefix if present
  if(VERSION_STR MATCHES "^v(.*)")
    set(VERSION_STR ${CMAKE_MATCH_1})
  endif()

  # Check if the version matches semantic versioning format
  if(VERSION_STR MATCHES "^([0-9]+)\\.([0-9]+)\\.([0-9]+)$")
    # Set version components in parent scope
    set(PARSED_VERSION "${CMAKE_MATCH_1}.${CMAKE_MATCH_2}.${CMAKE_MATCH_3}" PARENT_SCOPE)
    return()
  endif()

  # If we get here, version string was invalid
  set(PARSED_VERSION "" PARENT_SCOPE)
endfunction()

# Look up the current version in the VERSION file
file(STRINGS "${PROJECT_SOURCE_DIR}/VERSION" VERSION_LINES)
# Process lines until we find a non-comment line and assume that's the version
foreach(LINE IN LISTS VERSION_LINES)
  # Skip empty lines and comments
  if(LINE AND NOT LINE MATCHES "^[ ]*#")
    parse_version_string("${LINE}")
    if(PARSED_VERSION)
      message(STATUS "Using version from VERSION file: ${PARSED_VERSION}")
      project(${PROJECT_NAME} VERSION ${PARSED_VERSION})
      break()
    endif()
  endif()
endforeach()

if(NOT PARSED_VERSION)
  message(FATAL_ERROR "Could not determine valid version from VERSION file")
endif()

# - PROJECT_VERSION: Full version string
# - PROJECT_VERSION_MAJOR: Major version component
# - PROJECT_VERSION_MINOR: Minor version component
# - PROJECT_VERSION_PATCH: Patch version component
message(STATUS "Project version set to: ${PROJECT_VERSION}")

# Defines smt_switch_check_library_versions(), used further down.
include(Helpers)

# Defines SMT_SWITCH_DEPS_DIR, which the roots below are relative to, and
# smt_switch_provision_if_missing(), used further down. Included before the
# roots so that moving the dependency tree moves both together.
include(ProvisionDeps)

# Each dependency installs into its own prefix under SMT_SWITCH_DEPS_DIR.
# Point each package at its own prefix rather than putting them all on
# CMAKE_PREFIX_PATH: a root is scoped to one package, so a dependency can no
# longer shadow an unrelated system library.
#
# These are only defaults, and a package installed where find_package would
# look anyway wins over them. A root passed on the command line replaces the
# default, and then the package has to be there. The third argument names
# the variable that records where each package was found, and the fourth
# the configure.sh flag that sets the root; flex has none.
smt_switch_dependency_root(BISON bison BISON_EXECUTABLE --bison-dir)
smt_switch_dependency_root(Bitwuzla bitwuzla Bitwuzla_bitwuzla_LIBRARY --bitwuzla-dir)
smt_switch_dependency_root(Boolector boolector Boolector_DIR --boolector-dir)
smt_switch_dependency_root(FLEX flex FLEX_EXECUTABLE)
smt_switch_dependency_root(MathSAT mathsat MathSAT_LIBRARY --mathsat-dir)
smt_switch_dependency_root(Yices2 yices2 Yices2_LIBRARY --yices2-dir)
smt_switch_dependency_root(Z3 z3 Z3_DIR --z3-dir)
smt_switch_dependency_root(cvc5 cvc5 cvc5_DIR --cvc5-dir)

if(NOT DEFINED SMT_SWITCH_LIB_TYPE)
  set(SMT_SWITCH_LIB_TYPE SHARED)
endif()

# The run path that finds a library in the same directory as what loads it
if(APPLE)
  set(SMT_SWITCH_RPATH_ORIGIN "@loader_path")
else()
  set(SMT_SWITCH_RPATH_ORIGIN "$ORIGIN")
endif()

# Where the exported package goes. Each backend installs its own export set
# there, so that a consumer asking for one solver does not have to have the
# others installed as well.
set(SMT_SWITCH_CMAKE_DIR lib/cmake/SmtSwitch)

set(INCLUDE_DIRS "${PROJECT_SOURCE_DIR}/include")
set(
  SOURCES
  "${PROJECT_SOURCE_DIR}/src/cnf.cpp"
  "${PROJECT_SOURCE_DIR}/src/datatype.cpp"
  "${PROJECT_SOURCE_DIR}/src/disjoint_set.cpp"
  "${PROJECT_SOURCE_DIR}/src/exceptions.cpp"
  "${PROJECT_SOURCE_DIR}/src/generic_datatype.cpp"
  "${PROJECT_SOURCE_DIR}/src/generic_solver.cpp"
  "${PROJECT_SOURCE_DIR}/src/generic_sort.cpp"
  "${PROJECT_SOURCE_DIR}/src/generic_term.cpp"
  "${PROJECT_SOURCE_DIR}/src/identity_walker.cpp"
  "${PROJECT_SOURCE_DIR}/src/interpolator.cpp"
  "${PROJECT_SOURCE_DIR}/src/tree_walker.cpp"
  "${PROJECT_SOURCE_DIR}/src/logging_datatype.cpp"
  "${PROJECT_SOURCE_DIR}/src/logging_sort.cpp"
  "${PROJECT_SOURCE_DIR}/src/logging_term.cpp"
  "${PROJECT_SOURCE_DIR}/src/logging_solver.cpp"
  "${PROJECT_SOURCE_DIR}/src/name_utils.cpp"
  "${PROJECT_SOURCE_DIR}/src/numeral_utils.cpp"
  "${PROJECT_SOURCE_DIR}/src/ops.cpp"
  "${PROJECT_SOURCE_DIR}/src/option_utils.cpp"
  "${PROJECT_SOURCE_DIR}/src/printing_interpolator.cpp"
  "${PROJECT_SOURCE_DIR}/src/printing_solver.cpp"
  "${PROJECT_SOURCE_DIR}/src/portfolio_solver.cpp"
  "${PROJECT_SOURCE_DIR}/src/process_utils.cpp"
  "${PROJECT_SOURCE_DIR}/src/result.cpp"
  "${PROJECT_SOURCE_DIR}/src/solver.cpp"
  "${PROJECT_SOURCE_DIR}/src/solver_enums.cpp"
  "${PROJECT_SOURCE_DIR}/src/solver_factory.cpp"
  "${PROJECT_SOURCE_DIR}/src/solver_utils.cpp"
  "${PROJECT_SOURCE_DIR}/src/sort_inference.cpp"
  "${PROJECT_SOURCE_DIR}/src/sort.cpp"
  "${PROJECT_SOURCE_DIR}/src/sorting_network.cpp"
  "${PROJECT_SOURCE_DIR}/src/substitution_walker.cpp"
  "${PROJECT_SOURCE_DIR}/src/term.cpp"
  "${PROJECT_SOURCE_DIR}/src/term_analysis.cpp"
  "${PROJECT_SOURCE_DIR}/src/term_builder.cpp"
  "${PROJECT_SOURCE_DIR}/src/term_hashtable.cpp"
  "${PROJECT_SOURCE_DIR}/src/term_translator.cpp"
  "${PROJECT_SOURCE_DIR}/src/text_utils.cpp"
  "${PROJECT_SOURCE_DIR}/src/unsat_core_reducer.cpp"
)

add_library(smt-switch "${SMT_SWITCH_LIB_TYPE}" ${SOURCES})
add_library(SmtSwitch::smt-switch ALIAS smt-switch)
target_include_directories(
  smt-switch
  PUBLIC "$<BUILD_INTERFACE:${INCLUDE_DIRS}>" $<INSTALL_INTERFACE:include>
)
# States the floor for everything that includes these headers. Unlike
# CMAKE_CXX_STANDARD, it reaches external users through the exported target.
target_compile_features(smt-switch PUBLIC cxx_std_17)

set(THREADS_PREFER_PTHREAD_FLAG True)
find_package(Threads)
target_link_libraries(smt-switch PRIVATE Threads::Threads)

# Where pipe2 is missing, as on macOS, backend::Pipe sets close-on-exec
# after opening the pipe instead.
include(CheckCXXSymbolExists)
include(CMakePushCheckState)
cmake_push_check_state(RESET)
set(CMAKE_REQUIRED_QUIET TRUE)
check_cxx_symbol_exists(pipe2 "fcntl.h;unistd.h" SMT_SWITCH_HAVE_PIPE2)
cmake_pop_check_state()
if(SMT_SWITCH_HAVE_PIPE2)
  target_compile_definitions(smt-switch PRIVATE SMT_SWITCH_HAVE_PIPE2)
endif()

# Declared together rather than beside the blocks that build them, so that
# the whole set is settled before any of it is acted on.
option(BUILD_PYTHON_BINDINGS "Build Python bindings")
option(BUILD_TESTS "Should we build the test suite" ON)
option(BUILD_BITWUZLA "Should we build the libraries for bitwuzla" OFF)
option(BUILD_BTOR "Should we build the libraries for boolector" OFF)
option(BUILD_CVC5 "Should we build the libraries for cvc5" OFF)
option(BUILD_MSAT "Should we build the libraries for mathsat" OFF)
option(BUILD_YICES2 "Should we build the libraries for yices2" OFF)
option(BUILD_Z3 "Should we build the libraries for z3" OFF)
option(BUILD_SMTLIB_READER "Should we build the SMT-LIB reader" OFF)

if(BUILD_BTOR)
  smt_switch_provision_if_missing(Boolector boolector)
  # Boolector installs only boolector.h and btortypes.h, but boolector_term.h
  # needs btorcore.h, btornode.h and utils/btornodeiter.h, so the backend
  # needs the source tree in addition to the installed package.
  if(DEFINED CACHE{Boolector_SOURCE_DIR})
    # A PATH, so that a relative value is made absolute as a root is.
    set(Boolector_SOURCE_DIR "" CACHE PATH "Boolector source tree")
  elseif(NOT DEFINED Boolector_SOURCE_DIR)
    set(Boolector_SOURCE_DIR "${Boolector_ROOT}/src/boolector")
  endif()
  if(NOT EXISTS "${Boolector_SOURCE_DIR}/src/btorcore.h")
    message(
      FATAL_ERROR
      "Boolector_SOURCE_DIR (--boolector-src-dir) is ${Boolector_SOURCE_DIR}, "
      "which does not hold Boolector's source tree."
    )
  endif()
  add_subdirectory(btor)
  smt_switch_record_root(Boolector)
  list(APPEND SOLVER_BACKEND_LIBS smt-switch-btor)
  list(APPEND SOLVER_COMPILE_DEFINITIONS BUILD_BTOR BOOLECTOR_ROOT=${Boolector_ROOT})
endif()
if(BUILD_BITWUZLA)
  smt_switch_provision_if_missing(Bitwuzla bitwuzla)
  add_subdirectory(bitwuzla)
  smt_switch_record_root(Bitwuzla)
  list(APPEND SOLVER_BACKEND_LIBS smt-switch-bitwuzla)
  list(APPEND SOLVER_COMPILE_DEFINITIONS BUILD_BITWUZLA BITWUZLA_ROOT=${Bitwuzla_ROOT})
  if(SMT_SWITCH_BITWUZLA_HAS_INTERPOLANTS)
    list(APPEND SOLVER_COMPILE_DEFINITIONS SMT_SWITCH_BITWUZLA_HAS_INTERPOLANTS)
  endif()
  if(NOT SMT_SWITCH_BITWUZLA_HEADER_STANDS_ALONE)
    list(APPEND SOLVER_COMPILE_DEFINITIONS SMT_SWITCH_BITWUZLA_NEEDS_CSTDINT)
  endif()
endif()
if(BUILD_CVC5)
  smt_switch_provision_if_missing(cvc5 cvc5)
  add_subdirectory(cvc5)
  smt_switch_record_root(cvc5)
  list(APPEND SOLVER_BACKEND_LIBS smt-switch-cvc5)
  list(APPEND SOLVER_COMPILE_DEFINITIONS BUILD_CVC5 CVC5_ROOT=${cvc5_ROOT})
endif()
if(BUILD_MSAT)
  # Never provisioned. MathSAT is under a custom licence that does not let us
  # fetch it on a user's behalf, so it is the one solver that still has to be
  # installed by hand.
  find_package(MathSAT QUIET)
  smt_switch_check_root(MathSAT)
  if(NOT MathSAT_FOUND)
    message(
      FATAL_ERROR
      "MathSAT was not found, and its licence does not permit downloading it "
      "for you. See the MathSAT section of the README for how to obtain it, "
      "or point --mathsat-dir at an existing installation."
    )
  endif()
  add_subdirectory(msat)
  smt_switch_record_root(MathSAT)
  list(APPEND SOLVER_BACKEND_LIBS smt-switch-msat)
  list(APPEND SOLVER_COMPILE_DEFINITIONS BUILD_MSAT MATHSAT_ROOT=${MathSAT_ROOT})
endif()
if(BUILD_YICES2)
  smt_switch_provision_if_missing(Yices2 yices2)
  add_subdirectory(yices2)
  smt_switch_record_root(Yices2)
  list(APPEND SOLVER_BACKEND_LIBS smt-switch-yices2)
  list(APPEND SOLVER_COMPILE_DEFINITIONS BUILD_YICES2 YICES2_ROOT=${Yices2_ROOT})
endif()
if(BUILD_Z3)
  # Z3 5.3 and later can install a shared and a static libz3 side by side,
  # and hand out the shared one unless asked otherwise.
  set(SMT_SWITCH_Z3_FIND_ARGS "")
  if(SMT_SWITCH_LIB_TYPE STREQUAL "STATIC")
    set(SMT_SWITCH_Z3_FIND_ARGS COMPONENTS static)
  endif()
  smt_switch_provision_if_missing(Z3 z3 ${SMT_SWITCH_Z3_FIND_ARGS})
  list(APPEND SOLVER_COMPILE_DEFINITIONS BUILD_Z3 Z3_ROOT=${Z3_ROOT})
  add_subdirectory(z3)
  smt_switch_record_root(Z3)
  list(APPEND SOLVER_BACKEND_LIBS smt-switch-z3)
endif()

# cvc5 and Yices2 can both link LibPoly
if(BUILD_CVC5 AND BUILD_YICES2 AND Yices2_POLY_LIBRARY)
  smt_switch_check_library_versions(
    Yices2_POLY_LIBRARY
    cvc5_POLY_LIBRARY
    NAME LibPoly
    HEADER poly/version.h
    VERSION_MACRO LIBPOLY_VERSION
  )
endif()

# create_solver. The backends link libsmt-switch, so a shared one loads
# them when asked, looking beside itself first; the build tree keeps them
# there as an installation does. A static one refers to the backends this
# build has directly, and is linked with them only here: the installed
# package adds them itself, because its export cannot name another export
# set's targets.
if(SMT_SWITCH_LIB_TYPE STREQUAL "SHARED")
  target_compile_definitions(
    smt-switch
    PRIVATE
      SMT_SWITCH_LOAD_BACKENDS
      SMT_SWITCH_LIBRARY_PREFIX="${CMAKE_SHARED_LIBRARY_PREFIX}"
      SMT_SWITCH_LIBRARY_SUFFIX="${CMAKE_SHARED_LIBRARY_SUFFIX}"
  )
  target_link_libraries(smt-switch PRIVATE ${CMAKE_DL_LIBS})
  if(SOLVER_BACKEND_LIBS)
    set_target_properties(
      ${SOLVER_BACKEND_LIBS}
      PROPERTIES LIBRARY_OUTPUT_DIRECTORY "${CMAKE_CURRENT_BINARY_DIR}"
    )
  endif()
else()
  foreach(lib IN LISTS SOLVER_BACKEND_LIBS)
    string(REPLACE "smt-switch-" "" backend "${lib}")
    string(TOUPPER "${backend}" backend)
    target_compile_definitions(smt-switch PRIVATE SMT_SWITCH_STATIC_BACKEND_${backend})
  endforeach()
  # PUBLIC, because a private dependency of a static library passes on its
  # libraries but not where to find them, which Bitwuzla needs
  target_link_libraries(smt-switch PUBLIC "$<BUILD_INTERFACE:${SOLVER_BACKEND_LIBS}>")
endif()

if(BUILD_SMTLIB_READER)
  add_subdirectory(smtlib)
endif()

if(BUILD_PYTHON_BINDINGS)
  add_subdirectory(python)
endif()
if(BUILD_TESTS)
  # build testing infrastructure
  enable_testing()
  # Add tests subdirectory
  # The CMakeLists.txt file there sets up googletest
  # and builds all the parametrized tests
  add_subdirectory(tests)
endif()

# Installed, a shared backend or reader finds libsmt-switch beside it,
# wherever both went, and a backend its solver where it was linked from.
if(SMT_SWITCH_LIB_TYPE STREQUAL "SHARED")
  set(shared_libraries smt-switch ${SOLVER_BACKEND_LIBS})
  if(BUILD_SMTLIB_READER)
    list(APPEND shared_libraries smt-switch-smtlib)
  endif()
  set_target_properties(
    ${shared_libraries}
    PROPERTIES INSTALL_RPATH "${SMT_SWITCH_RPATH_ORIGIN}" INSTALL_RPATH_USE_LINK_PATH ON
  )
endif()

# install smt-switch
install(TARGETS smt-switch EXPORT SmtSwitchTargets DESTINATION lib)
# install public headers
install(DIRECTORY "${PROJECT_SOURCE_DIR}/include/" DESTINATION include)

######################### Install the CMake package ############################
include(CMakePackageConfigHelpers)

# The component names are the backend suffixes, and smtlib for the SMT-LIB
# reader, so that a consumer writes find_package(SmtSwitch COMPONENTS cvc5)
# rather than naming a library. Each installed its own export set; this is
# the list of the ones that exist, so that asking for one this build did not
# produce fails in find_package rather than at link time.
set(SMT_SWITCH_AVAILABLE_COMPONENTS "")
foreach(lib IN LISTS SOLVER_BACKEND_LIBS)
  string(REPLACE "smt-switch-" "" component "${lib}")
  list(APPEND SMT_SWITCH_AVAILABLE_COMPONENTS "${component}")
endforeach()
if(BUILD_SMTLIB_READER)
  list(APPEND SMT_SWITCH_AVAILABLE_COMPONENTS smtlib)
endif()

install(EXPORT SmtSwitchTargets NAMESPACE SmtSwitch:: DESTINATION "${SMT_SWITCH_CMAKE_DIR}")

configure_package_config_file(
  "${PROJECT_SOURCE_DIR}/cmake/SmtSwitchConfig.cmake.in"
  "${CMAKE_CURRENT_BINARY_DIR}/SmtSwitchConfig.cmake"
  INSTALL_DESTINATION "${SMT_SWITCH_CMAKE_DIR}"
)

# SameMinorVersion because a minor bump is what this project uses to signal an
# interface change; a patch release stays compatible.
write_basic_package_version_file(
  "${CMAKE_CURRENT_BINARY_DIR}/SmtSwitchConfigVersion.cmake"
  COMPATIBILITY SameMinorVersion
)

install(
  FILES
    "${CMAKE_CURRENT_BINARY_DIR}/SmtSwitchConfig.cmake"
    "${CMAKE_CURRENT_BINARY_DIR}/SmtSwitchConfigVersion.cmake"
  DESTINATION "${SMT_SWITCH_CMAKE_DIR}"
)

# find_dependency runs on the consumer's machine, so the modules that locate
# the solvers have to travel with the package, each only with a backend that
# needs it. GMP's and MPFR's go with every package, as which solvers link them
# varies with how each was built. The remaining modules in cmake/ are only
# used while building smt-switch.
set(installed_find_modules FindGMP.cmake FindMPFR.cmake)
if(BUILD_BITWUZLA)
  list(APPEND installed_find_modules FindBitwuzla.cmake)
endif()
if(BUILD_CVC5)
  list(APPEND installed_find_modules Findcvc5.cmake)
endif()
if(BUILD_MSAT)
  list(APPEND installed_find_modules FindMathSAT.cmake)
endif()
if(BUILD_YICES2)
  list(APPEND installed_find_modules FindYices2.cmake)
endif()
list(TRANSFORM installed_find_modules PREPEND "${PROJECT_SOURCE_DIR}/cmake/")
install(FILES ${installed_find_modules} DESTINATION "${SMT_SWITCH_CMAKE_DIR}")

# uninstall target
# copied from https://gitlab.kitware.com/cmake/community/wikis/FAQ#can-i-do-make-uninstall-with-cmake
if(NOT TARGET uninstall)
  configure_file(
    "${CMAKE_CURRENT_SOURCE_DIR}/cmake_uninstall.cmake.in"
    "${CMAKE_CURRENT_BINARY_DIR}/cmake_uninstall.cmake"
    IMMEDIATE
    @ONLY
  )

  add_custom_target(
    uninstall
    COMMAND ${CMAKE_COMMAND} -P ${CMAKE_CURRENT_BINARY_DIR}/cmake_uninstall.cmake
  )
endif()
