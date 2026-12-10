#[=======================================================================[.rst:
CompilerWarnings
----------------

Turns on every warning both compilers offer that this tree can act on.

One list serves GCC and clang.  A flag reaches the compiler only if the compiler
lists it as accepted and does not then refuse it for C++, as GCC does for some
flags it lists.

A flag is not listed when a group in the list turns it on in both compilers, or
when it is on by default in a ``-std=c++17`` build in every release from those
CI builds with to each compiler's development branch.  A release that turns a
default off is taken to have a reason.  Both are judged from each compiler's
option and diagnostic definitions: GCC's ``-Q --help=warnings`` prints its table
before the defaults that depend on the standard are set, and ``diagtool
show-enabled`` leaves out extension warnings that a group turns on.

The note after each flag is the compiler's own description of it, GCC's where
GCC has the flag and otherwise clang's message with its placeholders named
``X``, ``Y``, ``Z``; groups are described by hand.

``-Werror`` is added when ``SMT_SWITCH_STRICT`` is on, which ``configure.sh
--strict`` sets; the option is declared beside the ``include()`` in the
top-level ``CMakeLists.txt``.

Omissions
^^^^^^^^^

A flag is also left out when:

- it reports what an older standard would reject or read differently: the
  ``-Wpre-c++NN-compat`` family for NN up to 20, the ``-Wc++NN-compat`` family
  and the ``-Wc++NN-extensions`` flags for NN up to 17 (c++0x, c++1y and c++1z
  included), and any other flag that fires only under an older standard, such
  as ``-Wlong-long``; the ``-Wc++20-`` flags stay for the tests, which are
  built as C++17 to model how external users' code includes the headers;
- it cannot fire in this tree: warnings for other languages (C, Objective-C,
  OpenMP, OpenACC, CUDA, HIP, OpenCL, SYCL), other targets, MSVC compatibility,
  clang modules, nullability attributes and precompiled headers; GCC's
  ``-Wanalyzer-`` family, silent without ``-fanalyzer``; and flags with no
  diagnostic behind them on either compiler (GCC's "Does nothing", clang's
  empty groups);
- it can only be cleared with a vendor attribute: the ``-Wsuggest-attribute=``
  family, ``-Wmissing-format-attribute``, ``-Wmissing-noescape``,
  ``-Wlifetime-safety-all`` and its ``-suggestions`` variants, and
  ``-Wmissing-noreturn``, which also wants ``[[noreturn]]`` on virtual
  functions, binding every override;
- it enforces a style this tree does not follow, or reports no defect:
  ``-Wnamespaces``, ``-Wtemplates``, ``-Waggregate-return``,
  ``-Wmultiple-inheritance`` and ``-Wvirtual-inheritance`` (restricted C++
  subsets); ``-Wpadded`` and ``-Winline`` (layout and inlining choices);
  ``-Wsign-promo`` (overload resolution the standard requires);
  ``-Wswitch-default`` (contradicts ``-Wcovered-switch-default``) and
  ``-Wswitch-enum`` (every enumerator even where a switch picks out a few);
  ``-Wsuggest-final-methods`` and ``-Wsuggest-final-types`` (judged per file,
  so they ask for ``final`` on bases meant to be derived from);
- it does not fit how this tree is built: ``-Wabi`` (GCC refuses it without a
  version), ``-Wabi-tag`` (for shipping both libstdc++ ABIs) and
  ``-Wpoison-system-directories`` (reports where Homebrew installs headers).

Flags about newer standards stay, as do those for modes a build here could turn
on: coverage, profile-use and ``-flto``.

Spellings and levels
^^^^^^^^^^^^^^^^^^^^

Of two spellings for one warning, the one both compilers accept is listed,
otherwise clang's canonical name, which it prints after the diagnostic.  GCC
names its synonyms under ``-Q --help=warnings``; in clang's
``DiagnosticGroups.inc`` a group with no diagnostics of its own and a single
subgroup is an alias for it.

A flag taking a level is asked for the level that reports the most, unless its
note says otherwise; ``-Wstrict-aliasing`` counts the other way, 1 reporting the
most.  Clang accepts no levelled spelling, so the plain spelling is listed for
clang and the levelled one after it for GCC, where the last one on the command
line wins; ``-Wcast-align=strict`` works the same way.

Code that is not ours
^^^^^^^^^^^^^^^^^^^^^

.. command:: smt_switch_drop_warning_options

  .. code-block:: cmake

    smt_switch_drop_warning_options(<saved-var>)

  Takes the flags above off the compile options of the calling directory, and
  so off every target defined there afterwards and every subdirectory added
  after it, and sets ``<saved-var>`` to the options as they were, for putting
  back.  It is for code that does not build clean under them and that we
  cannot change: GoogleTest, and the C++ that Cython generates for the Python
  bindings.
#]=======================================================================]

set(
  cxx_warnings_wanted
  -Wabstract-vbase-init # initializer for virtual base X of abstract class Y will never be used
  -Wall # the baseline set: mistakes almost nobody intends
  -Walloc-zero # calls to allocation functions that specify zero bytes
  -Walloca # any use of alloca
  -Wanon-enum-enum-conversion # arithmetic between different enumeration types (X and Y)
  -Warith-conversion # conversion of the result of arithmetic might change the value
  -Warray-bounds-pointer-arithmetic # the pointer decremented by X refers before the array
  -Warray-bounds=2 # an array is accessed out of bounds
  -Wassign-enum # integer constant not in range of enumerated type X
  -Watomic-implicit-seq-cst # implicit use of sequentially-consistent atomic
  -Wattribute-alias=2 # type safety errors and mismatches in declarations with alias attributes
  -Wauto-profile # problems with auto-profile data
  -Wbad-function-cast # casting functions to incompatible types
  -Wbidi-chars # UTF-8 bidirectional control characters
  -Wbind-to-temporary-copy # a reference bound to a temporary with an inaccessible copy ctor
  -Wc++20-compat-pedantic # covers -Wc++20-compat
  -Wc++20-extensions # C++20 constructs in code compiled with an older standard
  -Wcalled-once-parameter # X parameter marked 'called_once' is called twice
  -Wcast-align # pointer casts which increase alignment
  -Wcast-align=strict # the same for any widening of alignment, not just where it can fault
  -Wcast-function-type # casts between incompatible function types
  -Wcast-qual # casts which discard qualifiers
  -Wcatch-value=3 # catch handlers of non-reference type
  -Wclass-varargs # passing object of class type X through variadic function
  -Wcomma # possible misuse of comma operator here
  -Wcomma-subscript # uses of a comma operator within a subscripting expression
  -Wcompound-token-split # covers -Wcompound-token-split-by-macro, -Wcompound-token-split-by-space
  -Wconditional-uninitialized # variable X may be uninitialized when used here
  -Wconditionally-supported # conditionally-supported constructs
  -Wconstant-logical-operand # use of logical 'X' with constant operand
  -Wconsumed # return state set for an unconsumable type 'X'
  -Wconversion # implicit type conversions that may change a value
  -Wcovered-switch-default # default label in switch which covers all enumeration values
  -Wctad-maybe-unsupported # class template argument deduction on a type with no deduction guides
  -Wctor-dtor-privacy # all constructors and destructors are private
  -Wdangling # temporary whose address is used as value of reference member of local variable X
  -Wdangling-assignment-gsl # object backing the pointer X will be destroyed
  -Wdate-time # __TIME__, __DATE__ and __TIMESTAMP__ usage
  -Wdecls-in-multiple-modules # declaration X is detected to be defined in multiple module units
  -Wdefault-const-init # covers -Wdefault-const-init-field
  -Wdeprecated # a deprecated compiler feature, class, method, or field is used
  -Wdeprecated-copy-dtor # implicit copy operations deprecated by user-provided copy or destructor
  -Wdeprecated-enum-enum-conversion # deprecated arithmetic conversions on enumeration operands
  -Wdeprecated-enum-float-conversion # deprecated enum and floating-point arithmetic conversions
  -Wdeprecated-implementations # implementing unavailable method
  -Wdeprecated-literal-operator # deprecated space between "" and suffix in a user-defined literal
  -Wdeprecated-variadic-comma-omission # deprecated omission of comma before ... in varargs
  -Wdisabled-macro-expansion # disabled expansion of recursive macro
  -Wdisabled-optimization # an optimization pass is disabled
  -Wdocumentation # not a Doxygen trailing comment
  -Wdocumentation-pedantic # whitespace is not allowed in parameter passing direction
  -Wdouble-promotion # implicit conversions from 'float' to 'double'
  -Wduplicate-enum # element X has been implicitly assigned Y
  -Wduplicate-header-ownership # header 'X' is owned by multiple modules
  -Wduplicate-method-arg # redeclaration of method parameter X
  -Wduplicate-method-match # multiple declarations of method X found and ignored
  -Wduplicated-branches # duplicated branches in if-else statements
  -Wduplicated-cond # duplicated conditions in an if-else-if chain
  -Weffc++ # violations of Effective C++ style rules
  -Wenum-conversion # implicit conversion of enum types
  -Wexit-time-destructors # declaration requires an exit-time destructor
  -Wexplicit-ownership-type # method parameter of type X with no explicit ownership
  -Wextra # the set beyond -Wall; -Wunused-parameter needs the two together
  -Wextra-semi # semicolon after in-class function definition
  -Wextra-semi-stmt # empty expression statement has no effect
  -Wflex-array-member-not-at-end # struct ending in a flexible array member is not last in another
  -Wfloat-equal # testing floating point numbers for equality
  -Wformat-non-iso # positional arguments are not supported by ISO C
  -Wformat-overflow=2 # function calls with format strings that write past the end
  -Wformat-pedantic # signedness of format specifier 'X' is incompatible with 'Y'
  -Wformat-signedness # sign differences with format functions
  -Wformat-truncation=2 # calls to snprintf and similar functions that truncate output
  -Wformat-type-confusion # format specifies type X but the argument has type Y
  -Wformat=2 # printf/scanf/strftime/strfmon format string anomalies
  -Wfour-char-constants # multi-character character constant
  -Wfunction-effect-redeclarations # redeclaration is missing 'X' attribute
  -Wfunction-effects # attribute 'X' should not be added via type conversion
  -Wglobal-constructors # declaration requires a global constructor
  -Wheader-hygiene # using namespace directive in global context in header
  -Widiomatic-parentheses # using the result of an assignment as a condition without parentheses
  -Wignored-base-class-qualifiers # 'X' qualifier on base class type Y has no effect
  -Wimplicit-fallthrough # a switch case falls through
  -Wimplicit-fallthrough=5 # a switch case falls through
  -Wimplicit-int-enum-cast # implicit conversion from X to enumeration type Y is invalid in C++
  -Wimplicit-retain-self # block implicitly retains 'self'
  -Wimplicit-void-ptr-cast # implicit conversion when assigning to X from type Y
  -Wincompatible-function-pointer-types-strict # incompatible function pointer types
  -Wincomplete-module # covers -Wincomplete-umbrella, -Wnon-modular-include-in-module
  -Winconsistent-missing-destructor-override # X overrides a destructor but lacks 'override'
  -Winvalid-imported-macros # macros that have conflicting header units definitions
  -Winvalid-or-nonexistent-directory # unable to find X directory
  -Winvalid-utf8 # invalid UTF-8 characters
  -Wkeyword-macro # defining or undefining macros with identifiers equal to keywords
  # -Wlifetime-safety # covers -Wlifetime-safety-permissive, -Wlifetime-safety-strict
  -Wlifetime-safety-dangling-field-moved # stack memory associated with X may escape to the Y
  -Wlifetime-safety-dangling-global-moved # stack memory associated with X may escape to the Y
  -Wlifetime-safety-permissive # covers -Wlifetime-safety-use-after-scope
  -Wlifetime-safety-return-stack-addr-moved # stack memory associated with X may be returned later
  -Wlifetime-safety-use-after-scope-moved # X may not live long enough
  -Wlifetime-safety-validations # covers -Wlifetime-safety-annotation-placement
  -Wlogical-op # a logical operator is suspiciously always evaluating to true or false
  -Wloop-analysis # covers -Wfor-loop-analysis, -Wrange-loop-analysis
  -Wmax-tokens # the number of preprocessor source tokens (X) exceeds this token limit (Y)
  -Wmethod-signatures # conflicting return type in implementation of X: Y vs Z
  -Wmismatched-tags # a class is redeclared or referenced using a mismatched class-key
  -Wmissing-braces # possibly missing braces around initializers
  -Wmissing-declarations # global functions without previous declarations
  -Wmissing-include-dirs # user-specified include directories that do not exist
  -Wmissing-variable-declarations # global variables without previous declarations
  -Wmmap-deprecated-symlink-to-modular-header # header 'X' may be a symlink to modular header 'Y'
  -Wmultichar # use of multi-character character constants
  -Wnewline-eof # no newline at end of file
  -Wnoexcept # a noexcept expression evaluates to false
  -Wnonportable-include-path # non-portable path to file 'X'
  -Wnonportable-private-system-apinotes-path # private API notes file for module 'X'
  -Wnonportable-system-include-path # non-portable path to file 'X'
  -Wnrvo # the named return value optimization is not performed although it is allowed
  -Wnull-dereference # dereferencing a NULL pointer may lead to erroneous or undefined behavior
  -Wnullable-to-nonnull-conversion # implicit conversion from nullable to non-nullable pointer
  -Wnvcc-compat # target-attribute based function overloads are not supported by NVCC
  -Wold-style-cast # a C-style cast is used in a program
  -Wover-aligned # type X requires Y bytes of alignment, more than the default allocator guarantees
  -Woverloaded-virtual # a derived declaration hiding a base overload
  -Woverriding-method-mismatch # conflicting variadic declaration of method and its implementation
  -Wpacked # the packed attribute has no effect on struct layout
  -Wpadded-bitfield # padding struct X with Y bytes to align anonymous bit-field
  -Wpedantic # anything the pinned standard does not permit, GNU extensions included
  -Wperf-constraint-implies-noexcept # function with 'X' attribute should be declared noexcept
  -Wplacement-new=2 # placement new expressions with undefined behavior
  -Wpragmas # misuses of pragmas
  -Wprofile-instr-missing # profile data may be incomplete: of X functions, Y have no data
  -Wredundant-decls # multiple declarations of the same object
  -Wredundant-parens # redundant parentheses surrounding declarator
  -Wredundant-tags # a class or enumerated type is referenced using a redundant class-key
  -Wreserved-identifier # identifier X is reserved because it starts with '_' at global scope
  -Wsfinae-incomplete=2 # an incomplete type affecting semantics in a non-error context
  -Wshadow # one variable shadows another
  -Wshadow-all # covers -Wshadow
  -Wshadow-header # multiple candidates for header 'X' found
  -Wshift-bool # right shifting a 'bool' implicitly converts it to 'int'
  -Wshift-negative-value # left shifting a negative value
  -Wshift-overflow=2 # left shift of a signed value overflows
  -Wshift-sign-overflow # signed shift result sets the sign bit and becomes negative
  -Wsign-conversion # implicit type conversions between signed and unsigned integers
  -Wstack-protector # not issuing stack smashing protection for some reason
  -Wstrict-aliasing=2 # 1 is stronger but reports Boolector's own type punning
  -Wstrict-null-sentinel # uncasted NULL used as sentinel
  -Wstrict-overflow=5 # optimizations that assume that signed overflow is undefined
  -Wstringop-overflow=4 # buffer overflow in string manipulation functions like memcpy and strcpy
  -Wsuggest-destructor-override # X overrides a destructor but is not marked 'override'
  -Wsuggest-override # suggest the override keyword when a virtual function overrides another
  -Wtautological-constant-in-range-compare # covers -Wtype-limits
  -Wtemplate-id-cdtor # simple-template-id in a constructor or destructor
  -Wtentative-definition-compat # duplicate declaration of X is invalid in C++
  -Wthread-safety # covers -Wthread-safety-attributes
  -Wthread-safety-beta # thread safety beta warning
  -Wthread-safety-negative # acquiring X 'Y' requires negative capability 'Z'
  -Wthread-safety-pointer # passing pointer X requires holding Y 'Z'
  -Wthread-safety-verbose # thread safety verbose warning
  -Wtrailing-whitespace # trailing whitespace on lines except when in raw string literals
  -Wtrampolines # a trampoline is generated
  -Wtrivial-auto-var-init # cases where -ftrivial-auto-var-init cannot initialize an auto variable
  -Wunaligned-access # field X within Y is less aligned than Z and is usually due to Y being packed
  -Wundef # an #if testing a macro that was never defined
  -Wundef-prefix # X is not defined, evaluates to 0
  -Wundefined-func-template # instantiation of function X required here
  -Wundefined-reinterpret-cast # reinterpret_cast from X to Y has undefined behavior
  -Wunguarded-availability # X is unavailable
  -Wunique-object-duplication # X may be duplicated when built into a shared library: it is mutable
  -Wunreachable-code-aggressive # covers -Wunreachable-code
  -Wunsafe-buffer-usage # X is an unsafe pointer used for buffer access
  -Wunsupported-dll-base-class-template # propagating dll attribute to an instantiated base class
  -Wunused-but-set-parameter # a function parameter is only set, otherwise unused
  -Wunused-but-set-variable # a variable is only set, otherwise unused
  -Wunused-const-variable # a const variable is unused
  -Wunused-exception-parameter # unused exception parameter X
  -Wunused-macros # macros defined in the main file that are not used
  -Wunused-member-function # unused member function X
  -Wunused-template # unused function template X
  -Wuse-after-free=3 # uses of pointers to deallocated storage
  -Wused-but-marked-unused # X was marked unused but was used
  -Wuseless-cast # useless casts
  -Wvariadic-macro-arguments-omitted # no argument for the '...' parameter of a variadic macro
  -Wvector-conversion # implicit conversion truncates vector: X to Y
  -Wvector-operation-performance # a vector operation is compiled outside the SIMD
  -Wvla # a variable length array is used
  -Wvolatile # deprecated uses of volatile qualifier
  -Wweak-template-vtables # this warning is no longer in use
  -Wweak-vtables # X has no out-of-line virtual method definitions
  -Wzero-as-null-pointer-constant # a literal '0' is used as null pointer
)

# GCC lists its warnings under --help=warnings and clang under
# --print-diagnostic-options, so try both and keep whichever answers. The list
# above names more than any one release knows, and an unknown -W is fatal to
# GCC, so a flag missing from the answer is left out.
execute_process(
  COMMAND "${CMAKE_CXX_COMPILER}" --help=warnings
  OUTPUT_VARIABLE cxx_warnings_listing
  ERROR_QUIET
)
string(REGEX MATCHALL "-W[A-Za-z0-9+=_#-]+" cxx_warnings_offered "${cxx_warnings_listing}")
if(NOT "-Wall" IN_LIST cxx_warnings_offered)
  execute_process(
    COMMAND "${CMAKE_CXX_COMPILER}" --print-diagnostic-options
    OUTPUT_VARIABLE cxx_warnings_listing
    ERROR_QUIET
  )
  string(REGEX MATCHALL "-W[A-Za-z0-9+=_#-]+" cxx_warnings_offered "${cxx_warnings_listing}")
endif()

if(NOT "-Wall" IN_LIST cxx_warnings_offered)
  message(STATUS "${CMAKE_CXX_COMPILER_ID} does not list its warnings; passing none")
  set(cxx_warnings "")
  if(SMT_SWITCH_STRICT)
    # Not that -Werror is known to be refused, but that nothing here is known
    # of this compiler, and an option it does not have would stop the build.
    message(
      STATUS
      "--strict cannot be honoured for ${CMAKE_CXX_COMPILER_ID}; warnings stay warnings"
    )
  endif()
else()
  list(JOIN cxx_warnings_offered ";" cxx_warnings_offered_joined)
  set(cxx_warnings_offered_joined ";${cxx_warnings_offered_joined};")
  set(cxx_warnings "")
  foreach(cxx_warning IN LISTS cxx_warnings_wanted)
    # GCC lists a flag taking a value as -Wname=, so ask about that shape too.
    string(REGEX REPLACE "=.*$" "=" cxx_warning_valued "${cxx_warning}")
    string(FIND "${cxx_warnings_offered_joined}" ";${cxx_warning};" cxx_warning_at)
    string(FIND "${cxx_warnings_offered_joined}" ";${cxx_warning_valued};" cxx_warning_valued_at)
    if(NOT cxx_warning_at EQUAL -1 OR NOT cxx_warning_valued_at EQUAL -1)
      list(APPEND cxx_warnings "${cxx_warning}")
    endif()
  endforeach()

  # GCC lists flags it then refuses for a C++ translation unit, so probe which
  # ones it would reject with a test compilation.
  file(WRITE "${CMAKE_CURRENT_BINARY_DIR}/cxx-warnings-probe.cpp" "")
  execute_process(
    COMMAND
      "${CMAKE_CXX_COMPILER}" -fsyntax-only ${cxx_warnings}
      "${CMAKE_CURRENT_BINARY_DIR}/cxx-warnings-probe.cpp"
    ERROR_VARIABLE cxx_warnings_refused
    OUTPUT_QUIET
  )
  string(
    REGEX MATCHALL "-W[A-Za-z0-9+=_-]+[^ ]* is valid for"
    cxx_warnings_refused
    "${cxx_warnings_refused}"
  )
  foreach(cxx_warning IN LISTS cxx_warnings_refused)
    string(REGEX MATCH "-W[A-Za-z0-9+=_-]+" cxx_warning "${cxx_warning}")
    list(REMOVE_ITEM cxx_warnings "${cxx_warning}")
  endforeach()

  # Exemptions of one file from one warning, for code generated here rather
  # than written. Clang reads them from version 20; a compiler refusing the
  # option gets none.
  set(cxx_warnings_mappings "${CMAKE_CURRENT_LIST_DIR}/warning-suppressions.txt")
  execute_process(
    COMMAND
      "${CMAKE_CXX_COMPILER}" -fsyntax-only
      "--warning-suppression-mappings=${cxx_warnings_mappings}"
      "${CMAKE_CURRENT_BINARY_DIR}/cxx-warnings-probe.cpp"
    RESULT_VARIABLE cxx_warnings_mappings_result
    OUTPUT_QUIET
    ERROR_QUIET
  )
  if(cxx_warnings_mappings_result EQUAL 0)
    list(APPEND cxx_warnings "--warning-suppression-mappings=${cxx_warnings_mappings}")
  endif()

  if(SMT_SWITCH_STRICT)
    list(APPEND cxx_warnings -Werror)
  endif()
endif()

# Named, so that code which does not build clean under these can take exactly
# this option back off, rather than guess which of its pieces are warnings.
set(SMT_SWITCH_CXX_WARNING_OPTIONS "$<$<COMPILE_LANGUAGE:CXX>:${cxx_warnings}>")
add_compile_options("${SMT_SWITCH_CXX_WARNING_OPTIONS}")

function(smt_switch_drop_warning_options saved_var)
  get_directory_property(options_inherited COMPILE_OPTIONS)
  string(
    REPLACE "${SMT_SWITCH_CXX_WARNING_OPTIONS}"
    ""
    options_without_warnings
    "${options_inherited}"
  )
  list(REMOVE_ITEM options_without_warnings "")
  set_directory_properties(PROPERTIES COMPILE_OPTIONS "${options_without_warnings}")
  set(${saved_var} "${options_inherited}" PARENT_SCOPE)
endfunction()
