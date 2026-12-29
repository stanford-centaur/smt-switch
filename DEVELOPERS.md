# Developer Information

## Cutting a New Release

To make a new release of `smt-switch`, simply update the version in
[VERSION](./VERSION). Once this is committed to `main`, it will trigger the
[auto release workflow](./.github/workflows/auto-draft-release.yml) which will
create a new version tag and open a draft release. Once you submit the release
that will then trigger the
[cibuildwheel workflow](./.github/workflows/cibuildwheel.yml) to generate Python
wheels and upload them to PyPi.

## Updating Dependency Pins

Each dependency the build can provision is pinned in
`cmake/provision/<name>/pin.cmake`, by a tag or a commit and the SHA-256 of the
archive it serves. MathSAT is not provisioned, as its licence does not let us
download it on anyone's behalf, so its version and checksums live in
[ci-scripts/download-mathsat.sh](./ci-scripts/download-mathsat.sh) instead.

To see the edits that would bring every pin up to its latest release:

```sh
ci-scripts/update-pins.sh
```

To update the pin files, which also records the new checksums:

```sh
ci-scripts/update-pins.sh --apply            # every pin
ci-scripts/update-pins.sh --apply --pin z3   # just one
```

`--list` reports where each pin stands rather than showing the edits. Set
`GITHUB_TOKEN` to lift the API rate limit from 60 requests an hour to 5000.

The [Update Dependency Pins workflow](./.github/workflows/update-pins.yml) runs
the script daily and opens a pull request for each pin that has moved. It pushes
with a `PINS_TOKEN` secret, a fine-grained token with write access to contents,
because a push authenticated with the workflow's own `GITHUB_TOKEN` raises no
events, which would leave the pull request with no checks.

The script uses the latest *release* instead of the latest tag, because several
of these projects carry tags that are not releases. It refuses a candidate that
is not shaped like the tag it would replace, or that is older.

To pin a commit that no release contains yet, replace the `TAG` line in the
dependency's `pin.cmake` with `COMMIT` and the full hash, then record the new
checksum:

```sh
cmake -P cmake/provision/update-checksums.cmake bitwuzla
```

The script moves such a pin back to a `TAG` once the latest release descends
from the commit. Until then it leaves the pin alone, so an update never drops
what the commit was chosen for.

Bumping any pin invalidates that dependency's build cache, since
[compute-dep-cache-entry.sh](./ci-scripts/compute-dep-cache-entry.sh) keys each
entry on the files that decide how it is built. Note that editing that script
invalidates *every* dependency's cache, because it hashes itself;
`DEPS_CACHE_EPOCH` in the CI workflow is the deliberate way to force that.

## Debug Builds

`configure.sh` sets up a Release build, which is what CI builds and tests. For a
build to run under a debugger, pass `-DCMAKE_BUILD_TYPE=Debug` to
`configure.sh`.

To have Debug and Release side by side from one configure step, use the Ninja
Multi-Config generator, which builds the dependencies under `deps/` once and
gives each configuration its own subdirectory for the libraries. The
configuration is then picked when building, testing or installing:

```sh
CMAKE_GENERATOR="Ninja Multi-Config" ./configure.sh --<solver> ...
cmake --build build --config Debug
ctest --test-dir build -C Debug
cmake --install build --config Debug --component python
```

## Style Decisions

- Formatting is enforced by [pre-commit](https://pre-commit.com) (see
  [.pre-commit-config.yaml](./.pre-commit-config.yaml))
- Class names are capitalized
- Kind enums are all capitalized
- Operator enums use smt-lib names, but with the first letter (and letters after
  an underscore if it exists) capitalized
  - Exception: "bv" is always capitalized to "BV"
- Functions/methods are lower-cased with underscores
- Interface matches smt-lib closely

### Formatting

Install the hooks once, and they run on each commit:

```sh
pip install pre-commit
pre-commit install
```

To check the whole tree, run `pre-commit run --all-files`. CI runs the same
hooks with [prek](https://github.com/j178/prek), a drop-in replacement that
reads the same configuration, so `prek run --all-files` works too.

C++ formatting follows [.clang-format](./.clang-format) and is enforced by the
clang-format hook. Note that clang-format's output changes between releases, so
the version pinned in [.pre-commit-config.yaml](./.pre-commit-config.yaml) is
what decides the layout; bumping it may reformat files it previously left alone.

YAML formatting is enforced by the yamlfmt hook and configured by
[.yamlfmt](./.yamlfmt). It covers [.clang-format](./.clang-format) too, since
that file is YAML.

Markdown formatting is enforced by the mdformat hook and configured by
[.mdformat.toml](./.mdformat.toml), which wraps prose at 80 columns.

TOML formatting is enforced by the tombi-format hook and configured by
[tombi.toml](./tombi.toml). tombi puts tables and keys in the order its bundled
schema defines, so adding a table to a file it has a schema for may move it.

Some of those schemas are not bundled, and tombi fetches them from schemastore,
which serves no versioned URLs and has had outages in the past. Either a schema
change or an outage could then decide a CI result, an outage failing the run
outright, since tombi exits non-zero when it cannot fetch. So CI runs tombi
offline against the copies vendored in `.tombi-cache`, by setting:

```sh
TOMBI_OFFLINE=true
TOMBI_CACHE_HOME=<repository root>/.tombi-cache
```

Locally the hooks run without those, fetching the current schemas instead, which
validates the same thing as long as schemastore has not changed. Export both to
reproduce a CI run exactly. `TOMBI_OFFLINE` accepts only `true` or `false`; any
other value is an error. See [.tombi-cache/README.md](./.tombi-cache/README.md)
for how to refresh the vendored copies.

Commits that only reformat are listed in
[.git-blame-ignore-revs](./.git-blame-ignore-revs) so that `git blame` can skip
them. GitHub uses that file automatically; locally it needs
`git config blame.ignoreRevsFile .git-blame-ignore-revs`.

## Design Decisions

- Everything is a pointer
  - There are `using` statements which give convenient names so things may not
    *look* like pointers, but they are all shared_ptr to abstract base classes
  - In the solver implementations, the abstract class pointers are statically
    casted to the correct type. In particular, this means that mixing terms from
    different solvers will result in undefined behavior
- Modern C++
  - This library attempts to make use of modern C++ design paradigms whenever
    possible. The philosophy here is that it is better to rely on the standard
    library than to adopt another dependency such as `boost`.
  - The whole tree is C++17, which is what the README asks of a compiler and
    what cvc5, Bitwuzla and GoogleTest each require regardless. The top-level
    `CMakeLists.txt` pins it and `examples/Makefile` builds against it with
    `-std=c++17`.
- The abstract classes provide a common interface, but they were designed to
  give each solver as much flexibility as possible

There are three abstract classes:

- `AbsSmtSolver`
- `AbsSort`
- `AbsTerm`

Each one has a `using` declaration which provides a convenient name for a
`shared_ptr` to the abstract class, e.g.
`using Solver=std::shared_ptr<AbsSolver>`.

An `Op` holds an operator kind, an `Op::Kind` such as `Op::And`, and up to two
integer indices. Functions such as `make_term` take only an `Op`, and the
constructor from a kind is not `explicit`, so a kind converts to an unindexed
`Op` wherever one is expected: `make_term(Op::And, a, b)` needs no
`Op(Op::And)`.

## Implementing New Solvers

As a general principle, smt-switch is meant to be as lightweight as possible. In
other words, it should query the underlying solver for information (e.g. the
sort of a term) whenever possible. To implement a new solver, look at the
abstract classes in:

- `include/smt-switch/sort.h`
- `include/smt-switch/term.h`
- `include/smt-switch/solver.h`

You will need to implement a solver-specific version of each of those classes.
To be able to build terms, you should map each operator in
`include/smt-switch/ops.h`. Note that some methods have default implementations
in `*.cpp` files under the `src` directory. These default implementations can be
replaced with solver-specific implementations for performance improvements. For
example, `substitute` takes a map and a term and performs sub-term substitution.
This has a default implementation but is overridden in the `boolector`
implementation to rely on `boolector's` underlying substitution map
infrastructure.

Bit-vector widths and `Op` indices are `std::uint64_t` throughout smt-switch: in
parameters, return values, members and locals. Convert one to the type a
solver's API takes only at that call, through `detail::narrow_width`,
`detail::narrow_index` or `detail::narrow` from
`include/smt-switch/solver_utils.h`, which throw `IncorrectUsageException` for a
value that does not fit. Keep a value in the solver's own type only when its API
returned it.

All your solver header and source files should be put in
`<solver name>/include/smt-switch` and `<solver name>/src`, respectively.

Finally, you would make a `create` method which can instantiate a pointer to
your new solver. For example, see `include/smt-switch/cvc5_factory.h`.
