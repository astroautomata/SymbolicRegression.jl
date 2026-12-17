# Contributing to SymbolicRegression.jl

Ask usage questions in [PySR Discussions](https://github.com/astroautomata/PySR/discussions).
Report bugs and propose features in [Issues](https://github.com/astroautomata/SymbolicRegression.jl/issues).
Keep each pull request focused on one change and include a regression test for each bug fix.

## Codebase layout and extension points

- `src/SymbolicRegression.jl` sets the module load order. Start at
  `_equation_search` to follow a search from setup through the main loop.
- `src/Core.jl` brings together shared types, datasets, options, and the
  interfaces for mutations, crossovers, and plugins.
- `src/SingleIteration.jl` calls `reg_evol_cycle` in `src/RegularizedEvolution.jl`
  once per cycle. The cycle calls `next_generation` in `src/Mutate.jl` or
  `crossover_generation` in `src/Crossover.jl` to produce offspring.
- `src/ConstantOptimization.jl` fits constants in an expression.
  `src/LossFunctions.jl` computes loss and converts it to a search cost.
  `src/HallOfFame.jl` keeps the best expression seen at each complexity.
- `src/MLJInterface.jl` defines the MLJ models. Optional package integrations
  live in `ext/`.
- `test/lean/` contains the Lean 4 model of the Julia implementation.

Before adding a Boolean switch to `Options`, check whether you can implement
the behavior with `AbstractPlugin`, `AbstractMutation`, `AbstractCrossover`, or
`AbstractExpressionSpec`. See the [plugin hooks](docs/src/plugins.md) and
[custom mutation and crossover examples](docs/src/customization.md).

## Updating the Lean 4 model

**If you change a `.jl` file in `src/` or `ext/`, update the matching Lean
model in the same pull request.** Maintainers review the Julia code alongside
its definitions, source citations, proofs, and registry entries in `test/lean/SymReg/`.

We maintain the Lean model separately. It reuses the DynamicExpressions.jl
model. The [Lean workflow](.github/workflows/lean.yml) runs on pull requests
that touch `test/lean/**` or the workflow itself. Julia edits alone do not
trigger it.

Install Elan and Python 3. Elan reads the pinned Lean version from
`test/lean/lean-toolchain`. Start at the repository root.

1. Find the group of Julia files, called a slice, in
   [the model map](test/lean/ARCHITECTURE.md). For example, changes to
   `src/LossFunctions.jl` belong in the `Loss` slice.
2. Mirror the Julia control flow, including error paths. Refresh the source
   comments and line numbers. For example, `test/lean/SymReg/Loss/Core.lean`
   cites the methods that reject mismatched element types with
   `-- Source: src/LossFunctions.jl:38-52`.
3. Update the theorems and the `entries` list in the slice root, such as
   `test/lean/SymReg/Loss.lean`. State each property's preconditions and give
   an `example` that satisfies them. For a new slice, import it in
   `test/lean/SymReg/Registry.lean` and add its entries to `SymReg.Registry.all`.
4. Run the audit. If the registry changed, review the generated table before
   copying it into the tracked file.

   ```bash
   cd test/lean
   ./scripts/audit.sh
   cp .lake/registry.tsv registry.tsv
   diff -u registry.tsv .lake/registry.tsv
   ```

The audit builds the model and checks each registered proof or counterexample.
It rejects `sorry`, `admit`, `native_decide`, `bv_decide`, `ofReduceBool`, and
`axiom`. Proofs may depend only on `propext`, `Classical.choice`, `Quot.sound`,
and the axioms in `DynExpr.Runtime.Axioms`.

Use `<&&>` and `<||>` for monadic guards. With plain `&&` or `||`, Lean can
move an action out of the right operand and run it even when Julia skips it.
The audit rejects new cases and stale entries in `scripts/hoist-baseline.txt`.
CI reruns the audit and requires an empty diff between `registry.tsv` and the
freshly generated `.lake/registry.tsv`.

### Resolving a refuted property

When a Julia fix makes a refuted property true, prove it in Lean. Change the
registry status to `.proven` and point `thm` at the proof. Remove the obsolete
report from `test/lean/bugs/` and the reproducer from `test/lean/repro/`.
If a report covers other refuted properties, keep the cases that still fail.
Regenerate the registry after changing the entry.

For a new counterexample, give the YAML report and Julia reproducer the same
ID as the registry entry. Record the Julia output verbatim in the report.
After changing reports or reproducers, run both checks from `test/lean/`.
The reproducers require Julia 1.12 or later.

```bash
uv run --no-project --with pyyaml python scripts/check_bugs.py
./scripts/run-repros.sh
```

## Julia style and engineering conventions

### Formatting

Run `pre-commit run --all-files` from the repository root.
[The hooks](.pre-commit-config.yaml) use JuliaFormatter v2.4.0 for Julia and
Prettier v4.0.0-alpha.8 for Markdown and YAML. Prettier skips the generated
`CHANGELOG.md`.

[`.JuliaFormatter.toml`](.JuliaFormatter.toml) selects BlueStyle with
`style = "blue"`, skips `docs/` with `ignore = ["docs"]`, and preserves pipes
with `pipe_to_function_call = false`. Use `#! format: off` and `#! format: on`
sparingly. To format just the Julia files, run this from the repository root.

```bash
julia --startup-file=no -e 'using Pkg; pkg"activate --temp"; pkg"add JuliaFormatter@2.4.0"; using JuliaFormatter; format(".")'
```

### Modules and imports

Name a module after its file with the suffix `Module`. For example,
`src/SingleIteration.jl` defines `SingleIterationModule`. List dependencies
at the top. Use `using ..CoreModule: Dataset` to bring a name into scope and
`import ..CoreModule: create_expression` to extend a function. Preserve the
include order in `src/SymbolicRegression.jl` so `CoreModule` loads before its
callers.

### Naming, exports, and comments

Use `_snake_case` for internal helpers and end mutating function names with
`!`. List public extension points that you do not export in the
`@compat(public, ...)` declaration in `src/SymbolicRegression.jl`.

Start a function docstring with an indented signature. Link related symbols
with `@ref`. Use comments to explain decisions the code cannot show. Explain
why a line needs `# COV_EXCL_LINE` or a block needs `# COV_EXCL_START` and
`# COV_EXCL_STOP`.

### Dependencies and compatibility

Keep required dependencies in `Project.toml` to a minimum. Register optional
integrations under `[weakdeps]` and `[extensions]`. Follow the naming pattern
in `ext/SymbolicRegressionJSONExt.jl`. Support Julia 1.10 and later. Avoid
type piracy by extending another package's function only when you own at
least one argument type.

When you rename a keyword or change its meaning, issue a `Base.depwarn` for
the old spelling or behavior. Preserve the old default where appropriate.
Reject calls that pass both names. Document breaking changes and migration
steps in [the migration guide](docs/src/migration.md).

## Type stability and performance

Most of `src/` runs inside `DispatchDoctor.@stable default_mode = "disable"`.
`test/Project.toml` sets `dispatch_doctor_mode = "error"` for tests. Keep hot
paths type-stable. Reserve `@unstable` for calls that must handle heterogeneous
return types. Use `@nospecialize` on cold setup paths to limit compilation.

Reuse scratch storage with `PerTaskCache` or an `EvalContext` with an
`ArrayBuffer`. If a closure captures a variable that the loop reassigns,
move the closure into a helper. In `src/SingleIteration.jl`, the plugin
helpers keep Julia from boxing `pop` on each cycle. Warm up a call before
checking `@allocated(...) == 0`.

If you change exports, method signatures, or core types, run Aqua with
`TEST_GROUP=integration/aqua` and JET with `TEST_GROUP=integration/jet`.
Use Julia 1.10 or 1.11 for JET. Other Julia versions skip that check.

For performance changes, alternate runs of the old and new code on the same
workload. Report the timings, workload, hardware, and Julia version. Run or
extend the relevant benchmarks in `benchmark/benchmarks.jl`.

## Testing and documentation

**Bare `Pkg.test()` runs only `unit/basic`.** From the repository root, choose
a group with `test_args` or `TEST_GROUP`. The environment variable takes
precedence.

```bash
julia --project=. --threads=auto -e 'using Pkg; Pkg.test(; test_args=["unit/evolution-core"])'
TEST_GROUP=integration/aqua julia --project=. -e 'using Pkg; Pkg.test()'
```

Put new tests in `@testitem` blocks in the relevant group under `test/unit/`
or `test/integration/`. Register new groups in the matching matrix in
[`.github/workflows/CI.yml`](.github/workflows/CI.yml). Check that a regression
test fails before applying the fix. For repeatable searches, set
`deterministic=true` and a fixed `seed`. Use a seeded `StableRNG` or
`MersenneTwister` for random test data.

Edit documentation in `docs/src/`. DocumenterVitepress builds the home page
from `README.md` and `docs/src/index_base.md`. For generated examples, edit
the Literate blocks in `examples/` or `test/`. To preview the site locally,
start at the repository root.

```bash
julia --project=docs -e 'using Pkg; Pkg.develop(path=pwd()); Pkg.instantiate()'
(cd docs && npm install)
julia --project=docs docs/make.jl
cd docs && npm run docs:dev
```

## Commits and pull requests

Use Conventional Commit prefixes such as `feat:`, `fix:`, `perf:`, `docs:`,
`refactor:`, `test:`, `chore:`, and `ci:`. Put `!` before the colon for a
breaking change or a changed default, as in `feat!:`. `release-please` uses
commit titles to prepare releases and generate `CHANGELOG.md`. Leave
`CHANGELOG.md` and `.release-please-manifest.json` to the release workflow.

Explain why the change is needed and how you verified it. Keep unrelated
changes in separate pull requests. If you contribute from a fork, allow
maintainer edits on the branch.
