# [Getting Started](@id contribute_guide)

A guide to contributing to `DisjunctiveProgramming`.

## Overview

Contributions of any kind are welcome: bug reports, documentation fixes, tests,
and code. Read the [Style Guide](@ref style_guide) first, and open an issue
before starting anything substantial.

## Reporting an Issue

Open an issue on [GitHub](https://github.com/infiniteopt/DisjunctiveProgramming.jl/issues)
with a minimal example, the output you got and expected, and `Pkg.status()`.
For a wrong answer, include the method and the output of `reformulate_model`
followed by `print(model)`.

## Step by Step

1. Fork and clone the repository, then create a branch.
2. Instantiate: `julia --project -e 'using Pkg; Pkg.instantiate()'`
3. Make the change, following the [Style Guide](@ref style_guide).
4. Add tests for every constraint type the change touches.
5. Test: `julia --project -e 'using Pkg; Pkg.test()'`
6. Build the docs: `julia --project=docs docs/make.jl`
7. Open a pull request against `master`.

## Adding a Reformulation Method

See [Extensions](@ref extensions). A new method needs:

- support for every constraint type and for logical complements,
- a docstring listing its fields,
- an entry in `docs/src/manual/methods.md`,
- a section in [Solution Methods](@ref methods_guide).

## Where to Look

| File | Contents |
|---|---|
| `src/datatypes.jl` | core types and every method struct |
| `src/reformulate.jl` | dispatch chain and extension hooks |
| `src/bigm.jl` | most complete reference method |
| `src/indicator.jl` | shortest method |
| `src/hull.jl` | disaggregation, perspective, exact quadratic and conic hulls |
| `src/basicsteps.jl` | basic steps |
| `src/extension_api.jl` | stubs filled by package extensions |
| `ext/InfiniteDisjunctiveProgramming.jl` | support for a model type the package does not own |
| `ext/AbstractGPsDisjunctiveProgramming.jl` | the `GPSampler` MBM sampler |
| `ext/MathOptAIDisjunctiveProgramming.jl` | decision trees as disjunctions |
