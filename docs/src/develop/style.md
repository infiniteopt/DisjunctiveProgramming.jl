# [Style Guide](@id style_guide)

Conventions for code, tests, and documentation in `DisjunctiveProgramming`.

## File Organization

- `src/`: source, `test/`: tests, `docs/`: documentation, `ext/`: extensions.
- `src/DisjunctiveProgramming.jl` holds only imports, includes, and exports.
- New types go in `src/datatypes.jl`. Each method gets its own file.
- Tests mirror `src/` and are included from `test/runtests.jl`.

## Julia Code

Follow the [JuMP style guide](https://jump.dev/JuMP.jl/stable/developers/style/),
plus:

**80 character lines** in new and modified code. Use the full width before
wrapping:

```julia
# Avoid, wraps at 39 characters for no reason
sep = build_subproblem(
    model, dec_vars, Hull(), method)

# Prefer, fits on one line
sep = build_subproblem(model, dec_vars, Hull(), method)
```

**Signatures** go on one line, or one parameter per line with `)` at the
argument indent. Never split partway:

```julia
# One line
function _get_M_value(func, set, method)

# Or one parameter per line
function reformulate_disjunct_constraint(
    model::JuMP.AbstractModel,
    con::JuMP.ScalarConstraint{T, S},
    bvref::JuMP.AbstractVariableRef,
    method::BigM
    ) where {T, S <: _MOI.LessThan}
```

**Section banners:**

```julia
################################################################################
#                              SECTION NAME
################################################################################
```

**Internal names start with `_`**, which keeps them out of the exports.

## Naming

Name objects for their mathematical role, spelled out in full.

- A name says what the object **is** in the formulation, not where it sits in
  the algorithm. Prefer `affine_part` and `quad_matrix` over `rest`, `tmp`, or
  `result`.
- A bare adjective is not a name. Pair it with the noun it qualifies, so `pure`
  becomes `quad_part` and `rest` becomes `affine_part`.
- Avoid single-letter identifiers, even for symbols taken from a paper. Write
  `quad_matrix` rather than `Q`, and `epigraph_vref` rather than `t`. Math
  symbols belong in comments and docstrings.
- Do not invent abbreviation suffixes. When a value keeps its role through a
  transformation, rebind the same name rather than coining a stage variant.
- Reuse the established suffixes with descriptive stems: `*_vref` for variable
  references, `*_func` for constraint functions, `*_part` for split components,
  and `*_con` for constraints.
- Prefer the domain term from the referenced formulation over an invented one.
- Name a helper for what the caller receives, not for the mechanism inside it.

## Docstrings and Comments

Every public function, macro, and type needs a docstring:

```julia
"""
    function_name(
        arg1::Type1,
        arg2::Type2;
        [kwarg::Type = default]
        )::ReturnType

Description of what the function does.

## Keyword Arguments
- `kwarg::Type`: Description.

## Returns
- `ReturnType`: Description.
"""
```

Types list their fields:

```julia
"""
    BigM{T} <: AbstractReformulationMethod

A type for using the big-M reformulation approach for disjunctive constraints.

**Fields**
- `value::T`: Big-M value (default = `1e9`).
- `tight::Bool`: Attempt to tighten the Big-M value (default = `true`)?
"""
```

Internal functions get a one-line comment instead. Keep comments terse, about
one line per ten lines of code.

## Unit Tests

One `test_*` function per case, collected in `@testset` blocks at the bottom:

```julia
function test_feature_case()
    model = GDPModel()
    @variable(model, x)
    @test condition
end

@testset "Feature Name" begin
    test_feature_case()
    test_feature_other_case()
end
```

Test every constraint type: `MOI.LessThan`, `MOI.GreaterThan`, `MOI.EqualTo`,
`MOI.Interval`, `MOI.Nonpositives`, `MOI.Nonnegatives`, and `MOI.Zeros`, plus
conic sets where supported. The suite also runs
[Aqua.jl](https://github.com/JuliaTesting/Aqua.jl).

## Documentation Pages

- Be brief: one or two sentences, then code. Prefer lists and tables to
  paragraphs.
- `docs/src/guide/` teaches and `docs/src/manual/` holds docstrings, under the
  same page names. Add every new docstring to a manual `@docs` block.
- Examples are `jldoctest` blocks with a page-scoped label.
- Do not type example output. Leave it blank, add `doctest = :fix` to
  `makedocs` in `docs/make.jl`, build once, then remove it and build again.
  This also fixes output that goes stale after a JuMP upgrade.
- Build locally before a pull request:

```
julia --project=docs docs/make.jl
```
