```@meta
DocTestFilters = [r"≤|<=", r"≥|>=", r" == | = ", r" ∈ | in ",
                  r"MathOptInterface|MOI"]
```

# [Extensions](@id extensions)

A guide for extending `DisjunctiveProgramming` with new reformulation methods,
model types, and solvers.

## Overview

A reformulation method is a type plus a rule for rewriting one disjunct
constraint. The package handles the rest: walking disjunctions, nesting,
logical constraints, binary variables, and result mappings.

## Adding a Reformulation Method

Subtype [`AbstractReformulationMethod`](@ref). This big-M uses a fixed value:

```jldoctest extend; setup = :(using DisjunctiveProgramming, HiGHS)
julia> struct SimpleBigM <: DisjunctiveProgramming.AbstractReformulationMethod
           M::Float64
       end
```

Extend [`reformulate_disjunct_constraint`](@ref). It receives the model, the
constraint, its binary variable, and the method, and returns the replacement
constraints:

```jldoctest extend
julia> function DisjunctiveProgramming.reformulate_disjunct_constraint(
           model::JuMP.AbstractModel,
           con::JuMP.ScalarConstraint{T, S},
           bvref::JuMP.AbstractVariableRef,
           method::SimpleBigM
       ) where {T, S <: MOI.LessThan}
           new_func = JuMP.@expression(model, con.func - method.M * (1 - bvref))
           return [JuMP.build_constraint(error, new_func, con.set)]
       end

julia> function DisjunctiveProgramming.reformulate_disjunct_constraint(
           model::JuMP.AbstractModel,
           con::JuMP.ScalarConstraint{T, S},
           bvref::JuMP.AbstractVariableRef,
           method::SimpleBigM
       ) where {T, S <: MOI.GreaterThan}
           new_func = JuMP.@expression(model, con.func + method.M * (1 - bvref))
           return [JuMP.build_constraint(error, new_func, con.set)]
       end
```

Then use it like any built-in method:

```jldoctest extend
julia> model = GDPModel(HiGHS.Optimizer);

julia> set_silent(model)

julia> @variable(model, 0 <= x <= 20);

julia> @variable(model, Y[1:2], Logical);

julia> @constraint(model, x <= 5, Disjunct(Y[1]));

julia> @constraint(model, x >= 15, Disjunct(Y[2]));

julia> @disjunction(model, Y);

julia> @objective(model, Max, x);

julia> optimize!(model, gdp_method = SimpleBigM(100))

julia> objective_value(model)
20.0
```

!!! note
    Cover `MOI.LessThan`, `MOI.GreaterThan`, `MOI.EqualTo`, `MOI.Interval`,
    `MOI.Nonpositives`, `MOI.Nonnegatives`, and `MOI.Zeros`. For logical
    complements, the binary argument is a `JuMP.GenericAffExpr`. See
    `src/bigm.jl`.

## Requiring Exclusivity

Extend [`requires_exactly1`](@ref) (default `false`) if the method needs
exactly one disjunct selected:

```jldoctest extend
julia> DisjunctiveProgramming.requires_exactly1(::SimpleBigM) = true
```

## Requiring Variable Bounds

Extend [`requires_variable_bound_info`](@ref) and
[`set_variable_bound_info`](@ref), then read bounds with
[`variable_bound_info`](@ref):

```julia
DisjunctiveProgramming.requires_variable_bound_info(::MyMethod) = true

function DisjunctiveProgramming.set_variable_bound_info(vref, ::MyMethod)
    lower = JuMP.has_lower_bound(vref) ? JuMP.lower_bound(vref) : -Inf
    upper = JuMP.has_upper_bound(vref) ? JuMP.upper_bound(vref) : Inf
    return lower, upper
end
```

## Reformulating a Whole Disjunction

A method that needs the whole disjunction at once, as [`Hull`](@ref) does for
disaggregation, extends [`reformulate_disjunction`](@ref) instead. It then also
handles the walk over disjuncts and nesting.

## Supporting New Model Types

Reformulation dispatches on `JuMP.AbstractModel`, so a new model type extends
the same functions. `ext/InfiniteDisjunctiveProgramming.jl` is the reference.

- Overload existing functions. Do not add parallel ones.
- If behavior must differ per model type, add a dispatch point in the base
  package.

Extension points by feature:

| Feature | Functions |
|---|---|
| [`MBM`](@ref) | [`copy_model_with_constraints`](@ref), [`prepare_max_M_objective`](@ref), [`compute_M`](@ref) |
| [`CuttingPlanes`](@ref) | [`copy_and_reformulate`](@ref), [`GDPSubmodel`](@ref) |
| [`Hull`](@ref) on nonlinear constraints | [`evaluate_at_zero`](@ref) |
| [`apply_basic_step`](@ref) | [`product_indicator_variable`](@ref) |

[`evaluate_at_zero`](@ref) gives ``f(0)`` for the hull perspective. Add a
method for a new variable reference type. It may return an expression in
non-decision quantities, such as infinite parameters.

[`product_indicator_variable`](@ref) builds the indicator of each product
disjunct. The InfiniteOpt extension makes it infinite over its parents'
parameters.

## MBM Samplers

On infinite models, [`MBM`](@ref) calls [`sample_M_values`](@ref) on its
`sampler`. A new sampler subtypes [`AbstractMBMSampler`](@ref) and implements
`sample_M_values`, calling [`compute_M`](@ref) for each support it solves.
`ext/AbstractGPsDisjunctiveProgramming.jl` is the reference.

## Consuming Disjunctions in a Solver

[`Direct`](@ref) lowers each disjunction to one constraint in a
[`DisjunctionSet`](@ref), an `MOI.AbstractVectorSet`. The function is
`[p, z_1, ..., z_k, rows of disjunct 1, ..., rows of disjunct k]`: activation,
indicators, then rows. The set stores each row's scalar set. Locate the pieces
with [`num_disjuncts`](@ref), [`activation_index`](@ref),
[`indicator_indices`](@ref), and [`row_indices`](@ref):

```julia
function handle(func, set::DisjunctionSet)
    activation = func[activation_index(set)]
    indicators = func[indicator_indices(set)]
    for i in 1:num_disjuncts(set)
        rows = func[row_indices(set, i)]
        sets = set.inner_sets[i]
        # build disjunct i from `rows .in sets`, governed by `indicators[i]`
    end
end
```

A nested disjunction is its own constraint whose activation is the parent
indicator. [`SupportedInnerSet`](@ref) is the union of allowed row sets.
`DisjunctiveProgramming` owns the set and lowering.
[DisjunctiveAlgorithms.jl](https://github.com/infiniteopt/DisjunctiveAlgorithms.jl)
owns the algorithms.

## Reformulation Tags

To customize the binary variables built during reformulation, tag the logical
variables. See [Reformulation Tags](@ref reformulation_tags).
