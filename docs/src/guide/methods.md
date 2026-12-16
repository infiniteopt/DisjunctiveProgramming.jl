```@meta
DocTestFilters = [r"≤|<=", r"≥|>=", r" == | = ", r" ∈ | in ",
                  r"MathOptInterface|MOI"]
```

# [Solution Methods](@id methods_guide)

A guide for the reformulation methods. See the respective
[technical manual](@ref methods_manual) for more details.

## Overview

`optimize!` replaces disjunctions and logical constraints with constraints on
binary variables before solving. The `gdp_method` keyword selects how. Methods
agree on integer solutions but differ in relaxation strength and size.

This model is reused for every method below:

```jldoctest gdp_methods; setup = :(using DisjunctiveProgramming, HiGHS)
julia> model = GDPModel(HiGHS.Optimizer);

julia> set_silent(model)

julia> @variable(model, 0 <= production <= 20);

julia> @variable(model, 0 <= cost <= 100);

julia> @variable(model, Y[1:2], Logical);

julia> @constraint(model, production <= 12, Disjunct(Y[1]));

julia> @constraint(model, cost >= 5 + 2 * production, Disjunct(Y[1]));

julia> @constraint(model, production <= 20, Disjunct(Y[2]));

julia> @constraint(model, cost >= 12 + production, Disjunct(Y[2]));

julia> @disjunction(model, Y);

julia> @constraint(model, production >= 10);

julia> @objective(model, Min, cost);

julia> optimize!(model, gdp_method = BigM())

julia> objective_value(model)
22.0
```

| Method | Needs a subsolver | Relaxation | Size |
|---|---|---|---|
| [`BigM`](@ref) | no | weakest | smallest |
| [`MBM`](@ref) | yes | tighter than `BigM` | same as `BigM` |
| [`PSplit`](@ref) | no | between `BigM` and `Hull` | tunable |
| [`Hull`](@ref) | no | tightest algebraic | largest |
| [`CuttingPlanes`](@ref) | yes | strengthens a base method | grows per iteration |
| [`Indicator`](@ref) | no (solver must support indicators) | solver-dependent | smallest |
| [`Direct`](@ref) | no (solver must support `DisjunctionSet`) | solver-dependent | unchanged |

All methods also apply to [infinite models](@ref infinite_guide).

!!! tip
    Use `BigM` while building a model. Switch to `Hull` or `MBM` once it is
    correct.

## Big-M

``r(x) \leq 0`` becomes ``r(x) \leq M(1 - y)``. Arguments are the value of
``M`` (default `1e9`) and whether to tighten it from variable bounds (default
`true`):

```jldoctest gdp_methods
julia> optimize!(model, gdp_method = BigM(1e4))

julia> optimize!(model, gdp_method = BigM(1e4, false))

julia> objective_value(model)
22.0
```

!!! warning
    Too small an ``M`` cuts off valid solutions. Bound every variable in a
    disjunct constraint so tightening works.

[Conic disjunct constraints](@ref constraints_guide) are shifted along an
interior direction of the cone.

## Multiple Big-M

Computes one ``M`` per constraint-disjunct pair by maximizing the constraint over
each other disjunct. Requires an optimizer for those subproblems. The second
argument is the fallback ``M``:

```jldoctest gdp_methods
julia> optimize!(model, gdp_method = MBM(HiGHS.Optimizer))

julia> optimize!(model, gdp_method = MBM(HiGHS.Optimizer, 1e6))

julia> objective_value(model)
22.0
```

The `sampler` keyword only affects infinite models. See
[MBM on Infinite Models](@ref infinite_mbm).

## Convex Hull

Disaggregates each variable into one copy per disjunct. For convex disjuncts
the relaxation is the convex hull of the disjunction:

```jldoctest gdp_methods
julia> optimize!(model, gdp_method = BigM());

julia> num_variables(model)
4

julia> optimize!(model, gdp_method = Hull());

julia> num_variables(model)
8
```

Nonlinear constraints use the ε-perspective function of
[Furman et al. (2020)](https://link.springer.com/article/10.1007/s10589-020-00176-0).
The argument is ε (default `1e-6`):

```jldoctest gdp_methods
julia> optimize!(model, gdp_method = Hull(1e-8))

julia> objective_value(model)
22.0
```

Conic constraints get an exact hull. Quadratic constraints can use an exact
hull ([Gusev & Bernal Neira, 2025](https://arxiv.org/abs/2508.16093)) through
the `quadratic` keyword:

| `quadratic` | Reformulation |
|---|---|
| `:epsilon` | ε-perspective (default) |
| `:exact` | `:cehr` for convex constraints, `:gehr` otherwise |
| `:gehr` | General Exact Hull Reformulation |
| `:cehr` | Conic Exact Hull Reformulation (convex only) |
| `:cehr_conic` | CEHR written as a rotated second-order cone |

```jldoctest gdp_quad_hull; setup = :(using DisjunctiveProgramming)
julia> model = GDPModel();

julia> @variable(model, -5 <= x[1:2] <= 5);

julia> @variable(model, Y[1:2], Logical);

julia> @constraint(model, x[1]^2 + x[2]^2 <= 4, Disjunct(Y[1]));

julia> @constraint(model, (x[1] - 3)^2 + x[2]^2 <= 1, Disjunct(Y[2]));

julia> @disjunction(model, Y);

julia> reformulate_model(model, Hull(quadratic = :exact))

julia> num_variables(model)
10
```

## P-Split

Disaggregates groups of variables instead of every variable
([Kronqvist et al., 2022](https://arxiv.org/abs/2202.05198)). One group matches
big-M, and one group per variable gives the hull for affine constraints over a
bounded box. Pass a partition:

```jldoctest gdp_methods
julia> partition = [[model[:production]], [model[:cost]]];

julia> optimize!(model, gdp_method = PSplit(partition))

julia> objective_value(model)
21.999999999999915
```

or a number of groups and the model to split automatically:

```jldoctest gdp_methods
julia> auto = GDPModel(HiGHS.Optimizer);

julia> set_silent(auto)

julia> @variable(auto, 0 <= p <= 20);

julia> @variable(auto, 0 <= c <= 100);

julia> @variable(auto, S[1:2], Logical);

julia> @constraint(auto, p <= 12, Disjunct(S[1]));

julia> @constraint(auto, c >= 5 + 2 * p, Disjunct(S[1]));

julia> @constraint(auto, p <= 20, Disjunct(S[2]));

julia> @constraint(auto, c >= 12 + p, Disjunct(S[2]));

julia> @disjunction(auto, S);

julia> @constraint(auto, p >= 10);

julia> @objective(auto, Min, c);

julia> optimize!(auto, gdp_method = PSplit(2, auto))

julia> objective_value(auto)
22.0
```

!!! warning
    `PSplit(n, model)` partitions every variable currently in the model.
    Build it before any reformulation adds auxiliary variables.

!!! note
    Constraints must be additively separable across the partition.

## Cutting Planes

Adds cuts from separation problems against the hull relaxation, then applies a
final reformulation ([Trespalacios & Grossmann, 2016](https://doi.org/10.1287/ijoc.2015.0669)).
Requires an optimizer for the separation problems:

```julia-repl
julia> optimize!(model, gdp_method = CuttingPlanes(HiGHS.Optimizer))

julia> method = CuttingPlanes(HiGHS.Optimizer; max_iter = 10,
                              seperation_tolerance = 1e-8,
                              final_reform_method = BigM(), M_value = 1e5);

julia> optimize!(model, gdp_method = method)
```

| Keyword | Default | Meaning |
|---|---|---|
| `max_iter` | `3` | separation rounds |
| `seperation_tolerance` | `1e-6` | minimum violation to add a cut |
| `final_reform_method` | `BigM()` | reformulation applied after the cuts |
| `M_value` | `1e9` | big-M of the relaxed model being cut |

## Indicator Constraints

Passes each disjunct constraint to the solver as an indicator constraint:

```jldoctest gdp_methods
julia> optimize!(model, gdp_method = Indicator())

julia> objective_value(model)
22.0
```

!!! warning
    Only for solvers that support indicator constraints.

## Direct Lowering

[`Direct`](@ref) does not reformulate. Each disjunction becomes one vector
constraint in a [`DisjunctionSet`](@ref) for a solver that handles
disjunctions itself, such as
[DisjunctiveAlgorithms.jl](https://github.com/infiniteopt/DisjunctiveAlgorithms.jl):

```julia-repl
julia> using DisjunctiveAlgorithms, Ipopt

julia> solver_model = GDPModel(() -> DisjunctiveAlgorithms.Optimizer(
           Ipopt.Optimizer, HiGHS.Optimizer));

julia> optimize!(solver_model, gdp_method = Direct())
```

Without an optimizer, the lowered constraint stays in the model:

```jldoctest gdp_direct; setup = :(using DisjunctiveProgramming)
julia> direct = GDPModel();

julia> @variable(direct, 0 <= production <= 20);

julia> @variable(direct, 0 <= cost <= 100);

julia> @variable(direct, Y[1:2], Logical);

julia> @constraint(direct, production <= 12, Disjunct(Y[1]));

julia> @constraint(direct, cost >= 5 + 2 * production, Disjunct(Y[1]));

julia> @constraint(direct, production <= 20, Disjunct(Y[2]));

julia> @constraint(direct, cost >= 12 + production, Disjunct(Y[2]));

julia> @disjunction(direct, Y);

julia> @objective(direct, Min, cost);

julia> reformulate_model(direct, Direct())

julia> con = constraint_object(
           all_constraints(direct, Vector{AffExpr}, DisjunctionSet)[1]);

julia> con.func
7-element Vector{AffExpr}:
 1
 Y[1]
 Y[2]
 production
 -2 production + cost
 production
 -production + cost
```

The function stacks the activation (`1` at the top level, the parent
indicator when nested), one indicator per disjunct, then each disjunct's rows:

```jldoctest gdp_direct
julia> num_disjuncts(con.set)
2

julia> activation_index(con.set), indicator_indices(con.set)
(1, 2:3)

julia> row_indices(con.set, 1), row_indices(con.set, 2)
(4:5, 6:7)
```

!!! note
    `Direct` requires `exactly1 = true` on every disjunction.

## Reformulating Without Solving

[`reformulate_model`](@ref) applies a method without solving. The result is an
ordinary JuMP model, so `print` and `write_to_file` work on it.
