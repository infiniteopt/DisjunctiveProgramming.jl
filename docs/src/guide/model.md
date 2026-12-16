```@meta
DocTestFilters = [r"≤|<=", r"≥|>=", r" == | = ", r" ∈ | in ",
                  r"MathOptInterface|MOI"]
```

# [GDP Models](@id model_guide)

A guide for creating GDP models. See the respective
[technical manual](@ref model_manual) for more details.

## Overview

A [`GDPModel`](@ref) is a JuMP `Model` that also stores logical variables,
disjunct constraints, disjunctions, and logical constraints. `optimize!`
reformulates that structure into a mixed-integer program with a chosen
[method](@ref methods_guide), then solves it.

## Basic Usage

[`GDPModel`](@ref) takes the same arguments as `Model`:

```jldoctest gdp_model; setup = :(using DisjunctiveProgramming, HiGHS)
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

julia> @constraint(model, demand, production >= 10);

julia> @objective(model, Min, cost);
```

`gdp_method` selects the reformulation and defaults to [`BigM`](@ref):

```jldoctest gdp_model
julia> optimize!(model, gdp_method = BigM())

julia> objective_value(model)
22.0

julia> value(production)
10.0

julia> value(Y[1]), value(Y[2])
(false, true)
```

!!! note
    Reformulation is done in place but is not cumulative. A new `gdp_method`
    discards the previous reformulation, and repeating the same method reuses
    it.

## Queries

```jldoctest gdp_model
julia> is_gdp_model(model)
true

julia> termination_status(model)
OPTIMAL::TerminationStatusCode = 1
```

[`gdp_data`](@ref) returns the stored [`GDPData`](@ref).

## Reformulating Without Solving

[`reformulate_model`](@ref) applies a method without solving, to inspect or
export the mixed-integer program:

```jldoctest gdp_model
julia> inspection = GDPModel();

julia> @variable(inspection, 0 <= x <= 20);

julia> @variable(inspection, W[1:2], Logical);

julia> @constraint(inspection, x <= 5, Disjunct(W[1]));

julia> @constraint(inspection, x >= 15, Disjunct(W[2]));

julia> @disjunction(inspection, W);

julia> reformulate_model(inspection, BigM())

julia> num_variables(inspection)
3

julia> reformulate_model(inspection, Hull())

julia> num_variables(inspection)
5
```

## Copying

[`copy_gdp_model`](@ref) copies a GDP model with its logical variables,
disjunctions, and logical constraints.
