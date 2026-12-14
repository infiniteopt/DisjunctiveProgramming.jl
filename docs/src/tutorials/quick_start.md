```@meta
DocTestFilters = [r"≤|<=", r"≥|>=", r" == | = ", r" ∈ | in ",
                  r"MathOptInterface|MOI"]
```

# [Quick Start Guide](@id quick_start)

Build, reformulate, and solve a GDP model.

## Overview

A point must lie in one of two disjoint boxes, and we maximize ``x_1 + x_2``
([source](https://optimization.cbe.cornell.edu/index.php?title=Disjunctive_inequalities)):

```math
\max \ x_1 + x_2 \quad \text{s.t.} \quad
\begin{bmatrix} 2 \leq x_1 \leq 6 \\ 5 \leq x_2 \leq 9 \end{bmatrix}
\ \vee \
\begin{bmatrix} 8 \leq x_1 \leq 11 \\ 10 \leq x_2 \leq 15 \end{bmatrix},
\quad 0 \leq x \leq 20.
```

## Model Definition

Create a [`GDPModel`](@ref), then add the variables and one [`Logical`](@ref)
variable per disjunct:

```jldoctest quick; setup = :(using DisjunctiveProgramming, HiGHS)
julia> model = GDPModel(HiGHS.Optimizer);

julia> set_silent(model)

julia> @variable(model, 0 <= x[1:2] <= 20);

julia> @variable(model, Y[1:2], Logical);
```

Tag each disjunct constraint with [`Disjunct`](@ref) and declare the
disjunction:

```jldoctest quick
julia> @constraint(model, [i = 1:2], [2, 5][i] <= x[i] <= [6, 9][i], Disjunct(Y[1]));

julia> @constraint(model, [i = 1:2], [8, 10][i] <= x[i] <= [11, 15][i], Disjunct(Y[2]));

julia> @disjunction(model, Y);

julia> @objective(model, Max, sum(x));
```

## Solution and Queries

Choose a reformulation with the `gdp_method` keyword:

```jldoctest quick
julia> optimize!(model, gdp_method = BigM(100, false))

julia> objective_value(model)
26.0

julia> value.(x)
2-element Vector{Float64}:
 11.0
 15.0

julia> value.(Y)
2-element BitVector:
 0
 1
```

The model is reformulated in place, so `print` shows what the solver received:

```jldoctest quick
julia> print(model)
Max x[1] + x[2]
Subject to
 Y[1] + Y[2] = 1
 x[1] - 100 Y[1] ≥ -98
 x[2] - 100 Y[1] ≥ -95
 x[1] - 100 Y[2] ≥ -92
 x[2] - 100 Y[2] ≥ -90
 x[1] + 100 Y[1] ≤ 106
 x[2] + 100 Y[1] ≤ 109
 x[1] + 100 Y[2] ≤ 111
 x[2] + 100 Y[2] ≤ 115
 x[1] ≥ 0
 x[2] ≥ 0
 x[1] ≤ 20
 x[2] ≤ 20
 Y[1] binary
 Y[2] binary
```

A different method replaces the previous reformulation:

```jldoctest quick
julia> optimize!(model, gdp_method = Hull())

julia> objective_value(model)
26.0

julia> num_variables(model)
8
```

## Summary Script

```julia
using DisjunctiveProgramming, HiGHS

model = GDPModel(HiGHS.Optimizer)
@variable(model, 0 <= x[1:2] <= 20)
@variable(model, Y[1:2], Logical)
@constraint(model, [i = 1:2], [2, 5][i] <= x[i] <= [6, 9][i], Disjunct(Y[1]))
@constraint(model, [i = 1:2], [8, 10][i] <= x[i] <= [11, 15][i], Disjunct(Y[2]))
@disjunction(model, Y)
@objective(model, Max, sum(x))

optimize!(model, gdp_method = BigM(100, false))
println(objective_value(model), " ", value.(x), " ", value.(Y))
```

## What Next

- [Disjunctions](@ref constraints_guide): nesting, conic constraints, basic
  steps.
- [Logical Constraints](@ref logic_guide): propositions and cardinality.
- [Solution Methods](@ref methods_guide): every reformulation.
- [Infinite GDP Models](@ref infinite_guide): disjunctions over a continuous
  domain.
