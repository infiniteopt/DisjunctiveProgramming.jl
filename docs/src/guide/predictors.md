```@meta
DocTestFilters = [r"≤|<=", r"≥|>=", r" == | = ", r" ∈ | in ",
                  r"MathOptInterface|MOI", r"-->|⟹", r" or | ⋁ "]
```

# [Predictors](@id predictors_guide)

A guide for embedding trained predictors as disjunctions with
[MathOptAI.jl](https://github.com/lanl-ansi/MathOptAI.jl). See the respective
[technical manual](@ref predictors_manual) for more details.

## Overview

Loading `MathOptAI` enables [`Disjunctive`](@ref), which wraps a predictor so
that `MathOptAI.add_predictor` adds it to a [`GDPModel`](@ref) as a disjunction
instead of a fixed mixed-integer formulation. Any
[method](@ref methods_guide) can then reformulate it.

Supported predictors: `MathOptAI.BinaryDecisionTree` with constant or `Affine`
leaves. Each leaf becomes one disjunct holding its root-to-leaf splits and its
leaf model.

## Basic Usage

```jldoctest gdp_moai; setup = :(using DisjunctiveProgramming, MathOptAI, HiGHS)
julia> tree = MathOptAI.BinaryDecisionTree(1, 0.0, -1, 1);

julia> model = GDPModel(HiGHS.Optimizer);

julia> set_silent(model)

julia> @variable(model, -1 <= x[1:1] <= 1);

julia> y, formulation = MathOptAI.add_predictor(model, Disjunctive(tree), x);

julia> @objective(model, Max, y[1] - x[1]);

julia> optimize!(model, gdp_method = Hull())

julia> value(x[1]), value(y[1])
(0.0, 1.0)
```

The returned formulation holds the output variable, one leaf indicator per
leaf, the disjunct constraints, and the disjunction:

```jldoctest gdp_moai
julia> formulation
MathOptAIDisjunctiveProgramming._Disjunctive{BinaryDecisionTree{Float64, Int64}}(BinaryDecisionTree{Float64,Int64} [leaves=2, depth=2])
├ variables [3]
│ ├ moai_Disjunctive[1]
│ ├ moai_Disjunctive_Z[1]
│ └ moai_Disjunctive_Z[2]
└ constraints [7]
  ├ moai_Disjunctive[1] ≥ -1
  ├ moai_Disjunctive[1] ≤ 1
  ├ x[1] ≤ -1.0e-6, if moai_Disjunctive_Z[1] = True
  ├ moai_Disjunctive[1] = -1, if moai_Disjunctive_Z[1] = True
  ├ x[1] ≥ 0, if moai_Disjunctive_Z[2] = True
  ├ moai_Disjunctive[1] = 1, if moai_Disjunctive_Z[2] = True
  └ [moai_Disjunctive_Z[1] ⟹ {x[1] ≤ -1.0e-6; moai_Disjunctive[1] = -1}] ⋁ [moai_Disjunctive_Z[2] ⟹ {x[1] ≥ 0; moai_Disjunctive[1] = 1}]
```
