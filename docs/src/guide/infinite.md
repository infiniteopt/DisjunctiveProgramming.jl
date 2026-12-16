```@meta
DocTestFilters = [r"≤|<=", r"≥|>=", r" == | = ", r" ∈ | in ",
                  r"MathOptInterface|MOI"]
```

# [Infinite GDP Models](@id infinite_guide)

A guide for GDP models over continuous domains with
[InfiniteOpt.jl](https://github.com/infiniteopt/InfiniteOpt.jl). See the
respective [technical manual](@ref infinite_manual) for more details.

## Overview

Loading `InfiniteOpt` enables an extension where disjunctions are decided over
time, space, or uncertainty. [`InfiniteGDPModel`](@ref) replaces
[`GDPModel`](@ref), and [`InfiniteLogical`](@ref) declares a logical variable
over infinite parameters. Everything else is used as on a finite model.

## Basic Usage

```jldoctest gdp_infinite; setup = :(using DisjunctiveProgramming, InfiniteOpt, HiGHS)
julia> model = InfiniteGDPModel(HiGHS.Optimizer);

julia> set_silent(model)

julia> @infinite_parameter(model, t in [0, 1], num_supports = 5);

julia> @variable(model, 0 <= production <= 20, Infinite(t));

julia> @variable(model, 0 <= cost <= 100, Infinite(t));

julia> @variable(model, Y[1:2], InfiniteLogical(t));

julia> @constraint(model, production <= 12, Disjunct(Y[1]));

julia> @constraint(model, cost >= 2 + production, Disjunct(Y[1]));

julia> @constraint(model, production <= 20, Disjunct(Y[2]));

julia> @constraint(model, cost >= 8 + production, Disjunct(Y[2]));

julia> @disjunction(model, Y);

julia> @constraint(model, production >= 10 + 5 * t);

julia> @objective(model, Min, integral(cost, t));

julia> optimize!(model, gdp_method = BigM())

julia> objective_value(model)
18.25
```

An infinite logical variable has one value per support:

```jldoctest gdp_infinite
julia> supports(t)
5-element Vector{Float64}:
 0.0
 0.25
 0.5
 0.75
 1.0

julia> value(Y[1])
5-element BitVector:
 1
 1
 0
 0
 0
```

## Finite Decisions in Infinite Models

A [`Logical`](@ref) variable is decided once for the whole domain. Disjunct
constraints may mix infinite and finite variables, or depend on different
infinite parameters:

```jldoctest gdp_infinite
julia> fixed = InfiniteGDPModel(HiGHS.Optimizer);

julia> set_silent(fixed)

julia> @infinite_parameter(fixed, s in [0, 1], num_supports = 5);

julia> @variable(fixed, 0 <= output <= 20, Infinite(s));

julia> @variable(fixed, 0 <= expense <= 100, Infinite(s));

julia> @variable(fixed, 0 <= size <= 20);

julia> @variable(fixed, Z[1:2], Logical);

julia> @constraint(fixed, size <= 12, Disjunct(Z[1]));

julia> @constraint(fixed, expense >= 2 + output, Disjunct(Z[1]));

julia> @constraint(fixed, expense >= 8 + output, Disjunct(Z[2]));

julia> @disjunction(fixed, Z);

julia> @constraint(fixed, output <= size);

julia> @constraint(fixed, output >= 10 + 5 * s);

julia> @objective(fixed, Min, integral(expense, s));

julia> optimize!(fixed, gdp_method = Hull())

julia> objective_value(fixed)
20.5

julia> value.(Z)
2-element BitVector:
 0
 1
```

## Solution Methods

Reformulation runs before transcription, so derivatives, measures, and
parameter functions pass through unchanged. An infinite logical variable
becomes one binary per support. Every [method](@ref methods_guide) applies:

```jldoctest gdp_infinite
julia> optimize!(model, gdp_method = Hull())

julia> objective_value(model)
18.25

julia> optimize!(model, gdp_method = CuttingPlanes(HiGHS.Optimizer))

julia> objective_value(model)
18.25
```

[`CuttingPlanes`](@ref) weights its cuts by the quadrature weights of the
measure in the objective (trapezoid or uniform weights otherwise).
[`Direct`](@ref) lowers each disjunction to a [`DisjunctionSet`](@ref) that is
transcribed per support.

### [MBM on Infinite Models](@id infinite_mbm)

[`MBM`](@ref) computes ``M`` at every support and uses a parameter function
when the values differ:

```jldoctest gdp_infinite
julia> optimize!(model, gdp_method = MBM(HiGHS.Optimizer))

julia> objective_value(model)
18.25
```

Loading [AbstractGPs.jl](https://github.com/JuliaGaussianProcesses/AbstractGPs.jl)
enables [`GPSampler`](@ref), which solves ``M`` at a subset of supports and
fills the rest with a Gaussian-process upper confidence bound:

```jldoctest gdp_infinite
julia> using AbstractGPs

julia> optimize!(model, gdp_method = MBM(HiGHS.Optimizer, sampler = GPSampler()))

julia> objective_value(model)
18.25
```

| Sampler | Behavior |
|---|---|
| `ExhaustiveSampler()` | solve every support (default) |
| `GPSampler()` | squared exponential kernel, lengthscale fit by marginal likelihood |
| `GPSampler(GP(Matern52Kernel()))` | custom prior, used as given |

`GPSampler` keywords:

- `frac_supports = 0.25`: fraction of supports solved exactly.
- `std_dev_margin = 2.5`: standard deviations added above the posterior mean.
- `initial_supports = 4`: evenly spaced supports solved first, or a vector of
  positions in ``[0, 1]``.
- `detect_uniform_M = true`: reuse ``M`` everywhere if the initial supports
  agree.

!!! warning
    Filled values are heuristic estimates, not guaranteed upper bounds on
    ``M``. Supports are normalized to ``[0, 1]``, so a fixed lengthscale is
    relative to the unit box.
