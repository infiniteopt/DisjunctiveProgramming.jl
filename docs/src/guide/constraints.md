```@meta
DocTestFilters = [r"≤|<=", r"≥|>=", r" == | = ", r" ∈ | in ",
                  r"MathOptInterface|MOI"]
```

# [Disjunctions](@id constraints_guide)

A guide for disjunct constraints and disjunctions. See the respective
[technical manual](@ref constraints_manual) for more details.

## Overview

A disjunct constraint is enforced only when its logical variable is true. A
disjunction is a group of logical variables of which exactly one is true.

## Basic Usage

### Disjunct Constraints

Pass a [`Disjunct`](@ref) tag last in `@constraint`. Any constraint JuMP
accepts can be tagged:

```jldoctest gdp_cons; setup = :(using DisjunctiveProgramming, HiGHS)
julia> model = GDPModel(HiGHS.Optimizer);

julia> set_silent(model)

julia> @variable(model, 0 <= x[1:2] <= 10);

julia> @variable(model, Y[1:2], Logical);

julia> @constraint(model, x[1] + x[2] <= 8, Disjunct(Y[1]));

julia> @constraint(model, capacity[i = 1:2], x[i] <= 6, Disjunct(Y[1]));

julia> @constraint(model, x[1] + 3 * x[2] <= 12, Disjunct(Y[2]));
```

### Declaring a Disjunction

[`@disjunction`](@ref) takes a vector of logical variables, with an optional
name:

```jldoctest gdp_cons
julia> @disjunction(model, choice, Y);

julia> model[:choice]
choice : [Y[1] --> {x[1] + x[2] <= 8; x[1] <= 6; x[2] <= 6}] or [Y[2] --> {x[1] + 3 x[2] <= 12}]
```

The function form [`disjunction`](@ref) avoids the macro, and
[`@disjunctions`](@ref) declares several at once:

```jldoctest gdp_cons
julia> several = GDPModel();

julia> @variable(several, 0 <= v <= 10);

julia> @variable(several, Z[1:2, 1:2], Logical);

julia> for i in 1:2, j in 1:2
           @constraint(several, v <= i + j, Disjunct(Z[i, j]))
       end

julia> @disjunctions(several, begin
           Z[1, :]
           Z[2, :]
       end);
```

### Exclusivity

A disjunction adds `Exactly(1)` over its disjuncts. `exactly1 = false` allows
any number to be selected:

```jldoctest gdp_cons
julia> relaxed = GDPModel();

julia> @variable(relaxed, 0 <= u <= 10);

julia> @variable(relaxed, R[1:2], Logical);

julia> @constraint(relaxed, u <= 3, Disjunct(R[1]));

julia> @constraint(relaxed, u <= 7, Disjunct(R[2]));

julia> @disjunction(relaxed, R, exactly1 = false);
```

!!! warning
    [`Hull`](@ref) and [`Direct`](@ref) require `exactly1 = true`.

### Empty Disjuncts

A disjunct without constraints imposes nothing beyond the global constraints:

```jldoctest gdp_cons
julia> optional = GDPModel(HiGHS.Optimizer);

julia> set_silent(optional)

julia> @variable(optional, 0 <= q <= 10);

julia> @variable(optional, O[1:2], Logical);

julia> @constraint(optional, q <= 3, Disjunct(O[1]));

julia> @disjunction(optional, O);

julia> @objective(optional, Max, q);

julia> optimize!(optional, gdp_method = BigM())

julia> objective_value(optional)
10.0
```

## Nested Disjunctions

Pass a `Disjunct` tag to `@disjunction` to place it inside a disjunct. Declare
the inner disjunction first:

```jldoctest gdp_cons
julia> nested = GDPModel(HiGHS.Optimizer);

julia> set_silent(nested)

julia> @variable(nested, 0 <= capacity <= 500);

julia> @variable(nested, build, Logical);

julia> @variable(nested, outsource, Logical, logical_complement = build);

julia> @variable(nested, size_choice[1:2], Logical);

julia> @constraint(nested, capacity <= 100, Disjunct(size_choice[1]));

julia> @constraint(nested, capacity <= 500, Disjunct(size_choice[2]));

julia> @constraint(nested, capacity <= 50, Disjunct(outsource));

julia> @disjunction(nested, inner, size_choice, Disjunct(build));

julia> @disjunction(nested, [build, outsource]);

julia> @objective(nested, Max, capacity);

julia> optimize!(nested, gdp_method = BigM())

julia> value(build), value(capacity)
(true, 500.0)
```

The inner exclusivity constraint is `size_choice in Exactly(build)`.

## Conic Constraints

Disjunct constraints can use `SecondOrderCone`, `RotatedSecondOrderCone`,
`MOI.ExponentialCone`, and `MOI.PowerCone`:

```jldoctest gdp_conic; setup = :(using DisjunctiveProgramming)
julia> model = GDPModel();

julia> @variable(model, -5 <= x[1:2] <= 5);

julia> @variable(model, 0 <= t <= 10);

julia> @variable(model, Y[1:2], Logical);

julia> @constraint(model, [t; x] in SecondOrderCone(), Disjunct(Y[1]));

julia> @constraint(model, [x[1], 1, t] in MOI.ExponentialCone(), Disjunct(Y[2]));

julia> @disjunction(model, Y);
```

[`BigM`](@ref) shifts the constraint along an interior direction of the cone.
[`Hull`](@ref) gives the exact conic hull
([Bernal Neira & Grossmann, 2021](https://arxiv.org/abs/2109.09657)):

```jldoctest gdp_conic
julia> reformulate_model(model, BigM(100, false))

julia> print(model)
Feasibility
Subject to
 Y[1] + Y[2] = 1
 [t - 100 Y[1] + 100, x[1], x[2]] ∈ MathOptInterface.SecondOrderCone(3)
 [x[1], -100 Y[2] + 101, t - 200 Y[2] + 200] ∈ MathOptInterface.ExponentialCone()
 x[1] ≥ -5
 x[2] ≥ -5
 t ≥ 0
 x[1] ≤ 5
 x[2] ≤ 5
 t ≤ 10
 Y[1] binary
 Y[2] binary
```

A conic solver such as [Pajarito](https://github.com/jump-dev/Pajarito.jl) is
needed to solve the result.

## Basic Steps

A [basic step](https://epubs.siam.org/doi/10.1137/0606047) intersects
disjunctions into one whose disjuncts are all combinations of the originals.
The feasible region is unchanged and the hull relaxation is at least as tight.
[`apply_basic_step`](@ref) replaces the input disjunctions:

```jldoctest gdp_steps; setup = :(using DisjunctiveProgramming, HiGHS)
julia> model = GDPModel(HiGHS.Optimizer);

julia> set_silent(model)

julia> @variable(model, 0 <= x <= 5);

julia> @variable(model, Y[1:2], Logical);

julia> @variable(model, Z[1:2], Logical);

julia> @constraint(model, x <= 1, Disjunct(Y[1]));

julia> @constraint(model, 2 <= x <= 3, Disjunct(Y[2]));

julia> @constraint(model, x <= 1, Disjunct(Z[1]));

julia> @constraint(model, 4 <= x <= 5, Disjunct(Z[2]));

julia> d1 = disjunction(model, Y);

julia> d2 = disjunction(model, Z);

julia> @objective(model, Max, x);

julia> product = apply_basic_step(model, [d1, d2], name = "W")
W : [W[1,1] --> {x <= 1; x <= 1}] or [W[2,1] --> {x in [2, 3]; x <= 1}] or [W[1,2] --> {x <= 1; x in [4, 5]}] or [W[2,2] --> {x in [2, 3]; x in [4, 5]}]
```

The original logical variables are kept and linked to the new indicators.
[`product_parents`](@ref) maps back:

```jldoctest gdp_steps
julia> W = constraint_object(product).indicators;

julia> product_parents(W[1])
2-element Vector{LogicalVariableRef{Model}}:
 Y[1]
 Z[1]

julia> optimize!(model, gdp_method = Hull())

julia> objective_value(model), value(Y[1]), value(Z[1])
(1.0, true, true)
```

Keyword arguments:

- `constraints`: global constraints to intersect into every disjunct (an
  improper basic step). They are deleted from the model.
- `name`: base name for the new disjunction and indicators.
- `relax_products`: relax the new indicators' binaries to ``[0, 1]``.

!!! tip
    The product disjunction has as many disjuncts as the product of the input
    sizes. Intersect only disjunctions that share variables. Others gain
    nothing.
