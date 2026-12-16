```@meta
DocTestFilters = [r"≤|<=", r"≥|>=", r" == | = ", r" ∈ | in ",
                  r"MathOptInterface|MOI"]
```

# [Logical Variables](@id variables_guide)

A guide for logical variables. See the respective
[technical manual](@ref variables_manual) for more details.

## Overview

A logical variable is a Boolean decision that indicates whether a disjunct is
enforced. It cannot appear in algebraic constraints. Reformulation replaces it
with a binary variable.

## Basic Usage

Use the [`Logical`](@ref) variable type with the usual container syntax:

```jldoctest gdp_vars; setup = :(using DisjunctiveProgramming, HiGHS)
julia> model = GDPModel();

julia> @variable(model, Y, Logical);

julia> @variable(model, Z[1:3], Logical);

julia> @variable(model, V[1:2], Logical, start = true);
```

!!! warning
    `@variable` has no `fix` keyword for logical variables. Call `fix` after
    declaring the variable.

### Logical Complements

For a two-way choice, declare the second variable as the complement of the
first. This uses a single binary:

```jldoctest gdp_vars
julia> @variable(model, use_process, Logical);

julia> @variable(model, skip_process, Logical, logical_complement = use_process);

julia> has_logical_complement(skip_process)
true
```

In an `InfiniteOpt` model, [`InfiniteLogical`](@ref) declares a logical variable
over an infinite parameter. See [Infinite GDP Models](@ref infinite_guide).

## Queries

```jldoctest gdp_vars
julia> start_value(V[1])
true

julia> is_fixed(Y)
false

julia> binary_variable(Y)
Y
```

After a solve, `value` returns a `Bool`:

```jldoctest gdp_vars
julia> solved = GDPModel(HiGHS.Optimizer);

julia> set_silent(solved)

julia> @variable(solved, 0 <= x <= 10);

julia> @variable(solved, S[1:2], Logical);

julia> @constraint(solved, x <= 3, Disjunct(S[1]));

julia> @constraint(solved, x >= 7, Disjunct(S[2]));

julia> @disjunction(solved, S);

julia> @objective(solved, Max, x);

julia> optimize!(solved)

julia> value.(S)
2-element BitVector:
 0
 1
```

## [Modification](@id var_modification)

Fix a logical variable to force a disjunct in or out:

```jldoctest gdp_vars
julia> fix(Y, true)

julia> is_fixed(Y), fix_value(Y)
(true, true)

julia> unfix(Y)

julia> set_start_value(Y, false)

julia> set_name(Y, "use_first_process")

julia> name(Y)
"use_first_process"
```

## [Reformulation Tags](@id reformulation_tags)

`Logical(tag)` forwards `tag` to `@variable` when the binary variable is built.
Any type with a `JuMP.build_variable` method works:

```jldoctest gdp_vars
julia> struct MyTag end

julia> function JuMP.build_variable(::Function, info::JuMP.VariableInfo, ::MyTag; kwargs...)
           return JuMP.ScalarVariable(info)
       end

julia> tagged = GDPModel();

julia> @variable(tagged, T[1:2], Logical(MyTag()));
```
