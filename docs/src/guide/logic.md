```@meta
DocTestFilters = [r"≤|<=", r"≥|>=", r" == | = ", r" ∈ | in ",
                  r"MathOptInterface|MOI"]
```

# [Logical Constraints](@id logic_guide)

A guide for propositional and cardinality constraints. See the respective
[technical manual](@ref logic_manual) for more details.

## Overview

Logical constraints restrict which combinations of logical variables are
allowed. Propositions are converted to conjunctive normal form and then to
linear constraints on the binary variables.

## Logical Operators

| Operation | Unicode | Alias | ASCII |
|---|---|---|---|
| Conjunction | `∧` (`\wedge`) | `logical_and` | `&&` |
| Disjunction | `∨` (`\vee`) | `logical_or` | `\|\|` |
| Negation | `¬` (`\neg`) | `logical_not` | `!` |
| Implication | `⟹` (`\Longrightarrow`) | `implies` | |
| Equivalence | `⇔` (`\Leftrightarrow`) | `iff` | |

## Basic Usage

Write a proposition followed by `:= true`:

```jldoctest gdp_logic; setup = :(using DisjunctiveProgramming)
julia> model = GDPModel();

julia> @variable(model, process_a, Logical);

julia> @variable(model, process_b, Logical);

julia> @variable(model, quality_check, Logical);

julia> @constraint(model, (process_a ∨ process_b) ⟹ quality_check := true);

julia> @constraint(model, ¬(process_a ∧ process_b) := true);

julia> @constraint(model, logical_or(process_a, process_b) := true);

julia> @constraint(model, (process_a && quality_check) := true);
```

!!! warning
    A proposition on a single variable, such as `process_a := true`, is an
    error. Use `fix(process_a, true)` instead.

Operators nest, and splatting works over containers:

```jldoctest gdp_logic
julia> @variable(model, X[1:4], Logical);

julia> @constraint(model, ((X[1] ∨ X[2]) ∧ (X[3] ∨ X[4])) ⟹ (X[1] ⇔ X[3]) := true);

julia> @constraint(model, logical_or(X...) := true);
```

!!! tip
    Deeply nested propositions can expand into many clauses. Several small
    propositions usually reformulate better than one large one.

## Cardinality Constraints

[`Exactly`](@ref), [`AtLeast`](@ref), and [`AtMost`](@ref) limit how many
variables in a collection are true:

```jldoctest gdp_logic
julia> @variable(model, suppliers[1:5], Logical);

julia> @constraint(model, suppliers in Exactly(2));

julia> @constraint(model, suppliers in AtLeast(1));

julia> @constraint(model, suppliers in AtMost(3));
```

The count can be a logical variable, which makes the constraint conditional:

```jldoctest gdp_logic
julia> @variable(model, expand, Logical);

julia> @constraint(model, suppliers in AtLeast(expand));
```

!!! note
    [`@disjunction`](@ref) adds an `Exactly(1)` constraint over its
    disjuncts automatically. Use `exactly1 = false` to turn it off.
