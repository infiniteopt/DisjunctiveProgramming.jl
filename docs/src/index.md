# DisjunctiveProgramming.jl

A Generalized Disjunctive Programming (GDP) extension to JuMP.

![logo](assets/logo.png)

[![codecov](https://codecov.io/gh/infiniteopt/DisjunctiveProgramming.jl/graph/badge.svg?token=3FRPGMWF0J)](https://codecov.io/gh/infiniteopt/DisjunctiveProgramming.jl)
[![Docs](https://img.shields.io/badge/docs-stable-blue.svg)](https://infiniteopt.github.io/DisjunctiveProgramming.jl/stable/)
[![Docs](https://img.shields.io/badge/docs-latest-blue.svg)](https://infiniteopt.github.io/DisjunctiveProgramming.jl/dev/)

## What is DisjunctiveProgramming?

`DisjunctiveProgramming` models discrete decisions as choices between sets of
constraints, then reformulates them into a mixed-integer program. It adds to
`JuMP`:

- **Logical variables**: Boolean decisions ``Y \in \{\text{false}, \text{true}\}``.
- **Disjunct constraints**: constraints enforced only when their logical
  variable is true, including quadratic, nonlinear, and conic constraints.
- **Disjunctions**: groups of mutually exclusive disjuncts, possibly nested.
- **Logical constraints**: propositions and cardinality requirements.
- **Reformulations**: [`BigM`](@ref), [`MBM`](@ref), [`Hull`](@ref),
  [`PSplit`](@ref), [`CuttingPlanes`](@ref), and [`Indicator`](@ref), plus
  [`Direct`](@ref) for solvers that handle disjunctions natively.
- **Basic steps**: [`apply_basic_step`](@ref) to tighten the hull relaxation.

Package extensions add:

- **InfiniteOpt**: disjunctions over time, space, or uncertainty. See
  [Infinite GDP Models](@ref infinite_guide).
- **MathOptAI**: decision trees embedded as disjunctions. See
  [Predictors](@ref predictors_guide).

## Installation

```julia
using Pkg
Pkg.add("DisjunctiveProgramming")
```

A mixed-integer solver such as [HiGHS](https://github.com/jump-dev/HiGHS.jl) or
[Gurobi](https://github.com/jump-dev/Gurobi.jl) is also needed.

## How to Use the Documentation

- **Quick Start**: one complete model. Start here.
- **User Guide**: each modeling object, with runnable examples.
- **API Manual**: docstrings, organized like the User Guide.
- **Development**: contributing, extending, and style conventions.

## Reference

- [JuliaCon 2022 Proceedings](https://proceedings.juliacon.org/papers/10.21105/jcon.00117)
- [Perez and Grossmann (2023)](https://arxiv.org/abs/2303.04375)
- [Generalized Disjunctive Programming](https://optimization.cbe.cornell.edu/index.php?title=Convex_generalized_disjunctive_programming_(GDP))
- [Disjunctive Inequalities](https://optimization.cbe.cornell.edu/index.php?title=Disjunctive_inequalities)

## Citing

[![DOI](https://proceedings.juliacon.org/papers/10.21105/jcon.00117/status.svg)](https://doi.org/10.21105/jcon.00117)

If you use DisjunctiveProgramming.jl in your research, please cite:

```latex
@article{Perez2023,
  title = {DisjunctiveProgramming.jl: Generalized Disjunctive Programming Models and Algorithms for JuMP},
  author = {Hector D. Perez and Shivank Joshi and Ignacio E. Grossmann},
  journal = {Proceedings of the JuliaCon Conferences},
  year = {2023},
  publisher = {The Open Journal},
  volume = {1},
  number = {1},
  pages = {117}
}
```

## Release Notes

Prior to `v0.4.0`, the package did not use JuMP's extension capabilities. For
those releases, see [Perez, Joshi, and Grossmann, 2023](https://arxiv.org/abs/2304.10492v1)
and the [JuliaCon 2022 Talk](https://www.youtube.com/watch?v=AMIrgTTfUkI).

## Contributing

Contributions and issues are welcome. See
[Getting Started](@ref contribute_guide).
