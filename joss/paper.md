---
title: >-
  DisjunctiveProgramming.jl: A Julia Package for Generalized Disjunctive
  Programming


tags:
  - Julia
  - Mixed-Integer Programming
  - Generalized Disjunctive Programming
  - Logical Constraints
authors:
  - name: Daniel Nguyen
    affiliation: 1
  - name: Hector David Perez
    affiliation: 2
  - name: Joshua Pulsipher
    corresponding: true
    affiliation: 1
affiliations:
 - name: University of Waterloo
   index: 1
 - name: TBD
   index: 2
date:  18 December 2026
bibliography: paper.bib
---

# Summary

Generalized Disjunctive Programming (GDP) [@raman1994modelling;
@grossmann2013systematic] models optimization problems in which discrete choices
determine which constraints apply. To illustrate, consider a process synthesis
problem where each unit, such as a reactor, may be included or left out and, if
included, has multiple design choices (e.g., stirred-tank or plug-flow), each
governed by its own design equations, costs, and operating limits. The units
also interact, so the choice made for one affects the others. Defining a
separate problem for every combination of choices quickly becomes impractical.
GDP instead embeds this hierarchical logic in a single optimization problem.

`DisjunctiveProgramming.jl` is a Julia package that brings GDP to `JuMP.jl`. The
package lets users declare logical variables (True/False), disjunctions, and
logical propositions using familiar syntax. The workflow from a GDP to a
mixed-integer program (MIP) that solvers readily accept is automated.

`DisjunctiveProgramming.jl` is arguably the most feature-rich GDP package
available. It offers a range of solution methods, supports vector and conic
constraints, and extends to problems with dynamics or uncertainty through
`InfiniteOpt.jl` [@pulsipher2022infiniteopt] and to embedded decision trees
through `MathOptAI.jl`.

By separating the model from the method used to solve it, the package makes GDP
methods accessible to researchers with GDP problems to solve, and provides a
common platform for those developing new methods. It has already supported
research ranging from production scheduling [@mazzadi2026scheduling] to quantum
annealing [@macielxavier2024qubo].

# Problem Class

`DisjunctiveProgramming.jl` targets optimization problems that contain
continuous and discrete decisions. It represents discrete decisions as
disjuncts, which contain constraints that hold when their logical indicators are
True. Such problems are known as Generalized Disjunctive Programs in the process
systems engineering literature [@grossmann2013systematic;
@trespalacios2014review].


GDP is used to model alternative sets of constraints, which can be linked
through logical propositions. The components are as follows:

- **Global constraints** ($g(x) \leq 0$): constraints that must always hold,
  regardless of which disjuncts are selected.
- **Logical variables** ($Y_{ki}$): True/False variables that indicate whether
  disjunct $i$ of disjunction $k$ is selected.
- **Disjuncts** ($i \in D_k$): the alternatives within disjunction $k$. Each
  pairs a logical variable $Y_{ki}$ with constraints $h_{ki}(x) \leq 0$ that
  must hold when $Y_{ki}$ is True.
- **Disjunctions** ($k \in K$): the choices to be made. Each joins its disjuncts
  with the "or" operator ($\bigvee$).
- **Logical constraints** ($\Omega(Y) = \text{True}$): rules that relate the
  logical variables, such as selecting exactly one disjunct per disjunction or
  requiring one choice whenever another is made.

Together, these components form the general GDP [@raman1994modelling]:

$$
\begin{aligned}
\min_{x, Y} \quad & f(x) \\
\text{s.t.} \quad & g(x) \leq 0 \\
& \bigvee_{i \in D_k} \begin{bmatrix} Y_{ki} \\ h_{ki}(x) \leq 0 \end{bmatrix},
  && k \in K \\
& \Omega(Y) = \text{True} \\
& x \in X, \quad Y_{ki} \in \{\text{True}, \text{False}\},
  && k \in K, \; i \in D_k
\end{aligned}
$$

where $X$ is the domain of the decision variables.

The decisions in a GDP can also vary over a continuous domain $\mathcal{D}$,
such as time, space, or uncertainty. The variables $x$ and $Y_{ki}$ then become
functions $x(d)$ and $Y_{ki}(d)$ of $d \in \mathcal{D}$, and each disjunction is
enforced at every point in the domain:

$$
\bigvee_{i \in D_k} \begin{bmatrix} Y_{ki}(d) \\ h_{ki}(x(d), d) \leq 0
\end{bmatrix}, \quad k \in K, \; d \in \mathcal{D}
$$

This is called an infinite-dimensional GDP (InfiniteGDP)
[@gondosiswanto2025infiniteopt]. For example, $Y_{ki}(d)$ can represent the
operating mode of a reactor at each time $d$. Finite and infinite decisions can
be combined in the same model.

Both forms let modelers state discrete decisions as they think of them: as
alternatives, each with its own constraints, linked by logical rules. How the
model is then solved is a separate choice. One route is to reformulate the GDP
as a MIP, where each logical variable $Y_{ki}$ is replaced by a binary variable
$y_{ki}$. \autoref{tab:methods} shows the main rows that several methods produce
for a disjunct constraint $h_{ki}(x) \leq 0$.

| Method | Main rows | Added terms |
|:----------------|:-----------------------------|:-------------------------|
| Big-M [@raman1994modelling] | $h_{ki}(x) \leq M_{ki} (1 - y_{ki})$ | $M_{ki}$: constant that relaxes the row when $y_{ki} = 0$ |
| Multiple Big-M [@trespalacios2015mbm] | $h_{ki}(x) \leq \sum_{j \in D_k, j \neq i} M_{kij} \, y_{kj}$ | $M_{kij}$: constant that relaxes the row when $y_{kj} = 1$ |
| Hull [@balas1985disjunctive] | $y_{ki} \, h_{ki}(v_{ki} / y_{ki}) \leq 0$, $\; x = \sum_{i \in D_k} v_{ki}$ | $v_{ki}$: copy of $x$ for disjunct $i$ |
| P-Split [@kronqvist2022psplit] | $h_{kis}(x) \leq \sum_{j \in D_k} \alpha_{kis}^{j}$, $\; \sum_{s=1}^{P} \alpha_{kis}^{i} \leq 0$ | $\alpha_{kis}^{j}$: bound on part $s$ of $h_{ki} = \sum_{s=1}^{P} h_{kis}$ when $y_{kj} = 1$ |
| Indicator | $y_{ki} = 1 \Rightarrow h_{ki}(x) \leq 0$ | None, but requires solver support. |

: Main rows produced by different reformulations, where exactly one disjunct is
selected ($\sum_{i \in D_k} y_{ki} = 1$). \label{tab:methods}

The other route is to pass the GDP directly to a solver that uses its logical
structure, for example through logic-based outer approximation
[@turkay1996logic]. `DisjunctiveProgramming.jl` supports both routes.

# Statement of need

`DisjunctiveProgramming.jl` is intended for researchers and practitioners whose
problems have conditionally enforced constraints. Referring back to the example
in the Summary, the design equations are selected depending on which reactor
(i.e., stirred-tank or plug-flow) is selected.

Unless a solver explicitly supports discrete logic, it requires problems in MIP
form to model discrete choices. Different MIPs can be produced from the same
model, and two key properties matter: how tightly the relaxation can approximate
the original problem, and how large it is (number of variables and constraints).
These two properties often conflict, examples being Big-M and Hull, where Big-M
introduces a minimal number of constraints and variables, but is considered a
weak relaxation, while Hull has a tighter relaxation but a larger model
[@trespalacios2014review; @kronqvist2025fifty].

In the modern literature, techniques such as Multiple Big-M
[@trespalacios2015mbm] and P-Split [@kronqvist2022psplit], which are variations
of Big-M and Hull, have been shown to reduce solve times. These techniques are
more involved to formulate, and some require solving subproblems.

Solve times can vary drastically between reformulations, and there is no
absolute ordering to know which MIP formulation will be the best for any given
problem. Therefore, finding a good solution requires deriving and testing
several of the mentioned formulations. This is tedious and error-prone when done
manually, especially when logic becomes more complex (nesting or layered,
different logical propositions, etc.).

For optimization models that require discrete logic, it is often more
interpretable to formulate the problem with True/False logic through
disjunctions than as a MIP in the traditional Big-M [@raman1994modelling] or
Hull [@balas1985disjunctive] form. This is especially true when problems have
multiple layers of logic or nested logic. GDP provides an abstraction layer that
enables users without knowledge of reformulation techniques to pose problems and
recover interpretable solutions [@grossmann2013systematic].

# State of the field

Several tools address the challenge in the Statement of need. They automate the
GDP-to-MIP reformulation, allowing users to model their problem intuitively,
without the need to work out the rigorous MIP form.

`Pyomo.GDP` [@chen2022pyomo] extends the Python-based Pyomo modeling language,
similar to how `DisjunctiveProgramming.jl` extends JuMP. It offers a comparable
set of reformulations (Big-M, Multiple Big-M, Hull, and cutting planes
[@trespalacios2016cutting]) and is widely used in GDP research. It also supports
direct solving of GDPs through GDPopt. `DisjunctiveProgramming.jl` shares its
main reformulations with `Pyomo.GDP`.

GAMS is a commercial modeling system that supports GDP through LogMIP 2.0, which
is part of its Extended Mathematical Programming (EMP) framework [@gams2026emp].
Its documented reformulations are Big-M, Hull, and indicator constraints.

The current version of `DisjunctiveProgramming.jl` (v0.8.0) is a complete
redesign of the original Julia implementation (v0.3.3)
[@perez2023disjunctiveprogramming]. Previously, it supported only two
reformulation techniques and did not defer reformulation as the current package
does. Version 0.3.3 reformulated each disjunction as it was declared, so the
original GDP was not retained, and modifying and re-solving was not possible
(the MIP would have to be rebuilt).

In addition to the above discussion, `DisjunctiveProgramming.jl` is the only GDP
package that supports disjunctions over continuous domains such as space, time,
and uncertainty in a single abstraction (InfiniteGDP)
[@gondosiswanto2025infiniteopt], and provides a suite of reformulations tailored
to these problems [@nguyen2026infinitegdp]. The package also accepts conic
constraints in disjuncts [@bernal2024convex].


# Software design

`DisjunctiveProgramming.jl` maintains a separation between the GDP information
and the MIP formulation. This allows the user to either pass the GDP information
to a supported solver or reformulate it into a MIP before solving. The GDP
information is stored in a datatype called `GDPModel` that is, in essence, a
JuMP model that contains extra logical information (logical variables, disjunct
constraints, logical constraints, etc.). This logical information is used to
reformulate the model into its MIP form through multiple dispatch on subtypes of
`AbstractReformulationMethod`. Because of this separation, the same `GDPModel`
can be reformulated multiple times.

![Workflow of `DisjunctiveProgramming.jl`. A `GDPModel` stores the GDP and is
reformulated when `optimize!` is called. The stored GDP can be solved again with
another method.\label{fig:workflow}](figures/workflow.png){ width=100% }

New methods can be added without changing the modeling interface by creating new
types inheriting from `AbstractReformulationMethod`. The same mechanism supports
extensions within the Julia ecosystem, such as `InfiniteOpt.jl`
[@pulsipher2022infiniteopt], which supports `InfiniteModel`s containing new
constraint types such as ODEs and PDEs. For example, the operating mode of a
reactor is chosen at each point in time, with modes enforcing differential
equations. The unique InfiniteGDP abstraction modifies the established methods
through multiple dispatch on functions of interest. An example of this is
modifying functions responsible for computing sufficient $M$ values (which are
usually scalar values) to compute a function of $M$ instead, such that it is
sufficient over the continuous domain.

Decomposition techniques such as logic-based outer approximation
[@turkay1996logic] and branch and bound are not directly supported in the
package. `DisjunctiveProgramming.jl` addresses this by offering
`DisjunctionSet`, a MathOptInterface set that passes each disjunction directly
to solvers that support it. `DisjunctiveAlgorithms.jl` implements logic-based
outer approximation using this set as a proof of concept. This is analogous to
Pyomo's `GDPopt` package.

# Research impact statement

`DisjunctiveProgramming.jl` has been used in the literature for production
scheduling [@mazzadi2026scheduling], quantum annealing [@macielxavier2024qubo],
and nested disjunctions [@perez2023extensions]. It has also been used as the
basis for the InfiniteGDP abstraction [@gondosiswanto2025infiniteopt], and to
generalize Multiple Big-M, P-Split, cutting planes, and logic-based outer
approximation for InfiniteGDP and benchmark them [@nguyen2026infinitegdp].

# Example

Consider an optimization problem whose feasible region is described by three
disjoint disks. Each disk is represented by a disjunct that contains its disk
constraint.

$$
\begin{aligned}
\min_{x, y, Y} \quad & (x - 0.2)^2 + (y - 5)^2 \\
\text{s.t.} \quad & \bigvee_{i \in \{1, 2, 3\}}
  \begin{bmatrix} Y_i \\ (x - a_i)^2 + (y - b_i)^2 \leq 1 \end{bmatrix} \\
& \text{Exactly}(1, Y_1, Y_2, Y_3) = \text{True} \\
& 0 \leq x \leq 8, \quad 0 \leq y \leq 5.5 \\
& Y_i \in \{\text{True}, \text{False}\}, \quad i \in \{1, 2, 3\}
\end{aligned}
$$

where $(a_1, b_1) = (1, 1)$, $(a_2, b_2) = (4, 4.5)$, and $(a_3, b_3) = (7, 1)$
are the centers of the three disks.

`DisjunctiveProgramming.jl` implements this GDP as follows:

```julia
using DisjunctiveProgramming, Gurobi

model = GDPModel(Gurobi.Optimizer)
@variable(model, 0 <= x <= 8)
@variable(model, 0 <= y <= 5.5)
@variable(model, Y[1:3], Logical)
centers = [(1, 1), (4, 4.5), (7, 1)]
for (i, (a, b)) in enumerate(centers)
    @constraint(model, (x - a)^2 + (y - b)^2 <= 1, Disjunct(Y[i]))
end
@disjunction(model, Y)
@objective(model, Min, (x - 0.2)^2 + (y - 5)^2)

optimize!(model, gdp_method = MBM(Gurobi.Optimizer))

######################## ALTERNATIVE METHODS #######################
# optimize!(model, gdp_method = BigM(100))
# optimize!(model, gdp_method = Hull())
# optimize!(model, gdp_method = PSplit([[x], [y]]))
# optimize!(model,
#     gdp_method = CuttingPlanes(Gurobi.Optimizer, M_value = 100.0))
```


\autoref{fig:disks} shows the feasible region and compares the continuous
relaxations of two of these methods.

![The three-disk example. (a) The GDP minimizes the squared distance to the
star; the optimum lies on the second disk. (b) and (c) Continuous relaxations of
the Multiple Big-M and cutting planes reformulations, with each relaxation's
minimizer (open circle) and lower bound. The cutting planes relaxation adds
three cuts to a Big-M relaxation with
$M = 100$.\label{fig:disks}](figures/disks_mbm_cp.png){ width=100% }


# AI usage disclosure

Generative AI tools, including Claude Code (Anthropic), were used to assist with
software development (specifically test writing, debugging, and docstrings),
documentation drafting, and drafting and language editing of this paper,
including grammar, mathematical notation, and figures. AI tools were not used to
make autonomous design, implementation, or scientific decisions. All AI-assisted
code was thoroughly verified against independent reference implementations and
covered by the test suite. All AI-assisted text was reviewed and edited by the
authors, and technical claims were checked against the implementation, tests,
documentation, and cited literature. The authors are responsible for the final
content of the manuscript, code, and documentation. All pull requests are public
and available for review at
https://github.com/infiniteopt/DisjunctiveProgramming.jl.

# Acknowledgements

We acknowledge contributions from Hector D. Perez, Shivank Joshi, and Ignacio E.
Grossmann during the genesis of this project, as well as support from the
Natural Sciences and Engineering Research Council of Canada under grant
RGPIN-202403997 and support provided from the Department of Chemical Engineering
at the University of Waterloo.

# References
