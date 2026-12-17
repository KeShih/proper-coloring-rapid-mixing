# Uniform Potts mixing and rational counting in Lean

This package accompanies [*A Proof of Jerrum’s Conjecture on Graph Colorings*](../paper/v3-extend.pdf) (v3-extend). It uses Lean 4.33.1 and the Mathlib revision pinned by the Lake manifest. See [Bit.lean](Bit.lean) for the checked targets, [the proof audit](reports/bit-replay.txt) for the results and [the counting notes](Counting.md) for the cost model.

## Theorems

| Manuscript | Lean entry point | Formal conclusion |
| --- | --- | --- |
| G | [Thermal.theoremG](Thermal/Uniform.lean#L53) | Entropy tensorization and worst-start discrete-time heat-bath mixing with a common constant, including zero temperature |
| C | [Bit.Work.theoremC](Bit/Statements.lean#L32) | Ordinary colorings for binary q at least the maximum degree |
| F(i) | [Bit.Work.theoremFi](Bit/Statements.lean#L46) | List Potts counting for rational edge factors at or above the effective-degree threshold |
| Corollary 1.1 | [Bit.Work.corollary_1_1 and polynomial_exceptions](Bit/Corollary.lean#L47) | List Potts counting under a polynomial bound on the number of exceptional assignments |

The counting results prove exact support, relative error with the requested confidence and polynomial bounds on random bits, output width and the explicitly defined register cost. The interpretation of the cost primitives as implementations on a bit machine is outside this proof. The schedule here is more conservative than the manuscript's refined random-bit bound.

The mixing theorem assumes $q\ge 2$ and $q\ge (1+\varepsilon)(1-B)\Delta$ for $0\le B\le 1$. [Allowed](Thermal/Parameters.lean) excludes exactly the pairs with both $q=\Delta+1$ and $\varepsilon\Delta\le 1$. [Explicit](Thermal/Explicit.lean) defines the Gibbs law and the heat-bath matrix. The mixing bound covers a nonempty graph and every error in (0, 1/2]. It bounds both the first satisfactory time and all integer times beyond the real threshold.

## Proof map

The positive-temperature argument works with arbitrary pinnings and external weights. The weighted projection bound and the entropy induction appear in [Field](Thermal/Field.lean), [Projection](Thermal/Projection.lean) and [Tensor](Thermal/Tensor.lean). The small-instance analysis bounds rare configurations directly by a scalar logarithm inequality in [SmallScalar](Thermal/SmallScalar.lean). For the initial phase [Cover](Thermal/Cover.lean) tracks the weight of edges between unvisited vertices. [Coupon](Thermal/Coupon.lean) combines this invariant with entropy decay. [Reversible](Thermal/Reversible.lean) identifies density evolution with the explicit transition probabilities. [Cold](Thermal/Cold.lean) identifies the endpoint with the proper-coloring chain.

The exceptional-vertex proof uses an incidence copy per possible neighbor. Inactive copies are isolated with singleton lists. [Partition](Thermal/Partition.lean) proves an exact decomposition including edges between two exceptional vertices. [Branches](Thermal/Branches.lean) gives each of the R subproblems failure budget δ/(R+1), which also handles R = 0.

## Reproduction

From the root of this repository with elan installed, run the following commands.

~~~sh
cd uniform-potts
lake exe cache get
sh verify.sh
~~~

[The verification script](verify.sh) builds the root module, prints the axioms used by each target and runs the replay. The replay starts from an environment containing only the external library modules. The [replay report](reports/bit-replay.txt) records 22,575 checked declarations, including 16,356 theorems in 1,015 project modules. Of these, the 104 Thermal and Bit modules contributed 1,280 theorems. The replay excludes 37 compiler-generated runtime helpers attached to checked definitions. It checks all repeated proof bodies and audits the transitive dependencies, including dependencies in the external libraries. Only `propext`, `Classical.choice` and `Quot.sound` occur as axioms. This is a replay by the official Lean kernel. The separate [root log](reports/Bit.txt) reports the axiom set for each named theorem.

## Sources

This package depends on [optimal-coloring](../optimal-coloring/) and its local Lake dependencies. The positive-temperature arguments adapt several uniform-measure proofs from that package. The replay program extends the earlier project replay. See the [repository license](../LICENSE).
