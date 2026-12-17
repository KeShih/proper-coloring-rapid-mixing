# Graph coloring and list Potts counting in Lean

The rational counting procedures in [v3-extend](../paper/v3-extend.pdf) cover binary palettes, explicit lists and exceptional vertices. The formal procedures use the earlier sampling schedule described below.

## Checked claims

* [Bit.color_rational](Bit/RationalClaim.lean) treats binary q at or above the maximum degree. If the union bound makes the all-assignments estimate accurate, the program returns q to the power n and uses no random bits. The complementary branch bounds the explicit palette by twice the edge count times the ceiling of the reciprocal accuracy.
* [Bit.list_rational](Bit/RationalClaim.lean) treats rational edge factors and finite lists. The hypothesis is the sum of the deficits of incident edges at each vertex bounded by its list length. The proof covers exact support, relative error, failure probability, fair-tape length and the binary widths of the numerator and denominator of the returned rational on every tape.
* [Bit.exceptional_rational](Bit/Exceptions.lean) handles exceptions by conditioning. The bounds are polynomial in the number of assignments to the exceptional vertices. An empty exceptional list gives zero branches.
* [Bit.Decision.test_iff](Bit/Decide.lean) verifies the exact decision procedure with a worst-case recursion count. [Bit.Decision.step_eq](Bit/Dyadic.lean) implements a tree sweep by bounded graph searches and exact threshold comparisons. [Bit.Wire.residual](Bit/Wire.lean) proves that the block decoder can use ordinary disjoint fields. [Bit.final_cast](Bit/Rational.lean) identifies the rational arithmetic with the real-valued proof on each tape under the stated assumptions.

## Worst-case resource statements

The [main statements](Bit/Statements.lean) and the [exceptional-vertex statements](Bit/Corollary.lean) choose the coefficients and degree before the input graph, lists, rational parameters and bit string. See [Scheme](Bit/Family.lean), [Estimate](Thermal/SumTape.lean) and [Fits](Bit/Width.lean) for the definitions. Every tape returns zero on zero instances and a strictly positive rational on positive instances. The all-zero tape therefore determines positivity. The relative-error claim averages over the uniform distribution on all bit strings of the specified length.

[The input measures](Bit/Meter.lean) include the vertex and edge counts, binary data widths, the ceiling of the reciprocal relative error and the binary logarithmic confidence term. The list version charges every color occurrence and each public name's width. The color version charges the palette in binary. For exceptions, the combined bound adds the assignment count R. The specialization `polynomial_exceptions` gives a polynomial in the original mass for each fixed polynomial cap on R. The assignment count may be zero.

## Cost model

* [Work](Bit/Work.lean) defines an extensional output and a counter. Composition adds the counters. A materialized table is charged for all of its rows. The cost of scanning a table includes rows past any possible early exit.
* [Arithmetic](Bit/Arithmetic.lean) charges a cubic tariff in the width of scalar operands. Its accumulator bounds cover sums and products of unreduced ratios by bounding a common denominator. [BatchJob](Bit/BatchJob.lean) and [MiddleJob](Bit/MiddleJob.lean) handle the frequency estimates and median.
* [SolveJob](Bit/SolveJob.lean) covers the recursive support test. [SweepJob](Bit/SweepJob.lean), [StepJob](Bit/StepJob.lean) and [HitJob](Bit/HitJob.lean) cover the graph searches, conditional flags and repeated steps. [Plan](Bit/Plan.lean) and [AssembleJob](Bit/AssembleJob.lean) charge preparation and recombination. [ExceptionalJob](Bit/ExceptionalJob.lean) adds the assignment table and the branch sum.
* [Family](Bit/Family.lean) charges control and addressing on top of the work counter. [Polynomial](Bit/Polynomial.lean), [Growth](Bit/Growth.lean) and [ExtraGrowth](Bit/ExtraGrowth.lean) prove polynomial growth of the explicit bounds.

## Scope

The register model allows costs to be specified at the operation site. Lean verifies the output and the resulting cost inequalities for these particular jobs. The model uses finite-set indexing equivalences, graph and component tables, and assigned charges for setup and enumeration. The primitive charges and materialization conventions are part of the model. There is no formal reduction to a fixed bit-machine instruction set or proof about the runtime of compiled Lean code. The polynomial fair-bit proof uses a conservative schedule and does not establish the sharper exponent in the manuscript's running-time proposition.

See the [reproduction instructions](README.md#reproduction) and the [replay report](reports/bit-replay.txt).
