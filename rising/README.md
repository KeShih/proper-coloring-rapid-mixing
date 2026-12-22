# Lean companion to A Proof of Jerrum’s Conjecture on Graph Colorings

*Rapid Mixing with Two Spare Colors and Counting with None*

[AllResults.lean](AllResults.lean) is the single entry point. This source archive
contains the entire local import closure, comprising 1,126 Lean modules. It includes
the proofs behind the original announcement, the entropy and mixing extensions,
and selected portions of the subsequent arguments. All external Lean libraries are pinned
in [lake-manifest.json](lake-manifest.json).

Section 34 of the manuscript gives the scope of the formal proofs.
[Browse the statements and proofs](verification/index.html) in an ordinary
browser. This offline page contains the Lean statements, axiom reports and
source declarations with links to their files. Use the full files for section
variables, notation and imports. The [source index](verification/declarations.tsv)
uses one-based line and column numbers. A blank axiom column marks a definition
listed for reference.

To check the meaning of a theorem before running Lean, read the [printed definitions
and theorem statements](verification/statements.txt). The input commands are
in [statement-queries.txt](verification/statement-queries.txt). These include
72 definitions, including the two chains and the allowed Potts parameters, and the statements
of the 266 audited declarations in order.

## Reproduce the checks

Use the toolchain in [lean-toolchain](lean-toolchain) with Lean 4.33.1.
Run the commands from this directory after extraction. Lean's Lake commands
fetch external dependencies, so a first build requires network access or a
matching local cache. Before building, verify the archive on macOS with
`shasum -a 256 -c SHA256SUMS`, or on Linux with `sha256sum -c SHA256SUMS`.

```sh
lake exe cache get
python3 -B rebuild.py -j 2 --replay
```

The Python script requires Python 3.9 or later. It reads the import graph
from [imports.json](imports.json), builds the project in dependency order
and checks all 266 axiom reports. The option `--replay` also runs
`leanchecker --fresh --verbose AllResults`. Replays may take substantially
longer than elaborating one module. To resume a build after an interruption,
use `--resume` with the same toolchain and dependencies. Keep Python assertions
enabled. To reproduce the statement printout after this build, run

```sh
LEAN_PATH="$PWD/.audit-build:$(lake env printenv LEAN_PATH)" lean -j1 --stdin < verification/statement-queries.txt
```

For the source ranges, replace the input file in that command with
[range-queries.txt](verification/range-queries.txt). The [raw output](verification/range-data.txt)
gives the name, module and three line and column pairs for the start of the
declaration, its selected name and its end. Lean uses one-based lines and
zero-based columns here.

To use an existing third-party cache, set `THIRD_PARTY_LEAN_PATH` to a path
list of the library directories for the matching external packages. The
script builds into `.audit-build`, places that directory before the external
libraries, and rejects a package path containing any of the local project roots.
It does not need cached project objects.

The corresponding Lake commands are

```sh
lake build AllResults
lake env leanchecker --verbose AllResults
lake env leanchecker --verbose --fresh AllResults
```

The records shipped here are for the isolated source build. Both forms of
replay use the same official Lean 4.33.1 kernel.

## Main claims and primary entry points

[Claims.lean](Claims.lean) restates the seven original guarantees using
explicit transitions, distances, entropy and counting procedures. It is
identical to the file in the announcement's verification package. It proves
`PaperClaims.A`, `PaperClaims.B`, `CountClaims.C`, `TreeClaims.D`,
`PaperClaims.E`, `CountClaims.F_count` and `PottsClaims.F_mix` by applying
the development. All seven are in the axiom report. This is a statement
comparison within Lean. It uses the same kernel as the remaining modules.

| Claim | Declarations or source files |
| --- | --- |
| A. Uniform polynomial mixing with two spare colors | `Endpoint.polynomial_mixing`, `Endpoint.theoremA`, `Potts.Jerrum.jerrum_polynomial_mixing`, `Optimal.polynomial_mixing_time` |
| B. Both chains with fixed relative slack | `Optimal.optimal_mixing_time` |
| C. Counting at q ≥ Δ | `CountClaims.C`, `NoSpare.Ordinary.ordinary_target`, `NoSpare.Tape.fair_bits`, `NoSpare.Cost.graph_tickets_le` |
| D. Tree flips | `SpareOne.sampler_gap`, `SpareOne.sampler_mixing` |
| E. Entropy for colorings | `Optimal.uniform_tensorization` |
| F. Counting and positive-temperature mixing | `CountClaims.F_count`, `Potts.Final.list_potts_fpras_names`, `Potts.list_potts_mixing` |
| G. Optimal Potts mixing under the stated exceptions | `Thermal.theoremG` |
| Corollaries 1.1 and 1.2 | `Thermal.Exceptions.corollary_1_1`, `Rising.Fields.field_fpras`, `Rising.Fields.Warm.field_mixing` |
| I and J. Serial and parallel exchanges and the low-temperature rate | [Rising.lean](Rising.lean), detailed below |

The counting development uses a register model and records random-bit and work
bounds. An implementation of the primitives on a bit machine and the sharper
complexity estimate in the article are outside this verification. Some proofs
use different intermediate arguments or polynomial prefactors from the paper.

## Locate a statement

The names below have the prefix `Rising.` and are searchable in the source.
The paper uses β for the weight of a monochromatic edge. The Lean parameters
`B` and `B e` have this meaning. The paper’s cold-edge cutoff b is usually
`t` in the source. The parameter η is the probability of inviting a neighbor.

| Manuscript | Lean declarations |
| --- | --- |
| Theorem 9.1, entropy after arbitrary feasible pinnings | `Soft.entropy_with_exchanges`, `Soft.pinned_one_site` |
| Proposition 11.1, optimal variance constant | `Sharp.sharp_variance` |
| Proposition 11.1, lower bounds for the two single-site chains | `Sharp.sharp_mixing` |
| Section 11, lower bound for flips of size at most ℓ | `Sharp.cost_of_size_limit` |
| Theorem I(i), serial flips | `serial_chains`, `Serial.tree_mixing` |
| Corollary 12.1, a nearby second spare | `Nearby.mixing` |
| Proposition 12.2, unequal temperatures and proposals | `Soft.unequal_temperatures`, `Soft.default_pair`, `Soft.proposal_mixing`, `Soft.proposal_law` |
| Theorem J, worst-case mixing with optional pair updates | `Low.theoremJ`, `Low.upper`, `Low.lower` |
| Fixed relative surplus with a positive probability of a pair update | `Low.slack`, `Low.uniform` |
| Theorem 13.1, entropy for a pair of colors | `Parallel.colorwise`, `Parallel.colorwise_full` |
| Theorem I(ii), parallel flips | `Parallel.mixing`, `Parallel.wsk_logarithmic` |
| Section 13, matching examples and the two-color case | `Matching.lower`, `Matching.wsk_lower`, `Matching.clock`, `Parallel.one_round` |

### Conventions for reading the statements

* `Soft.Fits` records a positive lower bound S on list size minus effective
  degree, together with the upper bound (r − 1)S on every effective degree.
  The colors in each list have unit activity. The weights of distinct edges may differ.
  A pinned function can be extended by zero off the supported fiber.
  The exchange sum counts both orders of an edge, which changes an unspecified
  constant by at most a factor of two.
* In `serial_chains` take the constant sequence P = 1 and α = 1 to read off a
  tree-flip bound with no free flip parameter. The identification with the
  earlier tree-flip kernel is explicit in `Serial.tree_mixing`.
  In `Parallel.mixing` the Boolean `short` selects components with at most
  two vertices when true and all eligible components when false.
* `Sharp.surplus d q` means q/(q − d). The predicates `BothLower` and
  `SizedLower` give the factors R/40 and R/(80ℓ), respectively, in front
  of n log(n/δ). They are worst-start lower bounds for 0 < δ ≤ 1/4.
* `Low.theoremJ` chooses its constant before n, β, η, and δ. The upper
  bound holds for maximum degree at most q − 1. The lower bound uses a graph
  with maximum degree exactly q − 1 and n vertices for every n ≥ 1024q².
  The hypotheses include β + η > 0 and 0 < δ ≤ 1/4.

### Comparison with the three heat-bath bounds

The reference is [Boban et al., Theorems 1.1, 1.3 and 1.4](https://arxiv.org/pdf/2612.26738v1#page=3).
The declarations below are in [Comparisons.lean](Comparisons.lean).

* `Rising.Comparison.colorings` and `Rising.Comparison.potts` take εΔ > 1.
  The Potts degree threshold is independent of β. The one-color case is handled separately.
* `Rising.Comparison.list_heat_bath` assumes s ≥ 2 and s ≥ q/r.
  The proof identifies the state space, stationary probabilities, update kernel,
  and total variation distance with those of the standard list heat bath.
* Each statement gives the least worst-start time for every 0 < δ < 1, with
  bound C n log(2n/δ). The comparison concerns these three applications.
  It makes no claim about the general entropy criteria in the cited paper.

The fourth check, `Rising.Comparison.weighted_parameters`, verifies the
parameter substitution in the comparison with the [weighted list Potts
bound of Halldórsson and Trehan](https://github.com/magnusmhalldorsson/entropy-random-restrictions/blob/323c51a/checks/potts/BlockRefresh.md).
For every fixed ε it gives a single positive ξ for the whole range of
Theorem G. This checks the hypotheses of their criterion only. Their
external proof is not an import of this package.

## Selected formal steps of the later arguments

These modules establish intermediate results. Theorems H, H′ and K through P,
Proposition 7.2, the radius windows of Corollary 1.5 and Section 31.8, and the
associated complexity reductions have no complete Lean proof in this package.

| Manuscript | Selected sources and what is checked |
| --- | --- |
| K and Section 14 | [OverlapTilt](OverlapTilt.lean) verifies how the conditional variance inequalities change under overlapping tilts. [GroupLift](GroupLift.lean) and [GroupObstruction](GroupObstruction.lean) cover clique counts, weights and the two-center example. |
| H′ and L | [FactorRadius](FactorRadius.lean), [FactorWalk](FactorWalk.lean), [MatrixContraction](MatrixContraction.lean), [MatrixLoss](MatrixLoss.lean), [RowProjection](RowProjection.lean) and [ReportComparison](ReportComparison.lean) check the height, walk, report and variance estimates under their hypotheses. |
| Fixed fields | [FieldReduction](FieldReduction.lean) combines the amplification and transfer calculations and the partition bounds for the two-color reduction. |
| Corollary 1.4 | [JointIntervals](JointIntervals.lean) and [LinearFraction](LinearFraction.lean) bound the oscillation of a joint law and the log derivative of the ratio of two linear forms. |
| Corollary 1.5 and Proposition 31.5 | [Discounted](Discounted.lean) proves the local comparisons, and [CoreEntropy](CoreEntropy.lean) derives the excess bound from the entropy inequality and controls the cost along a path. [Window](Window.lean) verifies the two path identities and log error on deleting positive edges. |
| Propositions 31.6 and 31.7 | [LogWindow](LogWindow.lean) checks the excess estimate, the sum over a given assignment of factors to sites, the interpolation price, the likelihood product, the rejection identity and the subdivision bound for grouped alphabets. |
| Lemma 31.9 | [BundleTransfer](BundleTransfer.lean) verifies the product of the reduced tables, the term for the colors inside the larger class and the two eigenvalues. [BundleRates](BundleRates.lean) checks simultaneous control of the two errors and the radius given the rate estimates. |
| M and N | [BalancedPath](BalancedPath.lean), [BalancedRatio](BalancedRatio.lean), [BalancedBounds](BalancedBounds.lean), [BalancedMoments](BalancedMoments.lean), [BalancedCompare](BalancedCompare.lean) and [FormalLoop](FormalLoop.lean) verify the path estimates, the deletion induction, the positive comparison given its expansion, and algebraic centering. |
| Large alphabets | [RankCut](RankCut.lean) proves the dimension and projection estimates. [RankSeries](RankSeries.lean) gives absolute convergence, operator error and the exact endpoint given dyadic approximants. [RankProduct](RankProduct.lean), [RankDeletion](RankDeletion.lean) and [RankMarked](RankMarked.lean) check the budget for exceptional edges, the deletion bounds and the marked sum from the coefficient and counting hypotheses. |
| Lemma 32.5 and Corollary 32.6 | [WalkTrace](WalkTrace.lean) gives support, minorization, decay and trace estimates for a finite transition with a positive power. The complex change of variable and the homomorphism algorithm are mathematical arguments. |
| O and Corollaries 1.7–1.8 | [TreeClasses](TreeClasses.lean) gives indicators and stability for families of rooted tree functions. [SoftPenalty](SoftPenalty.lean) and [PenaltyTrace](PenaltyTrace.lean) give contraction and trace bounds for fractional penalties. [WeightedClass](WeightedClass.lean) covers general positive weights with at most one exceptional entry in each row and column. The Class modules cover matchings. [PenaltyPrune](PenaltyPrune.lean) additionally treats truncated sums for substochastic tables. |
| Hard instances for lists | [BinaryEncoding](BinaryEncoding.lean) and [IndependentScore](IndependentScore.lean) check combinatorial identities used in the reductions. |
| Rank two and selecting colors | [BinaryGram](BinaryGram.lean) and [PositiveSpread](PositiveSpread.lean) treat the Gram determinant, transmission through a Potts edge with the specified temperature, and the two-path construction. [RatioTuning](RatioTuning.lean) treats finite approximation of log ratios. |
| Corollaries 33.3 and 33.4 | [SplitLevel](SplitLevel.lean) proves the log derivative calculation, finite choice of extra leaves and the limiting weight under amplification. |
| P | [ThreeState](ThreeState.lean) proves a trace bound by a recurrence for a balanced three-state transition matrix. |

The reductions and full implementations of the algorithms in Part VI remain
outside the formal proofs. In particular, the rank estimates leave the construction
of the induced matching and the polynomial-time enumeration to the paper.

## Evidence

* [Theorem statements and selected definitions](verification/statements.txt)
* [All 266 axiom queries](verification/axioms.txt)
* [Clean source build](verification/source-check.txt)
* [Regular and fresh kernel replays](verification/replay.txt)
* [Verification summary and dependency versions](verification/verification-summary.txt)
* [Warnings from the imported project modules](verification/dependency-warnings.txt)

The original [public development](https://github.com/KeShih/proper-coloring-rapid-mixing)
is cited for context. All local sources used for these checks are in this archive.

