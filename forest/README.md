# Formal proofs for the main paper

[ForestResults.lean](ForestResults.lean) imports the [original archive](../rising/AllResults.lean)
and checks the additional results below. The numbering follows the [72-page paper](../paper/v4/main.pdf).
The [printed definitions and signatures](verification/statements.txt) are meant for readers
who want to compare a statement with the paper before building the project.

## What is proved

Names in this table have the prefix `Forest.Solutions.`.

| Paper | Statement | Proof |
| --- | --- | --- |
| Proposition 7.2, nonlinear observations and products | [Nonlinear](Targets/Observations.lean) | [nonlinear](Proofs/Nonlinear.lean) |
| Propositions 11.3 and 11.4, a specified list Potts estimator and its running time | [Estimator114](Targets/Estimator.lean) | [estimator](Proofs/Estimator.lean), with [estimator_correct](Proofs/EstSampleTV.lean) in `Forest.Est` |
| Theorem F(i), counting at the effective degree | [SharpCount](Targets/Counting.lean) | [sharp](Proofs/Estimator.lean) |
| Theorem C, a binary palette with $q\ge\Delta$ | [BinaryCount](Targets/Counting.lean) | [binary](Proofs/Binary.lean) and [theoremC](Proofs/Colorings.lean) |
| Theorem E and Section 14, dependence of the entropy constant on the surplus | [EntropyRate](Targets/Mixing.lean) | [entropyRate](Proofs/Entropy.lean) |
| Section 15, lower bounds on every graph | [GraphwiseLower](Targets/Mixing.lean) | [lower](Proofs/Lower.lean) |
| Theorem J, the uniform extremal comparison, including rate zero | [J](Targets/Mixing.lean) | [j](Proofs/J.lean) |
| Theorem K and Proposition C.1, overlapping perturbations | [K](Targets/Mixing.lean) and [WeightedPerturbations](Targets/Observations.lean) | [k](Proofs/K.lean) and [c1](Proofs/C1.lean) |

The structure [MainText](Targets.lean) groups four of these obligations.
Theorem C, Theorems J and K and Proposition C.1 are checked separately. The companion
paper's H, H′, L, M, N, O and P have statements in `Targets/`. This build makes no claim
to prove them. In particular, `Appendix.named` has a premise of type `Appendix`.

### Counting

[Colorings.lean](Proofs/Colorings.lean) states Theorem C directly for
`SimpleGraph (Fin n)`, its Mathlib maximum degree and the number of maps that
separate adjacent vertices. It includes the empty graph and permits a palette of
size zero when the degree bound allows it. The zero test and the randomized
estimator each use one fixed program and one polynomial budget across all inputs.
The estimator halts on every tape of the full time budget, returns a nonnegative
estimate and detects a zero count exactly. [Padding the random tape](Proofs/BitPadding.lean)
preserves the output on each prefix on which the program halts. The proof also
checks that the probability of relative error at most $\varepsilon$ remains at
least $1-\delta$ under the uniform law on the longer tapes.

The [input](Targets/Machine.lean) includes the graph with its isolated vertices
and the binary encoding of $q$. The [reduction](Proofs/BinaryTransfer.lean)
tests $2|E|<\eta q$. In that case the [union bound](Proofs/BinaryBounds.lean)
justifies returning $q^n$ with no coins. Otherwise the full palette fits in
$2n^2\lceil 1/\eta\rceil$ positions per vertex. The
[preprocessing proof](Proofs/BinaryInput.lean) limits the work even on auxiliary
values for which there is no promise. The zero test uses a fixed internal accuracy.

For list Potts inputs the edge factors are rational in $[0,1]$. The
[bit machine](Targets/Machine.lean) has finite control and finitely many stacks of
bits. The programs in the [counting definitions](Targets/Complexity.lean)
run with no oracle. The program in [Proposition 11.4](Proofs/Estimator.lean)
implements the specified estimator on every full tape. With $N=n+m+Q+2$, the
number of fair bits is bounded by

$$
O\!\left(N^9\eta^{-4}\log^3(N/\eta)\bigl(1+\log(1/\delta)\bigr)\right).
$$

The polynomial running time includes the length of the rational input and
accuracy parameters. The sharp tape bound applies to the list estimator.
Corollaries 1.1 and 1.2 use the separate [register cost model](../uniform-potts/Counting.md).
The optional `ExceptionCount` bit-machine statement is outside this report.

### The proof in Part V

The unconditional Lean proof of Theorem A is the earlier routing proof in the
[base library](../rising/). Two steps of the paper's new argument have separate checks.

- [Scores.lean](Proofs/Scores.lean) proves solvability of (18.2) on the support of
  the base law and the identity $\mathbb E[g H_Y]=\mathbb E[d_Y^2]$. The weights are
  $w(y,x)=\rho(x)m_y(x)$. A positive good base report forces every zero-energy test
  to be constant, even when the penalty vanishes.
- [LastStep.lean](Proofs/LastStep.lean) proves the contradiction in Section 22
  directly with unnormalized weights. Given the two weighted comparisons with
  negligible errors, the total weight cannot be bounded below by an inverse polynomial
  while the weight of every bounded size is negligible.

The choice of marks, the derivation of the comparison estimates and the
small-tree bounds for colorings remain to be connected in Lean. Neither of these
two lemmas is used to certify the earlier proof of Theorem A.

## Reproduce the checks

Use Lean 4.33.1 and Python 3.9 or later. Keep this directory next to
[`rising/`](../rising/). From the repository root run

```sh
cd rising
lake exe cache get
cd ../forest
python3 -B check.py -j 2 --replay
```

The first command that uses Lake needs network access or matching local dependencies.
The script verifies both source manifests and builds against the pinned third-party
libraries, excluding existing project Lake objects. By default it requires empty
audit directories. The two local output directories are `rising/.audit-build` and
`forest/.audit-build`. To continue a trusted local build use
`python3 -B check.py -j 2 --resume --replay`. Resume checks source and dependency stamps.
For an independent source build use a clean checkout.

The [queries](verification/statement-queries.txt) print the definitions and theorem
signatures. The script compares the output with the recorded files. It queries all
[266 original declarations](../rising/verification/axioms.txt) and
[23 additional declarations](verification/axioms.txt) again after importing
`ForestResults`, even with `--resume`. Each axiom list must match the recorded one
and may contain only `propext`, `Classical.choice` and `Quot.sound`.

The [build record](verification/source-check.txt) lists the files used for verification
and the compiler warnings. The [replay record](verification/replay.txt) covers the combined entry point.
Regular replay checks its declarations in the imported environment.
Fresh replay checks imported constants as well, starting with an empty environment.
Both use the same official Lean kernel. The [independent checker panel](../proof-checks/)
has a narrower scope, the seven statements of the original announcement.

For interactive work, the [Lake package](lakefile.toml) exposes the same root via
`lake build ForestResults`. The isolated check above is the audit procedure.
