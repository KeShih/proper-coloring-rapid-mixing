# Approximate counting of colorings at zero spare

This package proves in Lean that the number of proper $q$-colorings of a finite simple graph has a fully polynomial randomized approximation scheme for **every** $q \ge \Delta(G)$, including the critical case $q=\Delta$. The sampler, its spectral gap and the estimate of the weighted partition function also hold for explicit lists with $|L(v)| \ge \deg(v)$.

The forest curvature inequality comes from [`../endpoint`](../endpoint/lean/) and the spare-one results from [`../spare-one`](../spare-one/). The whole development, including both, is checked by the Lean 4.33.1 kernel. It uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Main theorem

[`NoSpare.Ordinary.ordinary_target`](NoSpare/Ordinary.lean) has the following parameters:
- a finite nonempty vertex type and a simple graph `G` on it;
- an edge order and an injective ranking of the vertices;
- any natural number `q` with `G.maxDegree ≤ q`;
- any $0<\varepsilon<1$, any $\delta>0$ and any $r \ge 4\log(1/\delta)$.

It proves the following, case by case.

| Case | Conclusion |
|---|---|
| $q=0$ | the count is $0$ |
| $q=1$ | the count is $1$ for an edgeless graph and $0$ otherwise |
| $q=2$ | the count is $2^{c}$ for a bipartite graph with $c$ connected components and $0$ otherwise |
| $G$ contains $K_{q+1}$ | the count is $0$; under the degree bound such a clique is a whole component (`clique_component`) |
| $2m < \varepsilon q$ | $q^n$ is within relative error $\varepsilon$ (`large_palette`), so a palette given in binary needs no sampling |
| $q \ge 3$, no $K_{q+1}$ | the median of $2r+1$ independent batches is within relative error $\varepsilon$ with probability at least $1-\delta$ |

The empty vertex set has exactly one coloring (`count_empty`). In the last row the success probability is computed in the exact product law of the finite-time runs of the chain. `NoSpare.Estimate.law` shows that these weights form a probability distribution.

## Implementation and cost

- **Uniform tickets.** [`NoSpare.Tape.tape_count`](NoSpare/Tape.lean) reads the estimator from one finite tape of tickets drawn uniformly from an alphabet of size $D$. Its success probability is exactly the ideal one.
- **Fair bits.** [`NoSpare.Tape.fair_bits`](NoSpare/Tape.lean) draws each ticket from $B$ fair bits by rejection. This loses at most $TD/2^B$, where $T$ is the number of tickets.
- **Polynomial budget.** Suppose $\varepsilon q \le 2m$, which is every case that samples. Then [`NoSpare.Cost.graph_tickets_le`](NoSpare/Cost.lean) bounds the number of tickets by $10^{17}(8\log(1/\delta)+3)\,n^{54}\varepsilon^{-20}$, uniformly over all graphs, and `alphabet_le` gives $D \le 1302\,n^{13}\varepsilon^{-5}$. The constants are crude.

## Lists

Public lists $A(v)\subseteq\{0,\dots,p-1\}$ with $|A(v)|\ge\deg(v)$ are extended by a private blank label $b_v\ge p$ per vertex. A *partial coloring* assigns each vertex a label of $A(v)\cup\{b_v\}$, with distinct labels on adjacent vertices. At activity $0<a\le1$ it has weight $a^{\#\text{blanks}}$, and $Z_a$ is the total weight.

| Result | Lean declaration |
|---|---|
| $a\,\mathrm{Var}_W(F) \le \tfrac12\sum_{\text{tree flips}} a^{\lvert\text{blanks at either end}\rvert}(F(x)-F(y))^2$ | `NoSpare.blank_poincare` |
| The ticket chain is lazy and reversible, with gap $a/(2n(p+1))$ at $a=1/M$ | `NoSpare.Chain.lazy`, `NoSpare.Chain.gap` |
| Event error at most $\eta$ after an explicit number of steps from the all-blank state | `NoSpare.Chain.event_bound` |
| The median estimate of $Z_{1/M}$ succeeds with probability at least $1-\delta$ | `NoSpare.Estimate.median_success` |
| FPRAS for the number of proper list colorings, given bounded proliferation | `NoSpare.Estimate.list_count` |

**The one extra hypothesis for lists.** Write $N_k$ for the number of partial colorings with exactly $k$ blanks. `list_count` assumes `Proliferation G A p K`, that is, $N_{k+1}\le K N_k$ for all $k$, with $K\ge1$.
- For ordinary colorings, the bounded Brooks repair proves it (`NoSpare.Brooks.ord_proliferation`, $K=n(1+nq)^3$).
- For general lists with $|A(v)|\ge\deg(v)$ it is an explicit assumption of this package. It must fail when the instance has no proper coloring, for example an edge whose two lists equal the same singleton. [`Potts.Backfill.degree_list_count`](../potts/Potts/Backfill/DegreeList.lean) in the Potts package proves it on every colorable instance, decides colorability exactly and gives an unconditional FPRAS.

Everything up to the estimate of $Z_a$ holds without this hypothesis.

## Proof outline

1. **Random flags** (`FlagsProb`). Each vertex independently gets its blank with probability $a$. Summing the counting measures of the flag instances, weighted by their probabilities, gives the weights $a^{\#\text{blanks}}$.
2. **One instance for all flags** (`FlagCubes`, `FlagEmbed`). Every Walsh mode of a flag instance is a mode of the instance with every blank available, with the same rows, coefficients, trees and masses. The flag instance contains exactly the modes whose base blanks and private site are flagged. The weighted forest curvature inequality of the endpoint development is applied to each flag instance separately.
3. **Averaging** (`Averaged`). Fix a state. The flags at its public sites are then independent.
   - Averaging adds $a$ to the penalty of each public site of a winning tree, and a full unit to the penalty of each private mode.
   - The conditional variance of the generator comes only from private modes at public sites.
   - The difference between the two leaves $a\langle F,LF\rangle_W\le 2\|LF\|_W^2$.
4. **Poincaré inequality** (`Poincare`, `Compare`, `BlankGap`).
   - The kernel of the averaged form is spanned by constants. This follows from the one-spare connectivity of the instance with all blanks available, and gives a gap of $a/2$.
   - Single tree flips dominate the forest energy.
   - Generic masses in $[\rho,1]$ give the bound up to a factor $1/\rho$, and $\rho$ tends to one.
5. **Sampler** (`Chain`, `Mixing`). A ticket is a holding coin, a vertex, a label slot and a residue modulo $M$. A move into a blank is accepted only on residue zero, and each tree flip has exactly one proposal. A warm-start $L^2$ argument with unnormalized weights gives the event bound.
6. **Counting** (`EdgeBlank`, `Partition`, `Estimate`, `CountList`). Insert the edges with the vertex set fixed. Blanking one endpoint maps failures injectively to successes, so each ratio is at least $a/(1+a)$. With $8aK\le\varepsilon$, a relative $\varepsilon/2$ estimate of $Z_a$ is a relative $\varepsilon$ estimate of the count.
7. **Repair** (`BrooksRigid`, `BrooksSwap`, `BrooksRecord`). Suppose no short repair exists. Then the neighborhood of a blank is rigid: the terminals are leaves of their two-colored paths, and the interiors of those paths are saturated. One preliminary Kempe swap breaks rigidity. A record of the blank, two swaps and one recoloring decodes the input, so $N_{k+1}\le n(1+nq)^3N_k$.

## Reproducing the checks

Keep the repository layout. This package imports `../spare-one`, which imports `../endpoint/lean`. From the repository root, run

```sh
cd zero-spare
lake exe cache get
lake build NoSpare
lake env lean -j1 Check.lean
lake env lean -j1 --run Replay.lean
```

[Check.lean](Check.lean) prints the [axioms of the key theorems](verification/axioms.txt). [Replay.lean](Replay.lean) loads the external libraries as its base environment. It collects the project modules reachable from `NoSpare` and replays their declarations in the Lean kernel. It then follows all dependencies to audit the axioms.

The [recorded run](verification/replay.txt) replayed 5,616 declarations, including 3,631 theorems, across 246 project modules. It also rechecked 41 repeated proofs under fresh names. The 27 `NoSpare` modules contributed 485 declarations, including 405 theorems. The only axioms found were `propext`, `Classical.choice` and `Quot.sound`.
