# A Proof of Jerrum’s Conjecture on Graph Colorings

*Rapid Mixing with Two Spare Colors and Counting with None*

**[Paper · 72 pages](paper/v4/main.pdf)** &nbsp; · &nbsp; [TeX source](paper/v4/main.tex) &nbsp; · &nbsp; [Companion paper: counting beyond the maximum degree · 54 pages](paper/v4/beyond.pdf) &nbsp; · &nbsp; [Lean 4 proofs](forest/) &nbsp; · &nbsp; [What is verified](#formal-verification)

Let $G$ be a finite simple graph with $n\ge 1$ vertices and maximum degree $\Delta$, and let $q$ be the number of colors. **For $q\ge\Delta+2$, Jerrum’s chain and the single-site heat bath mix in polynomial time on every graph. For $q\ge\Delta$, proper colorings can be counted approximately.** This settles the questions in [Section 5 of Jerrum’s 1995 paper](https://www.math.cmu.edu/~af1p/Teaching/MCC17/Papers/colorJ.pdf#page=8). All bounds are uniform in $q$ and $\Delta$. The main theorems are proved in Lean 4.

## Main results

Both chains choose a uniform vertex. The [heat bath](proof-checks/Claims.lean#L31) $P$ gives it a uniform color absent from its neighborhood, possibly its current color. [Jerrum’s chain](proof-checks/Claims.lean#L35) $M$ proposes a uniform color from all $q$ and rejects an improper proposal. We write $t_{\mathrm{mix}}(K,\delta)$ for the least number of steps that brings the total variation distance from the stationary law down to $\delta$ from every start, $0<\delta\le 1/2$. In the antiferromagnetic Potts model a monochromatic edge $e$ has weight $\beta_e\in[0,1]$, and $P_\beta$ is its heat bath. Proper colorings are the case $\beta_e=0$.

| Theorem | Hypothesis | Conclusion | Lean entry point |
| --- | --- | --- | --- |
| **A** · Jerrum’s conjecture | $q\ge\Delta+2$ | $t_{\mathrm{mix}}(P,\delta)$ and $t_{\mathrm{mix}}(M,\delta)$ are at most $A n^C\log(1/\delta)$ for absolute constants $A,C$ | [`Optimal.polynomial_mixing_time`](optimal-coloring/Announcement.lean#L107) |
| **B** · Optimal order | $q\ge\Delta+2$ and $q\ge(1+\varepsilon)\Delta$ | Both chains mix in at most $C_\varepsilon n\log(n/\delta)$ steps. For $n\ge n_0(\varepsilon)$ and $\delta\le 1/4$, both need at least $c_\varepsilon n\log(n/\delta)$ on every graph | [upper bound](optimal-coloring/Optimal.lean#L65) · [graphwise lower bound](forest/Proofs/Lower.lean) |
| **C** · Approximate counting | $q\ge\Delta$, given in binary | An FPRAS for the number of proper colorings, with exact detection of zero counts | [`Forest.Solutions.theoremC`](forest/Proofs/Colorings.lean) |
| **D** · Tree flips | lists with $\lvert L_v\rvert\ge\deg(v)+1$ | The tree-flip chain has spectral gap at least $1/(2nq)$ and reaches distance $\delta$ after $2nq(n\log q+\log(1/\delta))$ steps | [`SpareOne.sampler_gap`](spare-one/SpareOne/Mixing.lean#L89), [`sampler_mixing`](spare-one/SpareOne/Mixing.lean#L95) |
| **E** · Entropy factorization | $q\ge\Delta+2$ and $q\ge(1+\varepsilon)\Delta$ | $`\mathrm{Ent}_\mu f\le K_\varepsilon\sum_v\mathbb{E}_\mu[\mathrm{Ent}_v f]`$ for the uniform law $\mu$ | [`Forest.Solutions.entropyRate`](forest/Proofs/Entropy.lean) |
| **F** · List Potts at the effective degree | $\lvert L_v\rvert\ge\sum_{e\ni v}(1-\beta_e)$ | (i) An exact positivity test and an FPRAS for rational $\beta_e\in[0,1]$. (ii) Polynomial heat-bath mixing for $\beta_e\in[b,1]$ with fixed $q$ and $b>0$ | [`Forest.Solutions.sharp`](forest/Proofs/Estimator.lean), [`Potts.list_potts_mixing`](potts/Potts/Mixing/HeatBath.lean#L89) |
| **G** · Optimal Potts mixing | $q\ge 2$ and $q\ge(1+\varepsilon)(1-\beta)\Delta$, except $q=\Delta+1$ with $\varepsilon\Delta\le 1$ | Entropy factorization and $t_{\mathrm{mix}}(P_\beta,\delta)\le C_\varepsilon n\log(n/\delta)$, uniformly in $\beta\in[0,1]$ | [`Thermal.theoremG`](uniform-potts/Thermal/Uniform.lean#L53) |

The constants depend only on what their subscripts show.

- **Counting lists.** Theorem F(i) at $\beta_e=0$ counts proper list colorings with $\lvert L_v\rvert\ge\deg(v)$ and detects zero counts exactly. With full lists and a common $\beta$ the condition reads $q\ge(1-\beta)\Delta$, equality included. Galanis, Guo, He, Štefankovič and Vigoda proved NP-hardness below this threshold.
- **Necessary exceptions.** The pairs excluded in Theorem G are necessary. At $q=\Delta+1$, a coloring of $K_q$ with distinct colors freezes the heat bath as $\beta\to 0$.
- **Sharpness.** On $d$-regular bipartite graphs, the optimal variance constant for sums of one-site functions is $R=q/(q-d)$. For $q\ge d+2$ some graphs force both chains to take $(R/40)\,n\log(n/\delta)$ steps, which is $\Omega(nq\log n)$ at $q=\Delta+2$ ([Proposition 16.1](paper/v4/main.pdf#page=46), Lean: `Rising.Sharp.sharp_variance` and `Rising.Sharp.sharp_mixing`).

**Corollary 1.1 (exceptional vertices).** Let $S$ be the set of vertices that violate the effective-degree condition. If they have only polynomially many joint assignments $\prod_{v\in S}\lvert L_v\rvert$, the FPRAS and zero test of F(i) still apply. For instance, ordinary colorings can be counted for $q\ge d_{(k+1)}$, the $(k+1)$-st largest degree, for any fixed $k$. Lean: [`Thermal.Exceptions.corollary_1_1`](uniform-potts/Thermal/Exceptions.lean#L15).

**Corollary 1.2 (external fields).** Suppose each list entry has an activity $h_v(a)\in[0,1]$. Then counting and mixing hold whenever $\sum_{a\in L_v}h_v(a)\ge\sum_{e\ni v}(1-\beta_e)$. The mixing bound does not depend on the smallest activity. Lean: [`Rising.Fields.field_fpras`](rising/ExternalFields.lean#L364) and [`Rising.Fields.Warm.field_mixing`](rising/FieldMixing.lean#L86).

### Appendices A–C

- **Theorem I (serial and parallel exchanges).** Take lists with $S=\min_i(\lvert L_i\rvert-\deg(i))\ge 1$. (i) If $1+\Delta/S\le r$, tree flips and flip dynamics mix in $C_{r,\alpha}\,n\,(q/S)\log(n/\delta)$ steps. For flip dynamics this requires $\min(P_1,P_2)\ge\alpha>0$. For ordinary colorings with $q\ge(1+\varepsilon)\Delta$ and $q\ge\Delta+1$ this is $O_\varepsilon(n\log(n/\delta))$, even on graphs with frozen colorings. (ii) The Wang–Swendsen–Kotecký chain flips every component of a random color pair at once. It mixes in $C_q\log(n/\delta)$ rounds. Lean: `Rising.serial_chains` and `Rising.Parallel.mixing`.
- **Theorem J (one graph at every temperature).** Allow a pair update with probability $\eta\in[0,1]$. Take $\Delta<n$, $q\ge 2$ and $q\ge(1+\varepsilon)(1-\beta)\Delta$, including the exceptional pairs of Theorem G. Put $r=\beta+\eta$ at $q=\Delta+1$ and $r=1$ otherwise. If $r>0$, the worst mixing time among graphs of maximum degree at most $\Delta$ is of order $(n/r)\log(n/\delta)$ for $n\ge n_0(\varepsilon)$ and $\delta\le 1/4$. Disjoint copies of $K_{\Delta+1}$ with isolated vertices left over attain this order simultaneously for every $\beta,\eta$. If $r=0$ the chain on that graph is reducible. [Lean proof](forest/Proofs/J.lean).
- **Theorem K (overlapping perturbations).** Theorem G survives multiplication of the weight by factors $R_F\in[1-\alpha_F,1]$ on overlapping sets, provided $\max_i\sum_{F\ni i}\lvert F\rvert\alpha_F\le\varepsilon/(4(1+\varepsilon))$. The [Lean proof](forest/Proofs/K.lean) also covers all feasible pinnings. See the [weighted-list version](forest/Proofs/C1.lean).

### Counting beyond the maximum degree

The [companion paper](paper/v4/beyond.pdf) replaces $\Delta$ by the spectral radius $\rho(G)$ of the non-backtracking matrix. Adding leaves can make $\Delta$ arbitrarily large without changing $\rho(G)$. [Appendix D](paper/v4/main.pdf#page=67) of the main paper states the results, which keep their theorem letters.

- **H.** Take the zero-field Potts model with large $q$ on graphs with $\rho(G)\le D$. There is an FPTAS when $(1-\beta)D\le(1-\varepsilon)\sqrt{2q\log q}$. Approximation is NP-hard when $(1-\beta)D\ge(1+\varepsilon)\sqrt{2q\log q}$, even on bipartite graphs.
- **H′ and L.** With external fields the threshold becomes $\theta D=1$, where $\theta=(1-\beta)/(1+\beta)$. Theorem L extends the algorithm to explicit tables on sets of sites.
- **M and N.** For balanced pair tables with entries in $[0,C]$, a bound on $\rho(G)$ slightly above one suffices exactly when $C<2$. Theorem N treats weak fields.
- **O and P.** Theorem O gives two tests for families of weighted lists: if both pass there is an FPTAS for $\rho(G)$ slightly above one, and otherwise approximation is hard. For weighted three-colorings with interaction $A$ and a common field $h$, Theorem P shows that the test is whether $Ah$ is constant.

## One inequality: forest curvature

All results come from one inequality. Fix two colors and exchange them on a component of the subgraph they induce. Keeping only the components that are trees still bounds the variance. A tree with one vertex is a single-site move.

![A two-colored path on four vertices changes orange, teal, orange, teal to teal, orange, teal, orange. Adding the top edge forms a four-cycle whose colors stay fixed.](paper/tree-flip.png)

*A tree flip on a two-colored path. The path flips when the chosen vertex has the smallest rank in its two-color component and every list permits the swap. Adding one edge closes a cycle, and then the chain stays put.*

With $\Delta+1$ colors every vertex of a properly colored $(\Delta+1)$-clique is frozen under single-site updates, yet a tree flip still exchanges two of its colors. The paper derives everything from forest curvature in five parts.

| Part | Content | Results |
| --- | --- | --- |
| [I · Two-color forests](paper/v4/main.pdf#page=13) | Forest curvature, averaging hard constraints, comparison of tree flips with single sites | D |
| [II · Counting with no spare colors](paper/v4/main.pdf#page=27) | A private blank of small weight at each vertex, a linear test for a blank, bit complexity | C, F(i) |
| [III · Mixing at positive temperature](paper/v4/main.pdf#page=35) | Forest curvature averaged over random hard edges | F(ii) |
| [IV · Entropy and optimal mixing](paper/v4/main.pdf#page=37) | Weighted entropy projection, entropy factorization, matching lower bounds | B, E, G |
| [V · The last proof](paper/v4/main.pdf#page=48) | Single-site comparison for $q\ge\Delta+2$. If it failed, there would be random two-color trees whose expected sizes stay bounded while their sizes tend to infinity in probability | A |

## Formal verification

[`ForestResults.lean`](forest/ForestResults.lean) imports the [base library](rising/AllResults.lean) and the additional proofs. The combined Lean 4.33.1 build covers **1,304 project modules**. The [266 original axiom reports](rising/verification/axioms.txt) and [23 additional reports](forest/verification/axioms.txt) use only `propext`, `Classical.choice` and `Quot.sound`. The [replay record](forest/verification/replay.txt) covers the combined entry point.

- **Counting.** In [Theorem C](forest/Proofs/Colorings.lean) the deterministic zero test and randomized estimator are fixed bit programs. The palette size is binary. The estimator receives one fair bit per unit of the time budget and may leave bits unread. The [list Potts estimator](forest/Proofs/Estimator.lean) satisfies both the error guarantee and the fair-bit bound of Propositions 11.3–11.4. The extensions to exceptional vertices and external fields use the [register cost model](uniform-potts/Counting.md).
- **Entropy and mixing.** The additional proofs cover [nonlinear observations](forest/Proofs/Nonlinear.lean), the [explicit dependence on relative surplus](forest/Proofs/Entropy.lean), the [lower bound on every graph](forest/Proofs/Lower.lean) and the uniform statements of [J](forest/Proofs/J.lean) and [K](forest/Proofs/K.lean).
- **Theorem A.** The complete Lean proof uses the earlier routing argument. For the proof in Part V, Lean checks the [score equation and gain identity](forest/Proofs/Scores.lean) and the [final contradiction](forest/Proofs/LastStep.lean). Deriving the weighted comparisons and mass bounds for the chosen trees remains outside that formalization.

The [paper](paper/v4/main.pdf#page=69) describes the scope and remaining differences. The [companion paper](paper/v4/beyond.pdf#page=52) has separate mathematical proofs and selected Lean checks.

### Independent checks of the announcement

[`Claims.lean`](proof-checks/Claims.lean) restates Theorems A–F as seven self-contained statements. They define the transition matrices, total variation distance, entropy and counting guarantees directly. On a Lean 4.36.0 port they passed `lake comparator --paranoid` with six checkers, from source and from exports. The panel used Lean’s kernel in default and paranoid mode, Lean4Lean, nanoda, con-leche and con-ron. The original 4.33.1 export passed a version-matched panel ([report](proof-checks/)). The two Lean modes share one kernel implementation. The heat-bath bound `Endpoint.theoremA` behind Theorem A passed the same six checkers in both Lean versions ([`endpoint/`](endpoint/)).

These reports apply to the announcement. The additional declarations in `forest/` have been checked with the official Lean kernel.

### Rebuild and replay

From a clean checkout with Lean 4.33.1 and Python 3.9 or later, run

```sh
cd rising
lake exe cache get
cd ../forest
python3 -B check.py -j 2 --replay
```

See the [verification instructions](forest/README.md) for the pinned inputs, cache reuse and the difference between regular and fresh replay.

### Further formal results

The packages also prove the following results. The archive audits the counting at $\Delta+1$, Jerrum’s chain and the comparison. The `potts/` replay checks the Metropolis chain, the WSK chain, the zero test and the hardness reductions.

- **Counting at $\Delta+1$.** [`SpareOne.delta_plus_one_fpras`](spare-one/SpareOne.lean#L75) gives a direct FPRAS from tree flips, with an explicit tape of fair bits.
- **Jerrum’s chain and the Metropolis chain.** [`Potts.Jerrum.jerrum_polynomial_mixing`](potts/Potts/Jerrum/HardMixing.lean#L54) shows that for $q\ge\Delta+2$ Jerrum’s chain is positive semidefinite without added laziness, with gap at least $(q-\Delta)/q$ times the heat-bath gap. [`Potts.Jerrum.potts_metropolis_critical`](potts/Potts/Jerrum/Critical.lean#L153) gives polynomial mixing of the Metropolis chain at positive temperature in the homogeneous case of F(ii).
- **WSK dynamics.** [`Potts.WSK.wsk_mixing`](potts/Potts/WSK/Main.lean#L102) proves that for $q\ge 2$ and $q\ge\Delta+1$ the Wang–Swendsen–Kotecký chain is positive semidefinite with gap at least $(q-\Delta)/(q(q-1))$.
- **Zero test for degree lists.** [`Potts.Backfill.degree_list_count`](potts/Potts/Backfill/DegreeList.lean#L55) uses a reversible hole rotor. It decides exactly whether a proper list coloring with $\lvert L_v\rvert\ge\deg(v)$ exists and bounds blank proliferation by $100(n+1)^6$.
- **Hardness below the threshold.** For $q,\Delta\ge 3$ and $q<(1-\beta)\Delta$, [`Potts.Hardness.gapMaxCut_to_pottsThreshold_below`](potts/Potts/Hardness/Unconditional.lean#L56) and [`gapMaxCut_to_sampler_below`](potts/Potts/Hardness/Unconditional.lean#L76) reduce the bounded-degree MaxCut gap problem to approximate counting and to sampling on simple triangle-free $\Delta$-regular graphs. Reading these as NP-hardness uses an external theorem on MaxCut, which is [documented](potts/Potts/Hardness/Complexity.lean) and not assumed as an axiom. It also uses the polynomial-time computability of the reduction, which is not formalized.
- **Comparison with Boban et al.** [`Comparisons.lean`](rising/Comparisons.lean) derives the coloring, Potts and list-coloring bounds of Theorems 1.1, 1.3 and 1.4 of [arXiv:2612.26738](https://arxiv.org/abs/2612.26738) from Theorem G and Proposition A.2.

## Repository layout

The Lean packages refer to each other by relative paths. Keep the layout of a full checkout.

| Directory | Contents | Results |
| --- | --- | --- |
| [`paper/v4/`](paper/v4/) | The paper and the companion paper, with single-file TeX sources | |
| [`forest/`](forest/) | Combined Lean entry point, additional proofs, printed definitions and replay instructions | B, C, E, F(i), J, K, selected steps in Part V |
| [`rising/`](rising/) | Pinned base library with an offline [statement browser](rising/verification/index.html) | A–G, I, Corollaries 1.1–1.2, Proposition 16.1 and related results |
| [`endpoint/`](endpoint/) | The forest curvature inequality and heat-bath mixing at $q\ge\Delta+2$, with a Lean 4.36.0 port and multi-checker records | A (heat bath) |
| [`spare-one/`](spare-one/) | Tree flips with one spare color, and counting at $q=\Delta+1$ | D |
| [`zero-spare/`](zero-spare/) | Private blanks and counting for every $q\ge\Delta$ | C |
| [`potts/`](potts/) | List Potts models: counting, positive-temperature mixing, Jerrum’s chain, WSK dynamics, hardness reductions | F |
| [`optimal-coloring/`](optimal-coloring/) | A common polynomial for both chains, entropy factorization and optimal mixing | A, B, E |
| [`uniform-potts/`](uniform-potts/) | Potts mixing uniform in temperature and register-model costs of counting | G, Corollary 1.1 |
| [`proof-checks/`](proof-checks/) | `Claims.lean` and the Comparator and multi-checker records | A–F |
| [`balanced-cap/`](balanced-cap/) | A separate check for Theorem M of the companion paper | |
| [`lean/`](lean/), [`verification/`](verification/) | The formalization of Version 1, with an interval-arithmetic certificate | |

## Earlier versions

The paper above supersedes these versions, which are kept for reference.

- **v3.** The [extended version](paper/v3-extend.pdf) has a [single-file source](paper/main.tex). There is also the [13-page announcement](paper/v3.pdf).
- **[Version 2](https://hexagonmath.org/2612.00325v2).** This proved Theorem A for the heat bath. Its formalization is `endpoint/`, which [`formalization.yaml`](formalization.yaml) describes.
- **[Version 1](https://hexagonmath.org/2612.00325v1).** For sufficiently large $\Delta$, this gave a spectral gap of order $1/n$ in two cases: $q\ge 1.1555\,\Delta$ on every graph, and $q\ge(1+\varepsilon)\Delta$ on triangle-free graphs. It is formalized in [`lean/`](lean/). The unconditional statement relies on a numerical certificate checked by 180 `native_decide` runs and independently in [`verification/`](verification/).

## License

Released under the [Apache-2.0 License](LICENSE).
