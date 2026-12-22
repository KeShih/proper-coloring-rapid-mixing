# A Proof of Jerrum’s Conjecture on Graph Colorings

*Rapid Mixing with Two Spare Colors and Counting with None*

**[v4 · 72 pages](paper/v4/main.pdf)** &nbsp; · &nbsp; [TeX](paper/v4/main.tex) &nbsp; · &nbsp; [Companion: counting beyond the maximum degree · 54 pages](paper/v4/beyond.pdf) &nbsp; · &nbsp; [Lean archive](rising/) &nbsp; · &nbsp; [v3-extend · 50 pages](paper/v3-extend.pdf) &nbsp; · &nbsp; [v3-short · 13 pages](paper/v3.pdf) &nbsp; · &nbsp; [Lean proofs of A–F](proof-checks/README.md#theorems-a-f) &nbsp; · &nbsp; [Theorem G and counting](uniform-potts/) &nbsp; · &nbsp; [Verification](#verifying-the-proofs)

How many colors does it take to sample a proper coloring by updating one vertex at a time? How many does it take to count colorings approximately? For a graph of maximum degree $\Delta$, **$\Delta+2$ colors suffice for rapid mixing, and $\Delta$ suffice for approximate counting**.

Both papers address the three questions in [Section 5 of Jerrum’s 1995 paper](https://www.math.cmu.edu/~af1p/Teaching/MCC17/Papers/colorJ.pdf#page=8). Let $G$ be a finite simple graph with $n\ge 1$ vertices and a palette of $q$ colors.

| Theorem | Colors | Guarantee |
| --- | --- | --- |
| [A · Jerrum’s conjecture](optimal-coloring/Announcement.lean#L107) | $q\ge\Delta+2$ | Both single-site chains mix in at most $A n^C\log(1/\delta)$ steps for absolute constants $A,C$. |
| [B · Optimal order](optimal-coloring/Optimal.lean#L65) | $q\ge\Delta+2$ and $q\ge(1+\varepsilon)\Delta$ | For every fixed $\varepsilon>0$, both chains mix in at most $C_\varepsilon n\log(n/\delta)$ steps. |
| [C · Approximate counting](zero-spare/NoSpare/Ordinary.lean#L305) | $q\ge\Delta$ | An FPRAS counts proper colorings and detects zero counts exactly. Equality is included. |

In A and B, the [heat bath](proof-checks/Claims.lean#L31) chooses a feasible color uniformly. [Jerrum’s chain](proof-checks/Claims.lean#L35) proposes a uniform color and rejects an improper proposal. Both choose a uniform vertex and start from any proper coloring. The error is total variation distance $0<\delta\le 1/2$.

### New in v4

**[The last proof](paper/v4/main.pdf#page=48) (Part V, pp. 48–56).** For $q\ge\Delta+2$ the comparison with single-site moves costs at most a polynomial in $n$. If it failed, there would be a sequence of random two-color trees whose expected sizes stay bounded while their sizes tend to infinity in probability.

**[Applications of forest curvature](paper/v4/main.pdf#page=57) (Appendix A–C).** Theorems I, J and K treat serial and parallel exchanges, one graph at every temperature, and overlapping perturbations.

**[Counting beyond the maximum degree](paper/v4/beyond.pdf).** Bounds on the non-backtracking spectral radius replace the maximum degree in Theorems H, H′ and L–P. Their proofs mostly use other methods and now form a [companion paper](paper/v4/beyond.pdf). [Appendix D](paper/v4/main.pdf#page=67) of v4 states the results.

**[Lean archive](rising/).** The source archive contains the import closure of 1,126 modules and the axiom reports of 266 audited declarations. Its [`Comparisons.lean`](rising/Comparisons.lean) derives the coloring, Potts and list-coloring regimes of Theorems 1.1, 1.3 and 1.4 of Boban et al. ([arXiv:2612.26738](https://arxiv.org/abs/2612.26738)) from Theorem G and Proposition A.2 of v4. [`balanced-cap/`](balanced-cap/) accompanies the archive. The archive README refers to the section numbers of an earlier draft; the Formal proofs section of [v4](paper/v4/main.pdf#page=69) gives the current scope.

### New in v3-extend

**[Optimal Potts mixing](uniform-potts/Thermal/Uniform.lean#L53) (Theorem G).** For a common edge factor $B\in[0,1]$ and fixed $\varepsilon>0$, the antiferromagnetic Potts heat bath mixes in $O_\varepsilon(n\log(n/\delta))$ steps when $q\ge 2$ and $q\ge(1+\varepsilon)(1-B)\Delta$. The constant is uniform in the temperature except at pairs satisfying both $q=\Delta+1$ and $\varepsilon\Delta\le 1$. The same constant bounds entropy tensorization. A clique shows why these exceptions are necessary.

**[Counting with exceptional vertices](uniform-potts/Bit/Corollary.lean#L47) (Corollary 1.1).** Let $S$ consist of vertices whose lists are smaller than their effective degrees. If the number of assignments $\prod_{v\in S}\lvert L_v\rvert$ is polynomial in the input length, we can still approximate the partition function and detect zeros exactly.

**Sharpness (Proposition 11.1, pp. 27–28).** Over all $\Delta$-regular bipartite graphs with $\Delta\ge 2$, the optimal spectral independence constant is $R=q/(q-\Delta)$ for $q>\Delta$. For $q\ge\Delta+2$, there are families on which both coloring chains require $\Omega(Rn\log n)$ steps at fixed error.

The [single-file source](paper/main.tex) includes the figures and all 43 references. Run `latexmk -pdf main.tex` in `paper/` to compile it with pdfLaTeX.

The [full manuscript](paper/v3-extend.pdf) develops forest curvature in Part I and gives the nine-page single-site comparison in Part V. [Section 23](paper/v3-extend.pdf#page=48) distinguishes the formal statements from the arguments in the paper. The sharpness results and the revised Part V argument have separate mathematical proofs.

### Why flip a tree?

With $\Delta+1$ colors, every vertex of a properly colored $(\Delta+1)$-clique is frozen under single-site updates. A [tree flip](spare-one/SpareOne/KernelProposal.lean) can still exchange two colors on an entire component.

![A two-colored path on four vertices changes orange, teal, orange, teal to teal, orange, teal, orange. Adding the top edge forms a four-cycle whose colors stay fixed.](paper/tree-flip.png)

*Suppose the coin allows a proposal, the chosen vertex has the smallest rank in its two-color component, and every list permits the swap. The path flips. Adding one edge closes a cycle, so the chain stays put.*

[Theorem D](proof-checks/Claims.lean#L200) bounds the spectral gap of this walk. At $q=\Delta$, the counting algorithm introduces temporary [blanks](zero-spare/NoSpare/Chain.lean). [Theorem E](proof-checks/Claims.lean#L129) gives the entropy inequality behind the optimal mixing bound. [Theorem F](proof-checks/README.md#theorems-a-f) extends counting and mixing to list Potts models.

## Verifying the proofs

**v3-extend.** The [new Lean package](uniform-potts/) proves the uniform entropy and mixing bounds in Theorem G and the conditioning argument in Corollary 1.1. The [Lean 4.33.1 kernel replay](uniform-potts/reports/bit-replay.txt) checked 16,356 theorems in 1,015 modules, including dependencies shared with the short paper. The 104 new modules contribute 1,280 theorems. The [axiom audit](uniform-potts/reports/Bit.txt) reports only `propext`, `Classical.choice` and `Quot.sound`.

For [ordinary coloring and list Potts counting](uniform-potts/Bit/Statements.lean), Lean verifies exact zero detection, the relative-error probability and polynomial bounds on random bits, output width and work in an [explicit register cost model](uniform-potts/Counting.md). The model assigns costs to primitive operations. The implementation of those primitives on a bit machine and the sharper random-bit bound in Proposition 15.4 remain outside the formalization.

**v3-short.** The five original Lean 4.33.1 packages contain **1,105 library modules**. A [kernel replay](proof-checks/logs/replay.log) checked 18,180 theorems across those modules and two audit modules. The [seven formal statements](proof-checks/Claims.lean) for A–F use the same three axioms.

The seven statements from v3-short passed [Lean 4.36.0 Comparator on source](proof-checks/logs/source.log) with all six checks enabled on the [compatibility port](proof-checks/inputs/compat.diff). The original 4.33.1 export passed a [version-matched panel](proof-checks/logs/pinned-matched.log). The [verification report](proof-checks/#checker-results) records the scope of each check, including a cross-version failure.

The multi-checker results apply to those seven statements. The extension was replayed with the official Lean kernel. The hardness interpretation in Part IV of this README also uses the external bounded-degree MaxCut gap theorem and a polynomial-time implementation of the reductions. See [the scope of the original checks](proof-checks/SCOPE.md).

## Further results

| Setting | Result | Package | Main declaration |
|---|---|---|---|
| lists, $\lvert L(v)\rvert \ge \deg(v)$ | **FPRAS** for the number of proper list colorings, with exact zero detection | [`potts/`](potts/) | [`Potts.Backfill.degree_list_count`](potts/Potts/Backfill/DegreeList.lean) |
| $q\ge2$ and $q\ge\Delta+1$ | Wang–Swendsen–Kotecký dynamics with spectral gap $\ge (q-\Delta)/(q(q-1))$ and polynomial worst-start mixing | [`potts/`](potts/) | [`Potts.WSK.wsk_mixing`](potts/Potts/WSK/Main.lean) |
| Potts, $\varnothing\ne L(v)\subseteq [q]$, $\lvert L(v)\rvert \ge \sum_{e\ni v}(1-B_e)$, $0<b\le B_e\le1$ | Polynomial worst-start mixing of the single-site heat bath for fixed $q,b$, including equality | [`potts/`](potts/) | [`Potts.list_potts_mixing`](potts/Potts/Mixing/HeatBath.lean) |
| Potts, $\lvert L(v)\rvert \ge \sum_{e\ni v}(1-B_e)$, rational $B_e\in[0,1]$ | **FPRAS** with exact zero detection; hard edges allowed | [`potts/`](potts/) | [`Potts.Final.list_potts_fpras_names`](potts/Potts/Counting/FinalRelabel.lean) |
| Potts, $q<(1-B)\Delta$, $q,\Delta\ge3$, $0\le B<1$ | Approximate counting and TV-$1/4$ sampling on simple triangle-free $\Delta$-regular graphs decide the bounded-degree MaxCut gap | [`potts/`](potts/) | [`Potts.Hardness.gapMaxCut_to_pottsThreshold_below`](potts/Potts/Hardness/Unconditional.lean), [`gapMaxCut_to_sampler_below`](potts/Potts/Hardness/Unconditional.lean) |

### How the proofs fit together

- [`endpoint/`](endpoint/) proves the *forest curvature inequality*. This is a spectral inequality for dynamics that recolor a whole two-colored tree component at once. It is the analytic input to the mixing theorem of Part III.
- [`spare-one/`](spare-one/) applies the same inequality when every vertex has one spare color.
- [`zero-spare/`](zero-spare/) removes the spare color altogether.
- [`potts/`](potts/) extends the averaged inequality to antiferromagnetic Potts models by averaging over random hard edges as well as random blanks (Part IV).
- [Optimal mixing](optimal-coloring/) derives entropy tensorization for colorings. [Uniform Potts mixing and counting](uniform-potts/) extends this argument to variable temperature and verifies the rational counting procedures.

---

## Part I — Counting proper colorings for every $q \ge \Delta$ ([`zero-spare/`](zero-spare/))

Let $Z$ be the number of proper colorings of $G$ with the colors $0,\dots,q-1$, where $q \ge \Delta$ may be given in binary. For any $0<\varepsilon,\delta<1$, the algorithm returns an estimate $\widehat Z$ satisfying

$$\Pr\!\left[|\widehat Z-Z|\le \varepsilon Z\right]\ge 1-\delta.$$

[`NoSpare.Ordinary.ordinary_target`](zero-spare/NoSpare/Ordinary.lean) assumes only `G.maxDegree ≤ q` and proves this case by case.

- **At most two colors.** The count is exact. With $q=2$ it is $2^c$ for a bipartite graph with $c$ connected components, and $0$ otherwise.
- **A clique on $q+1$ vertices.** The count is $0$. Under the degree bound such a clique is a whole component, so it can be detected locally.
- **A large palette, $2m < \varepsilon q$, with $m$ the number of edges.** Here $q^n$ is already a relative $\varepsilon$-approximation, so no sampling is needed.
- **All remaining cases.** These have $q \ge 3$. The median of $2r+1$ independent batches of sampler runs succeeds once $r \ge 4\log(1/\delta)$. The number of steps is polynomial in $n$, $1/\varepsilon$ and $\log(1/\delta)$, uniformly over all graphs. The guarantee also holds for an implementation driven by fair random bits.

**The idea.** At $q=\Delta$ a vertex can have no spare color, so the spectral estimate of Part II does not apply.
1. Give every vertex a private *blank* label of small weight $\lambda$.
2. Apply the forest curvature inequality to random sub-instances in which each blank is available independently with probability $\lambda$. Averaging over these sub-instances gives a sampler on partial colorings with spectral gap at least $\lambda/(2n(q+1))$.
3. A bounded version of the constructive Brooks argument shows that blanks are rare when $\lambda$ is small. One blank is filled by at most two Kempe swaps and one recoloring, all recorded in polynomially many ways. So the weighted count approximates $Z$.
4. Inserting the edges one at a time turns sampling into counting.

**Lists.** For explicit lists with $\lvert L(v)\rvert \ge \deg(v)$, Lean proves the sampler, its gap and the approximation of the weighted count without further assumptions. Turning this into a count of proper list colorings needs one more assumption: the number of partial colorings may grow by at most a fixed factor per additional blank. The Brooks argument proves this for ordinary colorings, and the [package guide](zero-spare/README.md) states it precisely. Part IV removes this assumption for all lists: the degree-list rotor proves bounded proliferation on every colorable instance and decides colorability exactly ([`Potts.Backfill.degree_list_count`](potts/Potts/Backfill/DegreeList.lean)).

```sh
cd zero-spare
lake exe cache get
lake build NoSpare
lake env lean -j1 Check.lean
lake env lean -j1 --run Replay.lean
```

The [kernel replay](zero-spare/verification/replay.txt) checks 5,616 declarations, including 3,631 theorems, across 246 project modules. The [axiom audit](zero-spare/verification/axioms.txt) finds only the three standard axioms.

---

## Part II — Counting proper $(\Delta+1)$-colorings ([`spare-one/`](spare-one/))

Let $Z$ be the number of proper colorings with $q=\Delta+1$ labeled colors. For any $0<\varepsilon,\delta<1$, the algorithm returns an estimate $\widehat Z$ satisfying

$$\Pr\!\left[|\widehat Z-Z|\le \varepsilon Z\right]\ge 1-\delta.$$

The sampler swaps two colors on a whole **tree component**. This matters already on a clique, where a proper $(\Delta+1)$-coloring admits no single-site change. Inserting edges one at a time turns the sampling guarantee into a count. The proof also covers lists with at least $\deg(v)+1$ colors at each vertex.

[`SpareOne.delta_plus_one_fpras`](spare-one/SpareOne.lean) proves the success probability on a finite tape of uniform bit blocks, together with a polynomial bound on the number of proposals. The empty vertex set has [exact count one](spare-one/SpareOne/EdgeProduct.lean). The [proof guide](spare-one/README.md) explains the bit complexity and how to reproduce the checks.

```sh
cd spare-one
lake exe cache get
lake build SpareOne
lake env lean -j1 Check.lean
lake env lean -j1 --run Replay.lean
```

The counting proof has its own [Lean 4.33.1 kernel replay](spare-one/verification/replay.txt) and [axiom audit](spare-one/verification/axioms.txt). The [v3-short checks](proof-checks/) also include the sampler and counting statements.

---

## Part III — Proof of Jerrum’s conjecture for $q \ge \Delta+2$ ([`endpoint/`](endpoint/), Version 2)

For the current paper, see the [v3-short checks](proof-checks/) and the [v3-extend proofs](uniform-potts/). This section records the earlier formalization of [*A Proof of Jerrum's Conjecture on Rapid Mixing for Graph Colorings*](https://hexagonmath.org/2612.00325v2) (Version 2).

There exists an absolute integer constant $C \ge 2$ such that for every nonempty finite simple graph $G = (V, E)$ on $n = |V| \ge 1$ vertices of maximum degree $\Delta$ and every integer $q \ge \Delta + 2$, the random-site heat-bath Glauber dynamics $P$ on proper $q$-colorings $\Omega(G, q)$ is reversible and positive semidefinite, with

$$\mathrm{gap}(P) \ge (n + 1)^{-C}, \qquad t_{\mathrm{mix}}(\varepsilon) \le 2(n + 1)^C(1 + \log(1/\varepsilon)) \quad \forall\,\varepsilon \in (0, 1).$$

Jerrum's original chain of §1 (a uniform vertex and a uniform color among all $q$, rejecting improper proposals) follows by an exact comparison. On each fiber its kernel is $(1-a_v/q)I+(a_v/q)P_{H,v}$ with $a_v\ge q-\Delta$, so its gap is at least $\frac{q-\Delta}{q}\,\mathrm{gap}(P)$ and it mixes in polynomial time from every start without added laziness ([`Potts.Jerrum.jerrum_polynomial_mixing`](potts/Potts/Jerrum/HardMixing.lean), Part IV).

### Entry points

```lean
import Endpoint.Conclusion

universe u

example : Endpoint.TheoremA.{u} := Endpoint.theoremA
example : Endpoint.Statement.{u} := Endpoint.polynomial_mixing
```

- [`Endpoint/Statement.lean`](endpoint/lean/Endpoint/Statement.lean) states `Endpoint.Statement`. This is the uniform all-times guarantee for the spectral gap and the total variation distance. Its constant $C > 0$ is quantified before the vertex type, graph, palette size, start state and accuracy.
- [`Endpoint/MixingTime.lean`](endpoint/lean/Endpoint/MixingTime.lean) defines the worst-start distance and the least integer mixing time, and states `Endpoint.TheoremA`.
- [`Endpoint/Conclusion.lean`](endpoint/lean/Endpoint/Conclusion.lean) proves `Endpoint.polynomial_mixing` and `Endpoint.theoremA`. See also `Endpoint.endpoint_via_records` in [`Endpoint/RecordApplication.lean`](endpoint/lean/Endpoint/RecordApplication.lean).

### Multi-kernel and Comparator verification

Two developments depend **only on Lean's three standard axioms**:
- the original **Lean 4.33.1** development in [`endpoint/lean/`](endpoint/lean/), with 788 project modules, 17,973 declarations and 12,473 theorems;
- its native **Lean 4.36.0** port in [`endpoint/lean436/`](endpoint/lean436/), with 722 modules.

The table summarizes the recorded Linux sandbox runs on precompiled exports. Six checker programs accepted each export in the configurations shown; the two Lean C++ programs share a kernel implementation.
- For 4.33.1, the successful run used a version-matched Lean4Lean. The [stock 4.36.0 configuration rejected the 4.33.1 export](endpoint/verification/README.md) at `Nat.mod`.
- The native 4.36.0 port passed stock `lake comparator --paranoid`.

| Verification check | Lean 4.33.1 (`arena33`) | Stock Lean 4.36.0 (`--paranoid`) |
|---|---|---|
| Official Lean C++ kernel | PASS ([`panel.log`](endpoint/verification/arena33/panel.log)) | PASS ([`verdict36.log`](endpoint/lean436/logs/verdict36.log)) |
| `leanchecker-paranoid` | PASS ([`panel.log`](endpoint/verification/arena33/panel.log)) | PASS ([`verdict36.log`](endpoint/lean436/logs/verdict36.log)) |
| `Lean4Lean` | PASS (4.33 Arena, [`panel.log`](endpoint/verification/arena33/panel.log)) | PASS (stock 4.36, 58,862 decls, [`verdict36.log`](endpoint/lean436/logs/verdict36.log)) |
| `Nanoda` | PASS ([`panel.log`](endpoint/verification/arena33/panel.log)) | PASS ([`verdict36.log`](endpoint/lean436/logs/verdict36.log)) |
| `Con-Leche` | PASS ([`panel.log`](endpoint/verification/arena33/panel.log)) | PASS (58,861 decls, [`verdict36.log`](endpoint/lean436/logs/verdict36.log)) |
| `Con-Ron` | PASS ([`panel.log`](endpoint/verification/arena33/panel.log)) | PASS (58,861 decls, [`verdict36.log`](endpoint/lean436/logs/verdict36.log)) |
| `Comparator` statement & axiom check | PASS (`Your solution is okay!`, exit 0) | PASS (`Your solution is okay!`, exit 0) |
| Negative control (`TheoremA -> True`) | REJECTED ([`control.log`](endpoint/verification/stock/control.log)) | REJECTED ([`negative36.log`](endpoint/lean436/logs/negative36.log)) |

### Reproducing the earlier Version 2 checks

The following offline checks run from the repository root. They verify the files in the checkout and the recorded 4.33.1 verdicts without invoking Lean.

```sh
python3 endpoint/verification/verify.py --compact
(cd endpoint/lean436 && shasum -a 256 -c SHA256SUMS)
```

To build the 4.33.1 development, audit its dependencies and replay the project declarations, run

```sh
(cd endpoint/lean && lake exe cache get && sh verify.sh)
```

The [reproduction guide](endpoint/README.md) covers the proof map, the export steps and the Linux Comparator runs. The large exports of both versions are not stored in the repository. In dual-export mode, Comparator checks the serialized declarations and does not compile the sources.

---

## Part IV — Antiferromagnetic Potts models and cluster dynamics ([`potts/`](potts/))

In the antiferromagnetic Potts model a monochromatic edge $e$ has weight $B_e\in[0,1]$ and every other edge has weight $1$. The [package guide](potts/README.md) states each theorem in full.

- **Critical heat-bath mixing at positive temperature.** [`Potts.list_potts_mixing`](potts/Potts/Mixing/HeatBath.lean): for nonempty lists in $\{0,\dots,q-1\}$, edge factors $b\le B_e\le1$ with $b>0$ and $|L(v)|\ge\sum_{e\ni v}(1-B_e)$ at every vertex (equality allowed), the uniform-site heat bath mixes from every valid start in time polynomial in $n$ of degree $O(q/b)$ (for $n\ge1$ and any $\varepsilon>0$); the constant is $D\le e^K(m+1)^K$ with $K=4(q-1)/b$. [`Potts.critical_potts_mixing`](potts/Potts/Mixing/Critical.lean) is the homogeneous case $q\ge(1-B)\Delta$, including equality.
- **Wang–Swendsen–Kotecký dynamics.** [`Potts.WSK.wsk_mixing`](potts/Potts/WSK/Main.lean): for $q\ge2$ and $q\ge\Delta+1$ the WSK chain (a uniform pair of colors, every two-colored component flipped by an independent fair coin) is positive semidefinite with gap at least $(q-\Delta)/(q(q-1))$ and total variation at most $\tfrac12\sqrt{|\Omega|-1}\,e^{-\gamma t}$ from every start.
- **Jerrum's original rule.** [`Potts.Jerrum.jerrum_polynomial_mixing`](potts/Potts/Jerrum/HardMixing.lean): for $q\ge\Delta+2$ the chain with uniform vertex and uniform color, rejecting improper proposals, is positive semidefinite without laziness and its gap is at least $(q-\Delta)/q$ times the heat-bath gap of Part III. [`Potts.Jerrum.potts_metropolis_critical`](potts/Potts/Jerrum/Critical.lean) gives the Metropolis version at positive temperature.
- **List colorings with $|L(v)|\ge\deg(v)$.** [`Potts.Backfill.degree_list_count`](potts/Potts/Backfill/DegreeList.lean): a reversible hole rotor decides exactly whether a proper list coloring exists and bounds blank proliferation by $100(n+1)^6$, which turns the list theorem of Part I into an unconditional FPRAS with exact zero detection.
- **FPRAS for heterogeneous List Potts models.** [`Potts.Final.list_potts_fpras_names`](potts/Potts/Counting/FinalRelabel.lean): for explicit lists $L(v)$, rational $B_e\in[0,1]$ (hard edges allowed) with $|L(v)|\ge\sum_{e\ni v}(1-B_e)$ at every vertex (equality allowed), and rationals $0<\varepsilon,\delta<1$, let $Z=\sum_x\prod_{e\text{ monochromatic in }x}B_e$ over all $x$ with $x(v)\in L(v)$. An explicit randomized algorithm decides $Z>0$ exactly, outputs $0$ on every tape when $Z=0$ and a positive value when $Z>0$, is within relative error $\varepsilon$ with probability at least $1-\delta$, and uses at most $2^{256}N^{80}\varepsilon^{-32}(\log(1/\delta)+1)$ random bits, $N=n+m+|\bigcup_vL(v)|+2$, independently of the bit size of the rationals. The [v3-extend cost analysis](uniform-potts/Counting.md) treats a separate rational estimator.
- **Hardness below the threshold.** For integers $q,\Delta\ge3$ and real $0\le B<1$ with $q<(1-B)\Delta$ (for colorings, $q<\Delta$), [`Potts.Hardness.gapMaxCut_to_pottsThreshold_below`](potts/Potts/Hardness/Unconditional.lean) reduces the bounded-degree MaxCut gap promise problem to approximating $Z$ within $e^{\eta n}$ on simple triangle-free $\Delta$-regular graphs, read off a rational threshold $U^NV^m$. [`Potts.Hardness.gapMaxCut_to_sampler_below`](potts/Potts/Hardness/Unconditional.lean) gives a one-sided test from any sampler within total variation $1/4$ on such (3-colorable) instances: it accepts YES instances with probability at least $5/8$ and never accepts NO instances. The port estimate that drives both (a fixed gadget with marked ports, obtained from random regular graphs) is proved ([`Potts.Hardness.Ports.portEstimateClaim`](potts/Potts/Hardness/Ports/Main.lean)). Reading these as NP-hardness uses the NP-hardness of the bounded-degree MaxCut gap, which is documented in [`Potts/Hardness/Complexity.lean`](potts/Potts/Hardness/Complexity.lean) and not assumed as an axiom, and polynomial-time computability of the reduction, which is not formalized.

**Method.** Each edge is hard with probability $1-B_e$, and the forest curvature inequality of Part III is averaged over the random hard graphs. The key step is the *retained-current edge toggle* [`Potts.toggle`](potts/Potts/Toggle/Main.lean): the variance of each edge flag is paid by the spare it frees, so the averaged inequality [`Potts.averaged_curvature`](potts/Potts/Model/Averaged.lean) has effective spare $|L(i)|-\sum_{e\ni i}(1-B_e)$. Critical mixing then localizes by finitely many rounds of edge inspection; WSK and Jerrum's rule follow from exact operator comparisons.

```sh
cd potts
lake exe cache get
lake build Potts
lake env lean -j1 Check.lean
sh verify.sh
```

The [kernel replay](potts/verification/replay.txt) checks 22,991 declarations, including 16,911 theorems, across 961 project modules (the closure includes the endpoint, spare-one and zero-spare developments). The [axiom audit](potts/verification/axioms.txt) finds only the three standard axioms.

---

## Legacy: Version 1 results ([`lean/`](lean/) and [`verification/`](verification/))

The earlier paper [*Glauber Dynamics for Graph Colorings Near the Maximum Degree*](https://hexagonmath.org/2612.00325v1) proves, for all sufficiently large $\Delta$, a spectral gap of order $1/n$ in two settings: at $q \ge 1.1555\,\Delta$ on every graph, and at $q \ge (1+\varepsilon)\Delta$ on triangle-free graphs. Its formalization is kept for reference. Unlike Parts I–III, the unconditional version of the first result rests on a numerical certificate checked by 180 `native_decide` runs.

<details>
<summary>Statements, checks and rebuild commands</summary>

| Statement | Lean declaration (`lean/ColoringTriangleFree/`) | Checked by |
|---|---|---|
| v1 Theorem B (triangle-free, lists with $\lvert L(v)\rvert \ge \deg(v)+\varepsilon\Delta$) | `theorem_B`, `theorem_B_q_colorings` | Lean kernel (standard axioms only) |
| v1 Theorem A ($q \ge \tfrac{2311}{2000}\Delta$), assuming the numerical inequality | `theorem_A` | Lean kernel (standard axioms only) |
| The numerical inequality for the paper's table | `propN_paperWitness` | kernel-verified checker in Lean (180 `native_decide` runs) |
| v1 Theorem A, unconditionally | `theorem_A_unconditional` | the two rows above combined |
| The numerical inequality, independently | — | C++ directed-rounding interval arithmetic over 953,655,051 boxes in [`verification/`](verification/) |

```sh
cd lean
lake exe cache get
lake build ColoringTriangleFree.GeneralFinal ColoringTriangleFree.NumSound
```

```sh
cd verification
python3 verify.py witness.json --first 0 --end 8   # quick test on slabs 0-7
python3 reproduce.py                               # all 720 slabs
```

See [`lean/STATUS.md`](lean/STATUS.md) and [`verification/README.md`](verification/README.md) for full details.

</details>

## License

Released under the [Apache-2.0 License](LICENSE). [`formalization.yaml`](formalization.yaml) describes the Version 2 mixing proof of Part III.
