# An FPRAS for Colorings at $q \ge \Delta$ and Rapid Mixing at $q \ge \Delta+2$

This repository contains Lean 4 formalizations about proper $q$-colorings of finite simple graphs of maximum degree $\Delta$. Every result holds for **every** such graph. Parts I–III depend only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Part IV additionally uses a certified numerical computation.

| Colors | Result | Package | Main declaration |
|---|---|---|---|
| **$q \ge \Delta$** | **FPRAS** for the number of proper colorings, including the critical case $q=\Delta$ | [`zero-spare/`](zero-spare/) | [`NoSpare.Ordinary.ordinary_target`](zero-spare/NoSpare/Ordinary.lean) |
| $q = \Delta+1$ | FPRAS for proper colorings and for list colorings with $\lvert L(v)\rvert \ge \deg(v)+1$ | [`spare-one/`](spare-one/) | [`SpareOne.delta_plus_one_fpras`](spare-one/SpareOne.lean) |
| $q \ge \Delta+2$ | Polynomial mixing of single-site heat-bath Glauber dynamics (Jerrum’s conjecture) | [`endpoint/`](endpoint/) | [`Endpoint.theoremA`](endpoint/lean/Endpoint/Conclusion.lean) |
| $q \ge 1.1555\,\Delta$, large $\Delta$ | Spectral gap of order $1/n$, also on triangle-free graphs at $q \ge (1+\varepsilon)\Delta$ | [`lean/`](lean/) | [`theorem_A_unconditional`](lean/ColoringTriangleFree/NumFinal.lean) |

**How the parts fit together.** The first three packages build on one another.
- [`endpoint/`](endpoint/) proves the *forest curvature inequality*. This is a spectral inequality for dynamics that recolor a whole two-colored tree component at once. It is the analytic input to the mixing theorem of Part III.
- [`spare-one/`](spare-one/) applies the same inequality when every vertex has one spare color.
- [`zero-spare/`](zero-spare/) removes the spare color altogether.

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
2. Apply the forest curvature inequality to random sub-instances in which each blank is available independently with probability $\lambda$. Averaging over these sub-instances gives a sampler on partial colorings with spectral gap $\lambda/(2n(q+1))$.
3. A bounded version of the constructive Brooks argument shows that blanks are rare when $\lambda$ is small. One blank is filled by at most two Kempe swaps and one recoloring, all recorded in polynomially many ways. So the weighted count approximates $Z$.
4. Inserting the edges one at a time turns sampling into counting.

**Lists.** For explicit lists with $\lvert L(v)\rvert \ge \deg(v)$, Lean proves the sampler, its gap and the approximation of the weighted count without further assumptions. Turning this into a count of proper list colorings needs one more assumption: the number of partial colorings may grow by at most a fixed factor per additional blank. The Brooks argument proves this for ordinary colorings, and the [package guide](zero-spare/README.md) states it precisely.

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

The counting proof has its own [Lean 4.33.1 kernel replay](spare-one/verification/replay.txt) and [axiom audit](spare-one/verification/axioms.txt). The multi-checker results of Part III apply to the mixing proof only.

---

## Part III — Proof of Jerrum’s conjecture for $q \ge \Delta+2$ ([`endpoint/`](endpoint/), Version 2)

This is the formalization of [*A Proof of Jerrum's Conjecture on Rapid Mixing for Graph Colorings*](https://hexagonmath.org/abs/2612.00325) (Version 2).

There exists an absolute integer constant $C \ge 2$ such that for every nonempty finite simple graph $G = (V, E)$ on $n = |V| \ge 1$ vertices of maximum degree $\Delta$ and every integer $q \ge \Delta + 2$, the random-site heat-bath Glauber dynamics $P$ on proper $q$-colorings $\Omega(G, q)$ is reversible and positive semidefinite, with

$$\mathrm{gap}(P) \ge (n + 1)^{-C}, \qquad t_{\mathrm{mix}}(\varepsilon) \le 2(n + 1)^C(1 + \log(1/\varepsilon)) \quad \forall\,\varepsilon \in (0, 1).$$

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

### Reproducing Part III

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

## Part IV — $\Omega(1/n)$ spectral gap at $1.1555\,\Delta$ and on triangle-free graphs ([`lean/`](lean/) and [`verification/`](verification/), Version 1)

The earlier paper [*Glauber Dynamics for Graph Colorings Near the Maximum Degree*](https://hexagonmath.org/abs/2612.00325v1) proves the following for all sufficiently large $\Delta$.

| | Graphs | Colors | Result |
|---|---|---|---|
| **v1 Theorem A** | every graph | $q \ge 1.1555\,\Delta$ (that is, $\tfrac{2311}{2000}\Delta$) | spectral gap of order $1/n$ |
| **v1 Theorem B** | triangle-free graphs | $q \ge (1 + \varepsilon)\Delta$ for any fixed $\varepsilon > 0$, and lists with $\lvert L(v)\rvert \ge \deg(v) + \varepsilon\Delta$ | spectral gap of order $1/n$ |

| Statement | Lean declaration (`lean/ColoringTriangleFree/`) | Checked by |
|---|---|---|
| v1 Theorem B | `theorem_B`, `theorem_B_q_colorings` | Lean kernel (standard axioms only) |
| v1 Theorem A, assuming the numerical inequality | `theorem_A` | Lean kernel (standard axioms only) |
| The numerical inequality for the paper's table | `propN_paperWitness` | kernel-verified checker in Lean (180 `native_decide` runs) |
| v1 Theorem A, unconditionally | `theorem_A_unconditional` | the two rows above combined |
| The numerical inequality, independently | — | C++ directed-rounding interval arithmetic over 953,655,051 boxes in [`verification/`](verification/) |

### Rebuilding Part IV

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

## License

Released under the [Apache-2.0 License](LICENSE). [`formalization.yaml`](formalization.yaml) describes the Version 2 mixing proof of Part III.
