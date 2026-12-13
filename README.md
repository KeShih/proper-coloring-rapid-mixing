# An FPRAS for $(\Delta+1)$-Colorings and Rapid Mixing at $q \ge \Delta+2$

The main results hold for **every finite simple graph** of maximum degree $\Delta$.

| Number of colors | Result | Lean proof |
|---|---|---|
| **$q \ge \Delta$**, including $q=\Delta$ | **FPRAS** for the number of proper colorings, for every palette size $q \ge \Delta$ | [Counting theorem](zero-spare/NoSpare/Ordinary.lean) · [Verification](zero-spare/README.md) |
| **$q = \Delta+1$** | **Fully polynomial randomized approximation scheme (FPRAS)** for the number of proper colorings | [Counting theorem](spare-one/SpareOne.lean) · [Verification](spare-one/README.md) |
| $q \ge \Delta+2$ | Polynomial mixing of single-site heat-bath Glauber dynamics (Jerrum’s conjecture) | [Mixing theorem](endpoint/lean/Endpoint/Conclusion.lean) · [Verification](endpoint/README.md) |

## Counting at zero spare, every $q \ge \Delta$ ([`zero-spare/`](zero-spare/))

[`NoSpare.Ordinary.ordinary_target`](zero-spare/NoSpare/Ordinary.lean) covers every $q$ with `G.maxDegree ≤ q`. For $q \le 2$ it gives the exact count, and it gives zero when $G$ contains $K_{q+1}$. When $2m<\varepsilon q$ it returns $q^n$, so a binary palette needs no sampling. Otherwise the median of $2r+1$ batches satisfies $\Pr[|\widehat Z-Z|\le\varepsilon Z]\ge1-\delta$ for $r\ge4\log(1/\delta)$. The sampler adds a private blank of small weight at every vertex and averages the forest curvature inequality over independent random flags. A bounded Brooks repair controls the blanks. For explicit lists with $|L(v)|\ge\deg(v)$, the sampler and the estimate of the weighted partition function are proved without further assumptions. The unweighted list count additionally assumes bounded blank proliferation; see the [package guide](zero-spare/README.md).

```sh
cd zero-spare
lake exe cache get
lake build NoSpare
lake env lean -j1 Check.lean
lake env lean -j1 --run Replay.lean
```

The [kernel replay](zero-spare/verification/replay.txt) checks 5,616 declarations, including 3,631 theorems, in 246 project modules. The [axiom audit](zero-spare/verification/axioms.txt) finds only `propext`, `Classical.choice` and `Quot.sound`.

---

## Part I — Counting proper $(\Delta+1)$-colorings

Let $Z$ be the number of proper colorings with $q=\Delta+1$ labeled colors. For any $0<\varepsilon,\delta<1$, the algorithm returns an estimate $\widehat Z$ satisfying

$$\Pr\!\left[|\widehat Z-Z|\le \varepsilon Z\right]\ge 1-\delta.$$

The sampler swaps two colors on a whole **tree component**. This matters already on a clique, where a proper $(\Delta+1)$-coloring admits no single-site change. Inserting edges one at a time turns the sampling guarantee into a count. The proof also treats lists with at least $\deg(v)+1$ colors at each vertex.

[`SpareOne.delta_plus_one_fpras`](spare-one/SpareOne.lean) proves the success probability on a finite tape of uniform bit blocks and a polynomial bound on the number of proposals. The empty vertex set has [exact count one](spare-one/SpareOne/EdgeProduct.lean). The [proof guide](spare-one/README.md) explains the bit complexity and how to reproduce the checks.

```sh
cd spare-one
lake exe cache get
lake build SpareOne
lake env lean -j1 Check.lean
lake env lean -j1 --run Replay.lean
```

The counting proof has a separate [Lean 4.33.1 kernel replay](spare-one/verification/replay.txt) and [axiom audit](spare-one/verification/axioms.txt). The multi-checker results in Part II apply to the mixing proof.

---

## Part II — Proof of Jerrum's Conjecture for $q \ge \Delta + 2$ ([`endpoint/`](endpoint/), Version 2)

This is the formalization of [*A Proof of Jerrum's Conjecture on Rapid Mixing for Graph Colorings*](https://hexagonmath.org/abs/2612.00325) (Version 2).

There exists an absolute integer constant $C \ge 2$ such that for every nonempty finite simple graph $G = (V, E)$ on $n = |V| \ge 1$ vertices of maximum degree $\Delta$ and every integer $q \ge \Delta + 2$, the random-site heat-bath Glauber dynamics $P$ on proper $q$-colorings $\Omega(G, q)$ is reversible and positive semidefinite, with

$$\mathrm{gap}(P) \ge (n + 1)^{-C}, \qquad t_{\mathrm{mix}}(\varepsilon) \le 2(n + 1)^C(1 + \log(1/\varepsilon)) \quad \forall\,\varepsilon \in (0, 1).$$

### Entry-Point Declarations

```lean
import Endpoint.Conclusion

universe u

example : Endpoint.TheoremA.{u} := Endpoint.theoremA
example : Endpoint.Statement.{u} := Endpoint.polynomial_mixing
```

- [`endpoint/lean/Endpoint/Statement.lean`](endpoint/lean/Endpoint/Statement.lean): uniform all-times spectral-gap and total-variation guarantee `Endpoint.Statement` ($\exists\, C > 0$ placed ahead of vertex type, graph, palette size, start state, and accuracy).
- [`endpoint/lean/Endpoint/MixingTime.lean`](endpoint/lean/Endpoint/MixingTime.lean): worst-start distance, least integer mixing time, and `Endpoint.TheoremA`.
- [`endpoint/lean/Endpoint/Conclusion.lean`](endpoint/lean/Endpoint/Conclusion.lean): proves `Endpoint.polynomial_mixing` and `Endpoint.theoremA` (see also [`endpoint/lean/Endpoint/RecordApplication.lean`](endpoint/lean/Endpoint/RecordApplication.lean) for `Endpoint.endpoint_via_records`).

### Multi-Kernel & Comparator Verification

Both the original **Lean 4.33.1** development ([`endpoint/lean/`](endpoint/lean/), `788` project modules, `17,973` declarations, `12,473` theorems) and its native **Lean 4.36.0** port ([`endpoint/lean436/`](endpoint/lean436/), `722` modules) depend **only on Lean's three standard axioms** (`propext`, `Classical.choice`, `Quot.sound`). The table summarizes the recorded Linux sandbox runs on precompiled exports. Six checker programs accepted each export in the configurations shown. The two Lean C++ programs share a kernel implementation. For 4.33.1, the successful run used a version-matched Lean4Lean. The [stock 4.36.0 configuration rejected the 4.33.1 export](endpoint/verification/README.md) at `Nat.mod`. The native 4.36.0 port passed stock `lake comparator --paranoid`.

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

### Reproducing Part II

Run these offline checks from the repository root. They verify the files in the checkout and the recorded 4.33.1 verdicts. They do not invoke Lean.

```sh
python3 endpoint/verification/verify.py --compact
(cd endpoint/lean436 && shasum -a 256 -c SHA256SUMS)
```

To build the 4.33.1 development, audit its dependencies and replay project declarations, run

```sh
(cd endpoint/lean && lake exe cache get && sh verify.sh)
```

For the proof map, export steps and Linux Comparator runs, see the [reproduction guide](endpoint/README.md). The repository omits the large exports for both versions. Comparator in dual-export mode checks serialized declarations and skips source compilation.

---

## Part III — $\Omega(1/n)$ Spectral Gap at $1.1555\,\Delta$ and on Triangle-Free Graphs ([`lean/`](lean/) & [`verification/`](verification/), Version 1)

The earlier paper [*Glauber Dynamics for Graph Colorings Near the Maximum Degree*](https://hexagonmath.org/abs/2612.00325v1) gives the following results for all sufficiently large $\Delta$.

| | Graphs | Colors | Result |
|---|---|---|---|
| **v1 Theorem A** | every graph | $q \ge 1.1555\,\Delta$ ($2311/2000 \cdot \Delta$) | spectral gap of order $1/n$ |
| **v1 Theorem B** | triangle-free graphs | $q \ge (1 + \varepsilon)\Delta$, any fixed $\varepsilon > 0$ (and lists $|L(v)| \ge \deg(v) + \varepsilon\Delta$) | spectral gap of order $1/n$ |

| Statement | Lean declaration (`lean/ColoringTriangleFree/`) | Checked by |
|---|---|---|
| v1 Theorem B | `theorem_B`, `theorem_B_q_colorings` | Lean kernel (standard axioms only) |
| v1 Theorem A, assuming the numerical inequality | `theorem_A` | Lean kernel (standard axioms only) |
| The numerical inequality for the paper's table | `propN_paperWitness` | kernel-verified checker in Lean (`180` `native_decide` runs) |
| v1 Theorem A, unconditionally | `theorem_A_unconditional` | the two rows above combined |
| The numerical inequality, independently | — | C++ directed-rounding interval arithmetic over `953,655,051` boxes in [`verification/`](verification/) |

### Rebuilding Part III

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

See [`lean/STATUS.md`](lean/STATUS.md) and [`verification/README.md`](verification/README.md) for full details on Part III.

## License

Released under the [Apache-2.0 License](LICENSE). [`formalization.yaml`](formalization.yaml) describes the Version 2 mixing proof in Part II.
