# Rapid Mixing of Glauber Dynamics for Proper Colorings

This repository contains the machine-checked **Lean 4** formalizations and verification artifacts for [`hexagon:2612.00325`](https://hexagonmath.org/abs/2612.00325):

- **[`endpoint/`](endpoint/)** (**Version 2** — *A Proof of Jerrum's Conjecture on Rapid Mixing for Graph Colorings*, [`hexagon:2612.00325v2`](https://hexagonmath.org/abs/2612.00325)): end-to-end Lean 4 proof (`v4.33.1` and native `v4.36.0` port, **only Lean's three standard axioms**, zero `sorry`, zero `native_decide`) of Jerrum's conjecture (1995) on rapid mixing for all $q \ge \Delta + 2$, checked with `Comparator` and six checker programs.
- **[`lean/`](lean/) & [`verification/`](verification/)** (**Version 1** — *Glauber Dynamics for Graph Colorings Near the Maximum Degree*, [`hexagon:2612.00325v1`](https://hexagonmath.org/abs/2612.00325v1)): $\Omega(1/n)$ spectral-gap formalization for general graphs at $q \ge 1.1555\,\Delta$ and triangle-free list colorings at $|L_v| \ge \deg(v) + \varepsilon\Delta$, together with C++ interval-arithmetic verification.

---

## Part I — Proof of Jerrum's Conjecture for $q \ge \Delta + 2$ ([`endpoint/`](endpoint/), Version 2)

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

### Reproducing Part I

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

## Part II — $\Omega(1/n)$ Spectral Gap at $1.1555\,\Delta$ and on Triangle-Free Graphs ([`lean/`](lean/) & [`verification/`](verification/), Version 1)

For all sufficiently large $\Delta$:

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

### Rebuilding Part II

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

See [`lean/STATUS.md`](lean/STATUS.md) and [`verification/README.md`](verification/README.md) for full details on Part II.

## License

Released under the [Apache-2.0 License](LICENSE). Metadata conforms to [`formalization.yaml` (v0.4)](formalization.yaml).
