# Rapid mixing of Glauber dynamics for proper colorings

This repository contains the machine-checked proofs for the paper
*Glauber Dynamics for Graph Colorings Near the Maximum Degree*:

- **`lean/`**: a formalization in [Lean 4](https://lean-lang.org) with Mathlib;
- **`verification/`**: a C++/Python program that checks the one numerical inequality the proof
  needs.

## The results

Glauber dynamics recolors one random vertex at a time with a random color that is not used by
its neighbors. The question is how many colors q make this process mix fast on a graph of maximum
degree Δ. The paper proves, for all sufficiently large Δ:

| | Graphs | Colors | Result |
|---|---|---|---|
| **Theorem A** | every graph | q ≥ 1.1555 Δ (exactly 2311/2000 · Δ) | spectral gap of order 1/n |
| **Theorem B** | triangle-free graphs | q ≥ (1 + ε) Δ, any fixed ε > 0 | spectral gap of order 1/n |

Here n is the number of vertices. Theorem B also holds for list colorings with
|L(v)| ≥ deg(v) + εΔ. Both theorems come with explicit mixing-time bounds.

## What is checked, and how

| Statement | Lean declaration | Checked by |
|---|---|---|
| Theorem B | `theorem_B`, `theorem_B_q_colorings` | Lean kernel |
| Theorem A, assuming the numerical inequality (Proposition 6.4) | `theorem_A` | Lean kernel |
| The numerical inequality for the paper's table | `propN_paperWitness` | a checker written in Lean, with a kernel-checked proof that it is sound; the checker itself runs through Lean's compiler |
| Theorem A, unconditionally | `theorem_A_unconditional` | the two rows above combined |
| The numerical inequality, independently | — | C++ interval arithmetic in `verification/` |

**Axioms.** `#print axioms` reports only Lean's three standard axioms (`propext`,
`Classical.choice`, `Quot.sound`) for everything except the last two declarations of the Lean
side. Those two also depend on 180 axioms, one per run of the checker, each saying "this run
returned `true`". This is the usual trust assumption of `native_decide`: you trust Lean's compiler
for these runs. There is no `sorry` anywhere.

**Not formalized.** Corollary 1.1 of the paper (optimal mixing time for bounded degree). It relies
on an external theorem [CLV21].

## Checking it yourself

You need:

- **Lean:** [elan](https://github.com/leanprover/elan). The toolchain `leanprover/lean4:v4.33.1`
  and Mathlib (rev `0df444a3…`) are pinned in `lean/` and download automatically.
- **Interval verification:** Python 3 and a C++17 compiler with 128-bit integers (gcc or clang).

### 1. The Lean proofs, except the long numerical runs (minutes)

```sh
cd lean
lake exe cache get        # download prebuilt Mathlib
lake build ColoringTriangleFree.GeneralFinal ColoringTriangleFree.NumSound
```

This checks Theorem B, and Theorem A assuming the numerical inequality. It also checks that the
Lean checker is sound.

### 2. The numerical inequality with C++ (about 2 hours on 10 cores)

```sh
cd verification
python3 verify.py witness.json --first 0 --end 8   # slabs 0–7 only, a quick test
python3 reproduce.py                               # all 720 slabs, compared with manifest.json
```

The program covers the domain by 953,655,051 boxes and bounds the inequality on each with directed
rounding. It exits with an error if any box fails. See [`verification/README.md`](verification/README.md).

### 3. The numerical inequality inside Lean (slow: about 215 CPU-hours)

> **Warning.** This step took about 22 hours with 10 parallel jobs (30–100 minutes for each of the
> 180 runs). Step 2 checks the same inequality for the same table in about 2 hours. Do this step
> only if you want the whole proof of Theorem A inside Lean.

```sh
cd lean
python3 scripts/run_checker.py 10    # the 180 runs, 10 at a time; logs in run_logs/
lake build                           # assembles theorem_A_unconditional
lake env lean scratch/Axioms.lean    # prints the axioms of every main declaration
```

To try the Lean checker on a few slabs as a normal executable, run `lake exe checkslab 0 4`.

## Repository layout

```
lean/
  ColoringTriangleFree/    the formalization of the paper
    NumChecker.lean        the numerical checker (a program)
    NumSound.lean          proof that the checker is sound
    NumData.lean           the paper's table, generated from verification/witness.json
    NumRun000–179.lean     the 180 runs (one native_decide each)
    NumFinal.lean          theorem_A_unconditional
  ColoringFiveQuarters/    unmodified library of an earlier paper, used for basic lemmas
  scripts/                 data generation and the run driver
  STATUS.md                detailed notes: every module, statement differences, axiom report
verification/
  witness.json             the table (SHA-256 f6a8580d…)
  verify.py, cover.cpp, …  the interval-arithmetic programs
  README.md                how the verification works
```

## Notes on the formal statements

- The table has 112 types and 720 slabs, with slope function k(ξ) = ½(1 − ξ) + (249/200)ξ.
- Lemma 6.2 of the paper (the pressure inequality) is formalized in the form the paper uses at
  1.1555. The coefficient of x·t̄·g_j is ε/(1 − min{ε, s/b_max}), and ε ≤ s/b_max is not
  assumed.
- Small differences between the printed and the formal statements are listed in
  [`lean/STATUS.md`](lean/STATUS.md). For example, some lemmas are proved with slightly different
  explicit constants or hypotheses. None of them affects the main theorems.
