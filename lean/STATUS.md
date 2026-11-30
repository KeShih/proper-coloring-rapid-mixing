# Lean formalization status — library `ColoringTriangleFree`

Last updated: 2026-11-30.  **Theorem A unconditional** for `q ≥ (2311/2000) Δ = 1.1555 Δ`:
`theorem_A_unconditional : TheoremAStatement`.  Proposition N is proved for the paper's witness
(`propN_paperWitness`), the table of `../verification/witness.json` (112 types, 720 slabs, slope
function `slopeK ξ = 1/2 (1 - ξ) + 249/200 ξ`; SHA-256 `f6a8580d…`): witness term, checker and
soundness with standard axioms; the 180 `native_decide` runs all accepted (finished 2026-11-30
04:15 PST); `NumFinal` compiled and registered.  `#print axioms theorem_A_unconditional`: the three
standard axioms + the 180 axioms `Num.slabsOK_runBBB._native.native_decide.ax_1_1`, each stating
`decide (slabsOK a b = true) = true` for one run.  See "Proposition N in Lean" below.
Theorem P, Proposition F, Proposition O, Theorem B, Theorem C, Lemmas C1-C3, H1-H3, Corollary H4,
Lemma T1 complete.  Corollary 1.1 and Subsection 4.2 are NOT formalised, see "What remains".

Library size: 23,425 lines in `ColoringTriangleFree/` (52 modules, not counting the 180 generated
run modules; `NumData.lean`, the generated witness term, has 861 lines), all sorry-free, plus the
verbatim copy of the 5/4 library (22,410 lines, 10 modules).

Lemma 6.2 (`OrderedPressure`) is formalised in the form of the paper: in `Xi` the coefficient of
`x t̄ g_j` is `ε/(1 - min{ε, s/b_max})`, and `mass_bound` and `pressure_upper` need only
`0 ≤ ε ≤ (1-x) ℓ_s`.  With `η = min{ε, s/b_max}` the proof uses `1/b_i ≥ η γ_i/(1-η)` and the
step `ε J ≤ (1-x) I - ε K ≤ (1-x) I - η K` (since `K ≥ 0`, `η ≤ ε`).

## Setup

- Toolchain `leanprover/lean4:v4.33.1`, Mathlib rev `0df444a360eaa60ab8c11dca51a86af692955474`.
- `lean/.lake` may be a local directory or a symlink to a build directory elsewhere; it is not
  part of the repository (`lake exe cache get` fetches the Mathlib build).
- One Lake package, two libraries:
  - `ColoringFiveQuarters/` — a **verbatim, unmodified copy** of the library of the 5/4 paper
    (`papers/rapid_mixing_coloring_below_five_quarters/lean`).  It is imported for its general
    lemmas (definitions, star operators, thinning calculus, padding, mixing-time consequences).
  - `ColoringTriangleFree/` — the new development (namespace `ColoringTriangleFree`, with
    `open ColoringFiveQuarters`).
- Build: `lake build ColoringTriangleFree.GeneralFinal ColoringTriangleFree.NumSound` (everything
  but the runs, a few minutes), **then the 180 run modules `NumRun000`–`NumRun179`**: built from
  scratch they took ≈ 22 h wall with 10 parallel jobs (`scripts/run_checker.py 10`; ≈ 215 h summed
  wall time on a 10-core M4, 1,952–5,852 s per module).  Then `lake build` compiles `NumFinal` and
  the library root; once the runs are built it is up to date in seconds.  To check the numerical
  inequality only, the C++ verification in `../verification` is much faster (≈ 2 h on 10 cores).
- Axiom check: `lake env lean scratch/Axioms.lean`.
- No `sorry`, `admit`, or `axiom` anywhere in `ColoringTriangleFree/`.  `native_decide` occurs only
  in the 180 generated run modules `NumRun000`–`NumRun179` (one declaration each).
- `CheckSlab.lean` / `lake exe checkslab a b` runs the same checker as a compiled executable on
  slabs `a, …, b-1`, for testing.

## Modules (all build; status "done" means sorry-free)

| Module | Content | Status |
|---|---|---|
| `HardCoreInfluenceGap` | field-dynamics gap with general cap constant `c₊` (core of H1) | done |
| `LiftBasic`, `LiftStep1`, `LiftStep3`, `LiftStep4` | capped ghost-colour lift for general caps `Λ`, surplus `sΔ`, hypothesis (HC) (port of the 5/4 `GhostLift` with symbolic constants) | done |
| `Comparison` | Lemma C2 (`capped_lift`), global bad-vertex energy from (AV), Theorem C | done |
| `HardCoreSubset` | de-privatised copies of the subset hard-core / deletion recursion machinery of the 5/4 development | done |
| `DeletionTree` | `lemma_H1`, deletion tree (`IsNode`, `DNode`), `lemma_H2` | done |
| `OccupationWeights` | envelope `occE`, `lemma_H3` | done |
| `DegreeCaps` | `corollary_H4` | done |
| `FibreProduct` | conditional measures on an independent set of sites: operator calculus, telescoping covariance bound, product formula | done |
| `TriangleFreeAvail` | `lemma_T1`, `AVHyp_of_triangleFree` | done |
| `TheoremB` | `theorem_B_unit_rate_gap`, `theorem_B`, `theorem_B_q_colorings`, `theorem_B_exists` | done |
| `Semantics` | `hcMarg_eq_xiVal`, `lemma_C1`, `lemma_C1_edge`, `l2_to_tv`, `mixing_time_bound`, `padding_lists`, `lemma_C3` | done |
| `GeneralDefs` | `psiFun`, `Admissible`, `AVHyp_iff_admissible`, statement `PressureBound` (Theorem P) | done |
| `GeneralSetup` | statement layer of Sections 5-6 (definitions only): `PiMap`, `PhiMap`, `IsThresholdFixedPoint`, `subsetThreshold`, `FixedPointStatement`, `AdmissibleFixedPoint`, `AdmissibleSubset`, `Witness`, `PropN`, `bStar`, `capG`, `OrderedContraction`, `HCGeneral`, `TheoremAStatement` | done |
| `PressureCalculus`, `PressureTilt`, `PressureCov`, `PressureVar`, `PressureEnds`, `PressureCore`, `PressureCutoff`, `PressureBound` | **Theorem P**: `pressure_bound : PressureBound` | done |
| `FixedPointPsi`, `FixedPointMap`, `FixedPointAdmissible`, `FixedPointMain` (namespace `FP`) | **Proposition F**: `FP.fixedPoint_statement`, `FP.admissibleFixedPoint_of_pressureBound`, `FP.admissibleSubset_of_pressureBound` | done |
| `OrderedPsi`, `OrderedWitness`, `OrderedPressure`, `OrderedLowerBounds`, `OrderedEnvelope`, `OrderedAverage`, `OrderedContraction`, `OrderedMain` (namespace `OC`) | refined thresholds, pressure inequalities, ten lower bounds, envelope bound, **Proposition O** (`OC.ordered_contraction`), `OC.hcGeneral_of_propN` | done |
| `TheoremA`, `GeneralMain`, `GeneralFinal` | `theorem_A_of_components`, `proposition_F1/F2/F3`, `theorem_A_of_hcGeneral`, `hcGeneral_of_propN`, **`theorem_A`** | done |

## Proposition N in Lean (modules `Num*`)

| Module | Content | Status |
|---|---|---|
| `NumData` | data generated from `verification/witness.json` by `scripts/gen_witness_data.py` (SHA-256 recorded) | done |
| `NumKernel`, `NumChecker` | the checker (programs, Mathlib-free, exact `Rat` with directed rounding) | done, frozen (the run depends on their bytes) |
| `NumDefs`, `NumKernelSound`, `NumWitness`, `NumConst`, `NumRows`, `NumEnvelope`, `NumIntegral`, `NumBox`, `NumSound` | `Num.paperWitness : Witness`; `Num.Jfun_le` (`J ≤ Ĵ`); `Num.box_corner`; `Num.propN_of_slabOK : (∀ l < 720, Num.slabOK l = true) → PropN Num.paperWitness` | done, sorry-free, standard axioms; registered (via `NumSound`) |
| `NumRun000`–`NumRun179` | `Num.slabsOK_runBBB : slabsOK (4BBB) (4BBB+4) = true` by `native_decide` (generated by `scripts/gen_run_modules.py`) | **done**: all 180 compiled (exit 0), run 2026-11-29 06:31 – 2026-11-30 04:15 PST; all 720 slabs accepted |
| `NumFinal` | `propN_paperWitness : PropN Num.paperWitness`, `theorem_A_unconditional : TheoremAStatement` | **done**, compiled 2026-11-30; registered in `ColoringTriangleFree.lean` |

`#print axioms` (2026-11-30): `Num.paperWitness`, `Num.propN_of_slabOK`, `Num.slabOK_sound`,
`Num.Jfun_le`, `Num.envCert_sound`, `Num.mean_le`, `Num.box_corner`, `Num.Lrow_ge`, `Num.psiT_sound`:
each `[propext, Classical.choice, Quot.sound]`.  `propN_paperWitness`, `theorem_A_unconditional`
and `Num.slabOK_of_lt`: the standard three and exactly the 180 axioms
`ColoringTriangleFree.Num.slabsOK_runBBB._native.native_decide.ax_1_1`, `BBB = 000, …, 179`
(nothing else).  `lake build` of the whole library: 3,715 jobs, no error, no `sorry`.

## Headline statements (exact Lean names)

All in namespace `ColoringTriangleFree`.  `finE`, `finInner`, `finNormSq`, `finVar`, `Ω`,
`availCard`, `Pv`, `Qv`, `Lop`, `HasUnitRateGap`, `hcVar`, `hcDirichlet`, `hcInf`, ... are the
definitions of `ColoringFiveQuarters/Defs.lean`.

### Theorem C — `comparison_theorem` (file `Comparison.lean`)

```lean
def HCGap (F : SimpleGraph V) [DecidableRel F.Adj] (Λ : V → ℝ) (θ : ℝ) : Prop :=
  ∀ (U : Finset V) (lam : {u // u ∈ U} → ℝ), (∀ u, 0 < lam u ∧ lam u ≤ Λ u.1) →
    ∀ g : Finset {u // u ∈ U} → ℝ,
      θ * hcVar (F.induce (U : Set V)) lam g ≤ hcDirichlet (F.induce (U : Set V)) lam g

def AVHyp (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C) (Λ : V → ℝ)
    (Δ : ℕ) (K : ℝ) : Prop :=
  ∀ (v : V) (g : (V → C) → ℝ),
    finE (Ω F L) (fun σ => if (availCard F L σ v : ℝ) < 1 + 1 / Λ v then (g σ) ^ 2 else 0) ≤
    (K / (Δ : ℝ)) * (finInner (Ω F L) g (Lop F L g) + finNormSq (Ω F L) g / (Δ : ℝ))

theorem comparison_theorem
    (F : SimpleGraph V) [DecidableRel F.Adj] (Δ : ℕ) (L : V → Finset C) (Λ : V → ℝ)
    (s cm cp θ K : ℝ)
    (hs : 0 < s) (hcm : 0 < cm) (hcmcp : cm ≤ cp) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hK : 0 ≤ K)
    (hΔ : ΔstarC s cm cp θ K ≤ (Δ : ℝ))
    (hdeg : ∀ v, F.degree v ≤ Δ)
    (hL : ∀ v, (F.degree v : ℝ) + s * (Δ : ℝ) ≤ ((L v).card : ℝ))
    (hΛ : ∀ v, cm / (Δ : ℝ) ≤ Λ v ∧ Λ v ≤ cp / (Δ : ℝ))
    (hHC : HCGap F Λ θ) (hAV : AVHyp F L Λ Δ K) :
    (∀ f : (V → C) → ℝ,
      (θ / 20) * finInner (Ω F L) f (Lop F L f) ≤ finNormSq (Ω F L) (Lop F L f)) ∧
    HasUnitRateGap F L (θ / 20)
```

`Δ_*` is explicit: `ΔstarC s cm cp θ K = 4/s + 16 · AconstC s cm cp K / θ²`, with
`AconstC = 4/s + 12/s² + 1/s + (16 + 38/s)(1 + 1/s)/s + liftCbad·K(28 + 74/s) + liftC2 + 4`.

### Lemma C1 — `lemma_C1`, `lemma_C1_edge` (file `Semantics.lean`)

Bundles `sum_Lc_eq_two_Lop`, `finInner_Lc_eq_Mc_add_Vc`, `sum_Mc_eq`, `sum_Mc_ge_D`,
`sum_Vc_le_D`, `sum_Lc_normSq_le`, `Theta_le`, `sum_adj_QuQv_le` of the 5/4 library, which were
already proved there for general surplus `s₀ ≥ 3`.  `lemma_C1_edge` is the per-edge form
`‖Q_u Q_v f‖² ≤ (1/2) Θ_uv(f) + (8/s₀) ‖Q_v f‖²` (spine S3).

### Lemma C2 — `capped_lift` (file `Comparison.lean`)

```lean
theorem capped_lift
    (F : SimpleGraph V) [DecidableRel F.Adj] (Δ : ℕ) (L : V → Finset C) (Λ : V → ℝ)
    (s cm cp θ : ℝ)
    (hs : 0 < s) (hsΔ : 4 ≤ s * (Δ : ℝ))
    (hdeg : ∀ v, F.degree v ≤ Δ)
    (hL : ∀ v, (F.degree v : ℝ) + s * (Δ : ℝ) ≤ ((L v).card : ℝ))
    (hcm : 0 < cm) (hcmcp : cm ≤ cp)
    (hΛ : ∀ v, cm / (Δ : ℝ) ≤ Λ v ∧ Λ v ≤ cp / (Δ : ℝ))
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hHC : HCGap F Λ θ) (f : (V → C) → ℝ)
    [∀ σ v, Decidable ((availCard F L σ v : ℝ) < 1 + 1 / Λ v)] :
    ∃ fc : C → (V → C) → ℝ,
      (∑ c ∈ colorUniv L, finNormSq (Ω F L) (fun σ => f σ - fc c σ) ≤
        (2 / θ) * finInner (Ω F L) f (Lop F L f)) ∧
      (∀ c ∈ colorUniv L,
        McPred F L (fun σ v => ¬ ((availCard F L σ v : ℝ) < 1 + 1 / Λ v)) c (fc c) (fc c) = 0) ∧
      (∑ c ∈ colorUniv L,
        McPred F L (fun σ v => (availCard F L σ v : ℝ) < 1 + 1 / Λ v) c (fc c) (fc c) ≤
        (liftCbad s cm cp / θ ^ 2) * finInner (Ω F L) f (Lop F L f)) ∧
      (∑ c ∈ colorUniv L,
        Vc F L c (fun σ => f σ - fc c σ) (fun σ => f σ - fc c σ) ≤
        (liftKd s * finInner (Ω F L) f (Lop F L f) + liftKo s * Theta F L f) / (θ * (Δ : ℝ)) +
        (liftC2 s cp / (θ ^ 2 * (Δ : ℝ) ^ 2)) * finInner (Ω F L) f (Lop F L f))
```

Constants: `liftCbad s c₋ c₊ = 2(2 + 4/(s c₋) + 16 c₊/s)`, `liftKd s = 1/s`,
`liftKo s = (1 + 1/s)/s`, `liftC2 s c₊ = 4 c₊ e^{6/s}/s³`; `Δ(s)`: `sΔ ≥ 4`.

### Lemma C3 — `lemma_C3`, `padding_lists` (file `Semantics.lean`)

`lemma_C3 G Δ q (hΔ : 1 ≤ Δ) (hq : 2 ≤ q) (hdeg)`: the padded graph `paddedGraph G Δ` has
maximum degree `≤ Δ`, original vertices have degree exactly `Δ`, leaves degree 1, and
`HasUnitRateGap (paddedGraph G Δ) (unifList q) κ → HasUnitRateGap G (unifList q) κ` for every `κ`.
`padding_lists` is the list version (lists of size ≥ 2, leaves inherit the list of their vertex).

### (L2-to-TV) — `l2_to_tv`, `mixing_time_bound` (file `Semantics.lean`)

`l2_to_tv : IsRevPSDChain (Ω G L) M → HasChainGap (Ω G L) M γ → σ₀ ∈ Ω G L →
 tvDist (Ω G L) (markovPow (Ω G L) M t σ₀ ·) ≤ (1/2) * exp(-γ t) * sqrt(∏ v, |L v|)`.
`mixing_time_bound`: `HasUnitRateGap G L κ`, `κ > 0`, `ε' ∈ (0,1)`,
`⌈(n/κ)((1/2) ∑_v ln|L_v| + ln(1/ε'))⌉₊ ≤ t` imply `tvDist … ≤ ε'` for the heat-bath chain.

### Lemma H1 — `lemma_H1` (file `DeletionTree.lean`)

```lean
theorem lemma_H1 (F : SimpleGraph V) [DecidableRel F.Adj] (Δ : ℕ) (hΔ : 1 ≤ Δ)
    (hdeg : ∀ v, F.degree v ≤ Δ) (Λ : V → ℝ) (cp : ℝ) (hcp : 1 / 4 ≤ cp)
    (hΛ : ∀ v, Λ v ≤ cp / (Δ : ℝ)) (C : ℝ) (hC : 0 ≤ C)
    (hInf : ∀ (U : Finset V) (lam : {u // u ∈ U} → ℝ), (∀ u, 0 < lam u ∧ lam u ≤ Λ u.1) →
      ∀ r : {u // u ∈ U},
        ∑ u ∈ Finset.univ.erase r, |hcInf (F.induce (U : Set V)) lam r u| ≤ C) :
    HCGap F Λ (thetaH1 cp C)        -- thetaH1 cp C = (3/4) * (4 * cp) ^ (-(1 + C))
```

### Lemma H2 — `lemma_H2` (file `DeletionTree.lean`)

Nodes of the deletion tree are the type `DNode ord U r S v` (root, or `i`-th child of a node;
label `(S, v)`; distinct nodes may carry the same label).  `p(ω) = xiVal F S (extAct U lam) v`
(`hcMarg_eq_xiVal` shows this is the occupation probability `hcMarg` of the induced model).

```lean
theorem lemma_H2 (F : SimpleGraph V) [DecidableRel F.Adj]
    (U : Finset V) (lam : {u // u ∈ U} → ℝ) (hlam : ∀ u, 0 < lam u) (r : {u // u ∈ U})
    (ord : Finset V → V → List V) (hord : IsNbrOrder F ord)
    (W : ∀ {S : Finset V} {v : V}, DNode ord U r.1 S v → ℝ) {Wm Wp ρ : ℝ}
    (hWm : 0 < Wm) (hρ1 : ρ < 1)
    (hW : ∀ {S : Finset V} {v : V} (ω : DNode ord U r.1 S v), Wm ≤ W ω ∧ W ω ≤ Wp)
    (hstep : ∀ {S : Finset V} {v : V} (ω : DNode ord U r.1 S v),
      ∑ i : Fin (ord S v).length,
        xiVal F (childSet ord S v i.1) (extAct U lam) ((ord S v).get i) * W (ω.child i) ≤
          ρ * W ω) :
    ∑ u ∈ Finset.univ.erase r, |hcInf (F.induce (U : Set V)) lam r u| ≤
      (Wp / Wm) * (ρ / (1 - ρ))
```

### Lemma H3 — `lemma_H3` (file `OccupationWeights.lean`)

`occE A K T w = sSup ((fun t => w * exp (1 - t) * max (1 + K * t - A * w) 0) ''
 {t | 0 ≤ t ∧ ENNReal.ofReal t ≤ T})`, `T : ℝ≥0∞`.  Statement: see the file (node data
`β η k : DNode … → ℝ`, `τ : DNode … → ℝ≥0∞`; hypotheses `λ_{v_ω} ≤ 1/(Δ β(ω))`,
`ofReal (X ω) ≤ τ ω`, and the displayed inequality of the spine; conclusion
`∑_i p(ω_i) W(ω_i) ≤ ρ W(ω)` with `W(ω) = √(η β)(1 + k X)`).  `lemma_H3_labels` is the version
for data depending only on the label.

### Corollary H4 — `corollary_H4` (file `DegreeCaps.lean`)

```lean
theorem corollary_H4 (F : SimpleGraph V) [DecidableRel F.Adj] (Δ : ℕ) (hΔ : 1 ≤ Δ)
    (hdeg : ∀ v, F.degree v ≤ Δ) (s b : ℝ) (hs : 0 < s) (hb : 0 < b) (hbe : b < Real.exp 1) :
    (∀ (U : Finset V) (lam : {u // u ∈ U} → ℝ),
      (∀ u, 0 < lam u ∧ lam u ≤ capH4 F Δ s b u.1) → ∀ r : {u // u ∈ U},
        ∑ u ∈ Finset.univ.erase r, |hcInf (F.induce (U : Set V)) lam r u| ≤ CH4 s b) ∧
    HCGap F (capH4 F Δ s b) (thetaH4 s b) ∧ 0 < thetaH4 s b ∧ thetaH4 s b ≤ 1
```

`capH4 F Δ s b v = b/(deg_F v + sΔ)`, `CH4 s b = √((1+s)/b)(1 + b/s)/√(s/b) · ρ/(1-ρ)`,
`ρ = √(b/e)`, `thetaH4 s b = (3/4)(4 max(b/s, 1/4))^{-(1 + CH4 s b)}`.

### Lemma T1 — `lemma_T1`, `AVHyp_of_triangleFree` (file `TriangleFreeAvail.lean`)

```lean
theorem lemma_T1 (F : SimpleGraph V) [DecidableRel F.Adj]
    (hTF : ∀ a b c : V, F.Adj a b → F.Adj b c → F.Adj a c → False)
    (Δ : ℕ) (s b : ℝ) (hs : 0 < s) (hb : Real.exp (1 / (1 + s)) < b)
    (hΔ : ΔT1 s b ≤ (Δ : ℝ)) (hdeg : ∀ v, F.degree v ≤ Δ) (L : V → Finset C)
    (hL : ∀ v, (F.degree v : ℝ) + s * (Δ : ℝ) ≤ ((L v).card : ℝ))
    (v : V) (σ_ext : V → C) (g : (V → C) → ℝ) :
    finE (ΩCond F L (F.neighborFinset v) σ_ext) (fun τ =>
        if (availCard F L τ v : ℝ) < 1 + 1 / capH4 F Δ s b v then (g τ) ^ 2 else 0) ≤
      (CT1 s b / (Δ : ℝ)) *
        (∑ i ∈ F.neighborFinset v, finNormSq (ΩCond F L (F.neighborFinset v) σ_ext) (Qv F L i g) +
          finNormSq (ΩCond F L (F.neighborFinset v) σ_ext) g / (Δ : ℝ))
```

`ΩCond F L S σ_ext` = proper colourings agreeing with `σ_ext` off `S` (uniform measure on it =
conditional law given the exterior).  `δ = e^{-1/(1+s)} - 1/b`, `ε = sδ/4`, `ΔT1 = 4/(sδ)`,
`CT1 = 32/ε² + 128/ε⁴`.  `AVHyp_of_triangleFree` : under the same hypotheses,
`AVHyp F L (capH4 F Δ s b) Δ (CT1 s b)`.

### Theorem B — `theorem_B`, `theorem_B_unit_rate_gap`, `theorem_B_q_colorings`, `theorem_B_exists` (file `TheoremB.lean`)

```lean
theorem theorem_B
    (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V] (hTF : G.CliqueFree 3)
    (ε : ℝ) (hε : 0 < ε) (Δ : ℕ) (hΔ : ΔB ε ≤ Δ)
    (hdeg : ∀ v, G.degree v ≤ Δ)
    (L : V → Finset C)
    (hL : ∀ v, (G.degree v : ℝ) + ε * (Δ : ℝ) ≤ ((L v).card : ℝ)) :
    0 < kappaB ε ∧
    HasUnitRateGap G L (kappaB ε) ∧
    IsRevPSDChain (Ω G L) (heatBathKernel G L) ∧
    HasChainGap (Ω G L) (heatBathKernel G L) (kappaB ε / (Fintype.card V : ℝ)) ∧
    (∀ {ε' : ℝ}, 0 < ε' → ε' < 1 → ∀ {σ₀ : V → C}, σ₀ ∈ Ω G L → ∀ {t : ℕ},
      ((Fintype.card V : ℝ) / kappaB ε) *
        ((1 / 2 : ℝ) * (∑ v : V, Real.log ((L v).card : ℝ)) + Real.log (1 / (2 * ε'))) ≤ (t : ℝ) →
      tvDist (Ω G L) (fun y => markovPow (Ω G L) (heatBathKernel G L) t σ₀ y) ≤ ε') ∧
    (∀ {ε' : ℝ}, 0 < ε' → ε' < 1 → ∀ {σ₀ : V → C}, σ₀ ∈ Ω G L → ∀ {t : ℕ},
      ⌈((Fintype.card V : ℝ) / kappaB ε) *
        ((1 / 2 : ℝ) * (∑ v : V, Real.log ((L v).card : ℝ)) + Real.log (1 / ε'))⌉₊ ≤ t →
      tvDist (Ω G L) (fun y => markovPow (Ω G L) (heatBathKernel G L) t σ₀ y) ≤ ε')
```

`kappaB ε = thetaH4 ε (bB ε) / 20`, `bB ε = (e^{1/(1+ε)} + e)/2`,
`ΔB ε = ⌈max (ΔstarC ε (b/(1+ε)) (b/ε) θ (CT1 ε b)) (max (ΔT1 ε b) 1)⌉₊`.
`theorem_B_exists` is the `∃ κ > 0, ∃ Δ₀, ∀ …` form; `theorem_B_q_colorings` is the case
`L_v = [q]`, `q ≥ (1+ε)Δ`.  The theorem holds for every `ε > 0` (the spine states `ε ∈ (0,1]`).

## `#print axioms` (output of `lake env lean scratch/Axioms.lean`, 2026-11-30)

Every one of the following depends only on `[propext, Classical.choice, Quot.sound]`:
`hardCore_gap_of_influence`, `capped_lift`, `comparison_theorem`, `lemma_H1`, `lemma_H2`,
`lemma_H3`, `corollary_H4`, `lemma_T1`, `AVHyp_of_triangleFree`, `theorem_B_unit_rate_gap`,
`theorem_B`, `theorem_B_q_colorings`, `theorem_B_exists`, `lemma_C1`, `l2_to_tv`,
`hcMarg_eq_xiVal`, `lemma_C3`, `mixing_time_bound`, `theorem_A_of_components`,
`pressure_bound`, `proposition_F1`, `proposition_F2`, `proposition_F3`,
`theorem_A_of_hcGeneral`, `hcGeneral_of_propN`, `OC.ordered_contraction`, `theorem_A`.
(`theorem_A : ∀ (W : Witness), PropN W → TheoremAStatement`.)

## Statement issues (spine vs. what is true / formalised)

None of the spine statements of Sections 2-4 was found false.  Deviations and remarks:

1. **Lemma H2, sign of ρ.**  The spine asks only `ρ < 1`.  The statement is true as written,
   but only because the hypothesis at the root forces `ρ ≥ 0` (`0 ≤ ∑ p W ≤ ρ W(root)`,
   `W > 0`); for `ρ < 0` the hypothesis is unsatisfiable.  The paper states `ρ ∈ (0,1)`; fine.
2. **Lemma C2 / Theorem C, `θ ≤ 1`.**  Lemma C2 in the spine does not list `θ ≤ 1`; the Lean
   statement assumes it (it is used to absorb `K₁` into `K₁/θ²`; without it the bound is
   `(2K₁ + 2K₃/θ²) D`).  This is harmless: (HC) for a single-vertex `U` already forces
   `θ ≤ 1` whenever `V(F) ≠ ∅`, since the one-site hard-core chain has gap exactly 1.
3. **Lemma H1/H3/H4, `Δ ≥ 1`.**  The Lean statements assume `1 ≤ Δ` (the caps `c₊/Δ` are
   meaningless for `Δ = 0`).
4. **Corollary H4** is proved for all `0 < b < e` (spine: `1 < b < e`; paper: `1 ≤ b < e`) and
   all `s > 0`; `c₊ = max(b/s, 1/4)` so that `c₊ ≥ 1/4` also when `s > 4b`.  For `s ≤ 1 ≤ b`
   this is `b/s`, as in the paper.  The Lean row-sum constant is
   `√((1+s)/b)(1+b/s)/√(s/b) · ρ/(1-ρ)`, equal to the paper's `√(1+1/s)(1+b/s)ρ/(1-ρ)`.
5. **Lemma T1** is proved for all `s > 0` and all `b > e^{1/(1+s)}` (the upper bound `b < e`
   and `s ≤ 1` of the spine are not needed for T1 itself), for *every* exterior colouring
   (for an infeasible exterior the fibre is empty and the claim is trivial).
6. **Theorem B** is proved for every `ε > 0` (spine: `ε ∈ (0,1]`).
7. **Mixing time (spine S2 change).**  Both forms are proved: the real-threshold form with
   `ln(1/(2ε'))` and the ceiling form with `ln(1/ε')` (`⌈·⌉₊` is the natural-number ceiling,
   so no sign issue arises).
8. **Lemma C3** is proved for `q ≥ 2` and `Δ ≥ 1` (spine: `q ≥ Δ + 1`), and for general lists
   of size ≥ 2 (`padding_lists`).

Sections 5-6 (statements as in `sections/palette.tex`, `sections/general.tex`; the spine gives
only an envelope for these):

9. **Proposition F(1) needs `Δ ≥ 1`** (for `Δ = 0` the Lean value of `Π_v` is 0 and
   `Φ_v = Q > b_max`); implicit in the paper.  Lean: `hΔ : 1 ≤ Δ`.
10. **Proposition F(3): the hypothesis "`v` of degree `Δ`" is not needed** — for any `v`,
    `M = q - deg(v) + |X| ≥ sΔ + |X|` and the argument is unchanged
    (`FP.admissibleSubset_anyDegree_of_pressureBound`).  The stated form is proved as well.
11. **Theorem P**: the hypothesis `s < 1` is not used and `K ≥ 1` is used only as `K > 0`.
    The theorem does not assert `C₁' ≥ 0`, although it is fed back as `C₀ ≥ 0` in the
    induction of Proposition F(2) (see proof-gap 7).
12. **Pressure inequalities / lower bounds**: hold for `y ≥ 0` (paper: `y > 0`) and for every
    real `x₀` (paper: `x₀ ∈ [0,1]`); the envelope bound `E ≤ 5` needs `K ≥ 0` (implicit).
13. **Witness**: the proof of Theorem A uses `ς` monotone with `ς₀ = 0`, `ς₁₁₂ = 1`, `h` affine
    on slabs with values in `[1/500, 1]`, `w, m ≥ 0` and the row sums; monotonicity of the
    heights (`Witness.h_mono`) is *not* used in Lean (`J` is monotone by construction), and
    "leaves have type 0" is not needed (any valid type works).
14. **Proposition N** is formalised with the function `J_{l,z,j}` of the paper (a supremum);
    the program verifies the stronger inequality with `Ĵ ≥ J`.


## Proof-gap findings (source notes / paper proofs vs. Lean proofs)

No incorrect step was found in the parts formalised; the following are places where the Lean
proof differs from, or had to supplement, the written proofs.

1. **Lemma H2 (deletion tree).**  The written proofs (5/4 paper Thm 2.2(2); new paper
   Lemma "Weighted contraction") differentiate a tree of independent variables `λ_ω` and use
   the chain rule along root-to-node paths.  The Lean proof avoids the multivariable tree
   entirely: from the one-step identity `Ψ_S(v→u) = -∑_i p(ω_i) Ψ_{S_i}(w_i→u)` one gets
   `R(ω) ≤ ∑_i p(ω_i)(1 + R(ω_i))` for the row sums, and then `R(ω) ≤ ρ/(1-ρ) · W(ω)/W₋`
   by induction on `|S|`.  No `arsinh` change of variables is needed.
2. **Lemma T1, Step 2 (Doob martingale).**  Formalised in operator form: with `P_i` the
   conditional expectation in coordinate `i` and `G_k = P_{i_k}⋯P_{i_1} a_v`,
   `a_v - G_d = ∑_k Q_{i_k} G_{k-1}`, `|Q_{i_k} G_{k-1}| ≤ 1`, and
   `ν[(Q_i G) h²] = ν[(Q_i G)(Q_i h)(h + P_i h)]`.  Instead of two Cauchy-Schwarz steps the
   Lean proof uses the pointwise AM-GM form
   `|ν[(a_v - G_d) h²]| ≤ (∑_i ν[(Q_i h)²])/(2α) + 2α d ν[h²]` (all `α > 0`), which avoids
   square roots; the resulting constant is `C = 32/ε² + 128/ε⁴` with `ε = (s/4)(e^{-t_s}-1/b)`
   (paper: `128 ζ⁻⁴`, same `ζ = ε`).
3. **Lemma T1, Step 1 (mean).**  The Lean proof replaces "AM-GM over colours + monotonicity
   of `x ↦ x e^{-d/(x(1-1/m))}`" by one tangent-line inequality
   `e^{-κx} ≥ e^{-κt}(1 + κt - κx)` at `t = 1/(1+s)`, `κ = m/(m-1)`, which gives
   `∑_c ∏_i (1-p_{ic}) ≥ e^{-κt}(ℓ(1+κt) - κd) ≥ e^{-κt}(d+m)` directly.  The explicit
   threshold is `Δ ≥ 4/(sδ)`, `δ = e^{-1/(1+s)} - 1/b` (this single condition implies the three
   conditions listed in the paper's proof).
4. **Theorem C, use of (AV).**  (AV) is applied to `g = Q_v f`, which needs
   `∑_{u,v} ‖Q_u Q_v f‖² ≤ (1 + 8/s) D + (3/4) Θ(f)`: diagonal terms give `D`, non-adjacent
   pairs give `Θ_uv/4`, adjacent pairs use Lemma C1(4).  (In the 5/4 paper only adjacent
   pairs occurred.)  Lean: `sum_all_QuQv_le`, `global_bad_energy_of_AV` with
   `C_glob = K(28 + 74/s)`.
5. **Lemma C2 constants.**  All numerical constants of Lemma 4.2 of the 5/4 paper were made
   symbolic (see `LiftBasic`: `liftK1`, `liftK3`, `liftCbad`, `liftKd`, `liftKo`, `liftC2`);
   the ratio bound `p_i(η)/p_i(σ) ≤ 1 + 1/s` uses the surplus relative to `deg_F(i)`
   (`pInv_le_ratio_mul_pInv`).  No step of the 5/4 proof failed to generalise.

6. **Theorem P (pressure bound)**: no error or gap found in Steps 0-5.  Differences of the
   Lean proof: both Cauchy-Schwarz steps of Step 1 are replaced by AM-GM with a free parameter
   (no square roots; the assumption `ϰ ≤ 1` is not needed); `Γ(σ)` may be *any* selection of
   `M` colours absent from `N(v) \ X` depending only on the colours outside `X`; on the bad
   event the bound `φ_j ≤ 2u_j/(sΔ)` cancels `u_i ℓ_ij/u_j` exactly (no bound on `u_i/u_j`
   needed); Step 4 uses the exact inequality `r·w(r) ≤ w(1) = ψ(y)`; Step 5, case
   `M ≥ 2Δ/δ`, uses `e^{-x} ≤ 1/(1+x)`; the cutoff gives constant 32 where the paper has 16.
7. **Proposition F(2)/(3), sign of constants (small gap).**  Theorem P requires `C₀ ≥ 0` but
   does not assert that its output constant is nonnegative, and the induction on `m` feeds it
   back in.  Repair: use `max C 0` and the (unstated) monotonicity "admissible with `C` ⟹
   admissible with any `C' ≥ C`", valid because `D(g)/Δ + ‖g‖²/Δ² ≥ 0`
   (`FP.admissible_mono_const`; also `Admissible.mono` in `TheoremA.lean`).
8. **Proposition F(1)**: instead of Banach's theorem in log coordinates, Lean uses
   `b' ≤ e^T b ⟹ Φ(b') ≤ e^{T/Q} Φ(b)`; uniqueness and the rate (eq:iterates) follow, and
   existence is `sup_m β^(m)` (no continuity of `Φ` needed).  The Lipschitz constants are
   obtained without partial derivatives: `Φ_v(b - ε) ≥ Φ_v(b) - 2ε/s` and
   `D_v(X; b - ε) ≥ D_v(X; b) - (1+s)·2ε/s` for `b ≥ s`, `ε ≤ s/2` (the latter choice of `ε'`
   uses `s < 1`).  The inequality comparing `Φ_v` with the output of Theorem P only uses
   `(Δ - deg v)/Δ ≥ 0`.
9. **Proposition O (ordered contraction)**: the uniformly random ordering is replaced by an
   induction on `|X|` choosing the first vertex (`OC.exists_ordering`): for every `f` there is
   an ordering with `∑_p f(w_p, #earlier neighbours of w_p) ≤ ∑_i (m_i+1)⁻¹ ∑_{n ≤ m_i} f(i, n)`.
   The concavity of `G(y) = Q⁻¹ e^{ψ(y)/Q}` (`G'' ≤ 0`) is not proved; the tangent inequality
   `G(y) ≤ 1/s + ℓ_s (y - 1/s)` is proved directly from the integral representations of `ψ`,
   `ψ'` and convexity of `exp`, for all `y ≥ 0`.  `J` outside `[0,1]` is irrelevant (all
   arguments lie in `(-∞, 1]`, where `J` is monotone with values in `[0,5]`).
10. **Theorem A assembly**: the caps are bounded by `c₋ = 1/b_max ≤ ΔΛ_v ≤ c₊ = 1/(s - δ)` in
    `theorem_A_of_components` (no numerics needed there); the hard-core part uses `c₊ = 7`.
    The existence of a type for every vertex uses only `1 ≤ Π_v ≤ ψ(1/s)`, which follows from
    the fixed-point equation and `s ≤ b_v ≤ b_max`.

## Sections 5-6 (general graphs, Theorem A)

Statement layer (`GeneralDefs.lean`, `GeneralSetup.lean`): `Admissible`, `PressureBound`
(Theorem P), `FixedPointStatement` (Prop. F(1)), `AdmissibleFixedPoint` (F(2)),
`AdmissibleSubset` (F(3)), `Witness`, `PropN W` (Proposition N), `OrderedContraction`
(Prop. O), `HCGeneral W`, `TheoremAStatement`.

### Theorem A — `theorem_A` (file `GeneralFinal.lean`)

```lean
theorem theorem_A.{u} (W : Witness) (hN : PropN W) : TheoremAStatement.{u}

def TheoremAStatement.{u} : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∃ Δ₀ : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Δ q : ℕ),
    Δ₀ ≤ Δ → (∀ v, G.degree v ≤ Δ) → (2311 / 2000 : ℝ) * (Δ : ℝ) ≤ (q : ℝ) →
      HasUnitRateGap G (unifList q) κ ∧
      HasChainGap (Ω G (unifList q)) (heatBathKernel G (unifList q)) (κ / (Fintype.card V : ℝ)) ∧
      (∀ ε : ℝ, 0 < ε → ε < 1 → ∀ σ₀ ∈ Ω G (unifList q), ∀ t : ℕ,
        ⌈((Fintype.card V : ℝ) / κ) *
          ((Fintype.card V : ℝ) / 2 * Real.log (q : ℝ) + Real.log (1 / ε))⌉₊ ≤ t →
        tvDist (Ω G (unifList q))
          (fun y => markovPow (Ω G (unifList q)) (heatBathKernel G (unifList q)) t σ₀ y) ≤ ε)
```

**The only hypothesis is `PropN W`** for a witness `W : Witness`:

- `Witness` is a structure holding the table of Section 6 (`ς : Fin 113 → ℝ`, heights
  `h : Fin 112 → ℝ → ℝ`, multipliers `w : Fin 112 → Fin 721 → Fin 10 → ℝ`,
  `m : Fin 112 → Fin 721 → Fin 7 → ℝ`) together with its structural properties (`ς` strictly
  increasing from 0 to 1; each `h_z` affine on every `[l/720,(l+1)/720]`, nondecreasing, with
  values in `[1/500, 1]` on `[0,1]`; `w, m ≥ 0`; the entries of `w_z(k/720)` sum to
  `h_z(k/720)`).  These are exactly the facts stated about the witness in Subsection 6.1 /
  Section 7 of the paper; the verification program checks them (except `h ≥ 1/500`, which the
  paper states "by inspection").
- `PropN W` is the inequality (numerical) of the paper, quantified over all slabs `l < 720`,
  types `z, j < 112` and real `x, t, t̄`, with `J_{l,z,j}` defined as the supremum (`sSup`) in the
  paper's display (J) and the integral as an interval integral.  It is a `Prop`-valued
  definition passed as an argument; it is not an axiom.  It is proved for the paper's table as
  `propN_paperWitness` (see "Proposition N in Lean"); the smallest height of that table is
  0.0020043 ≥ 1/500.

Components (all with standard axioms only):

| Lean name | File | Statement |
|---|---|---|
| `pressure_bound` | `PressureBound.lean` | `PressureBound` — **Theorem P**, unconditional |
| `proposition_F1` (= `FP.fixedPoint_statement`) | `GeneralMain.lean` / `FixedPointMain.lean` | `FixedPointStatement s F Δ` for `0 < s < 1`, `Δ ≥ 1`, max degree `≤ Δ` — **Prop. F(1)** |
| `proposition_F2`, `proposition_F3` | `GeneralMain.lean` | `AdmissibleFixedPoint`, `AdmissibleSubset` — **Prop. F(2), F(3)**, unconditional |
| `OC.Setting.refined_thresholds`, `OC.Setting.capG_bounds` | `OrderedWitness.lean` | `B_{z+1} ≤ b_v ≤ b*_v ≤ B_z`, `2/Δ ≤ Λ_v ≤ 7/Δ` (Lemma "Refined thresholds") |
| `OC.feedback`, `OC.pressure_lower`, `OC.mass_bound`, `OC.pressure_upper` | `OrderedPressure.lean` | Lemma "Pressure inequalities" |
| `OC.sum_Mvec_le`, `OC.sum_Vvec_le`, `OC.sum_Lrow_le` | `OrderedLowerBounds.lean` | Lemma "Seven constraints and ten lower bounds" |
| `OC.occE_le_five` | `OrderedEnvelope.lean` | `E_{A,K,T}(w) ≤ 5` for `A ≥ 1/2`, `0 ≤ K ≤ 2`, `w ≥ 0` |
| `OC.ordered_contraction` | `OrderedContraction.lean` | `PropN W → OrderedContraction W F Δ b typ` for `Δ ≥ 6000`, padded `F` — **Prop. O** |
| `hcGeneral_of_propN` | `GeneralFinal.lean` | `PropN W → HCGeneral W` with `θ = (3/4)·28^{-(1+C_G)}`, `C_G = (1943/200)/√(1/3500) · ρ/(1-ρ)`, `Δ₃ = 6000` |
| `theorem_A_of_components`, `theorem_A_of_hcGeneral` | `TheoremA.lean`, `GeneralMain.lean` | assembly via Theorem C, Lemma C3, mixing |

Explicit constants of Theorem P (witnesses of the existential): with `Y₀ = K/b_min`,
`tol = δ²/8`, `Ca = 4(1+Y₀)² + 2(1+Y₀) + 1/s`, `ε = min(1/(4(1+Y₀)), tol/(2Ca))`,
`W₀ = (1+Y₀)/ε`, `A = (3/ε + 4/s + Y₀)(2/s)`, `Kc = K(4/s²)(1+1/s)C₀`, `α = tol/(8W₀²A)`,
`ϰ₀ = min(α·tol/(8W₀²A), tol/(8W₀²(Kc+1)))`, `N = ⌈8W₀²(8/s²+Kc)/tol⌉ + 1`:
`Δ₁ = max(N, ⌈2/s⌉, ⌈4/δ⌉)`, `C₁ = 2/ϰ₀ + 32/(δ²ϰ₀)`.

How Sections 5-6 were produced: the statement layer (`GeneralDefs`, `GeneralSetup`) and the
assembly (`TheoremA`, `GeneralMain`, `GeneralFinal`) were written first, with every target fixed
as a `Prop`-valued definition; the three proof packages (`Pressure*`, `FixedPoint*`,
`Ordered*`) were then developed in separate build clones against these fixed statements and
merged only after checking that no existing file had been modified, that they contain no
`sorry`/`axiom`/`native_decide`, and that the merged library builds here.  The kernel-checked
statements `pressure_bound : PressureBound`, `proposition_F2 : AdmissibleFixedPoint`,
`proposition_F3 : AdmissibleSubset`, `hcGeneral_of_propN : PropN W → HCGeneral W`,
`theorem_A : PropN W → TheoremAStatement` are stated in terms of the definitions of the
statement layer only.

## What remains

1. **Proposition N: done** (2026-11-30).  The only part of `theorem_A_unconditional` not checked by
   the kernel is the 180 `native_decide` evaluations of the checker (compiler, interpreter and GMP
   runtime are trusted for them).  A kernel-only (`decide +kernel`) run was not attempted: the
   compiled run already takes 33–98 minutes per batch of 4 slabs (measured), and kernel
   reduction of the same computation is much slower.
2. **Corollary 1.1 and Subsection 4.2 (spine S4 additions) are not formalised**; the spine
   itself marks Corollary 1.1 as "Not formalized" (it relies on the external theorem
   [CLV21, Thm 1.12]).  What exists already: Theorem B for *all* list instances with surplus
   `εΔ` (so the Poincaré inequality of every pinned instance is covered once the pinning
   reduction is formalised) and irreducibility (`Lop_ker_const` of the 5/4 library, surplus 2).
   Missing: the pinning reduction, marginal lower bounds and spectral independence for surplus
   lists (the 5/4 library has both only under `|L_v| ≥ 5Δ/4`), and the path-coupling Lemma
   "Many colors".
3. Metropolis / flip dynamics are out of scope of the paper (the 5/4 library has them).

