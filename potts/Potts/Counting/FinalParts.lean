import Potts.Counting.FinalAlgo

/-! # Targets, success events and per-part guarantees

Targets (public partition functions, no blanks):
* `ZR`: the remainder `(remGraph, remFactor, remList)`;
* `Zc c`: the tight component `c`;
* `Zcj c j`: the `j`-th peeled instance of `c`.

By `Counting.partition_decomposition` and `sum_pw_eq_prod_components`,
`(1 - ε/128) (Π_c Zc c) ZR ≤ Z ≤ (Π_c Zc c) ZR` (`decomposition_bounds`).

`Good s w` is the success event of the sub-estimate `s` on its block `w`:
`τ`-log-closeness to its target, required only when the sub-estimate is used
(the whole-component estimate when the rotor test on `c` succeeds, the peeled
ones when it fails). Each has probability at least `1 - δ'` (`good_prob`),
and on the success events the component estimate is `τ`-log-close to `Zc c`
(`compEst_logClose`).
-/

open Finset ColoringFiveQuarters Potts.Counting

set_option linter.unusedSectionVars false

namespace Potts.Final

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (A : V → Finset ℕ) (p : ℕ) (β : Sym2 V → ℚ) (ε δ : ℚ)

/-- Public partition function of the remainder. -/
def ZR : ℝ :=
  ∑ z ∈ Fintype.piFinset (remList G (betaR β) (etaR G ε) A),
    pw (remGraph G (betaR β) (etaR G ε) A) (remFactor G (betaR β) (etaR G ε) A)
      (remList G (betaR β) (etaR G ε) A) z

/-- Public partition function of a tight component. -/
def Zc (c : TComp G A β ε) : ℝ :=
  ∑ z ∈ Fintype.piFinset (cList G A β ε c), pw c.toSimpleGraph (cFactor G A β ε c) (cList G A β ε c) z

/-- Public partition function of the `j`-th peeled instance of `c`. -/
def Zcj (c : TComp G A β ε) (j : Fin c.toSimpleGraph.edgeFinset.card) : ℝ :=
  ∑ z ∈ Fintype.piFinset (cList G A β ε c),
    pw (peelGraph c.toSimpleGraph j) (peelFactor c.toSimpleGraph (cFactor G A β ε c) j)
      (cList G A β ε c) z

/-- Success event of a sub-estimate on its own block. -/
def Good : (s : Sub G A β ε) → (Fin (subLen G A p β ε δ s) → Bool) → Prop
  | none, w => LogClose (tauQ V ε) (remEst G A p β ε δ w) (ZR G A β ε)
  | some ⟨c, none⟩, w => Potts.Rotor.rotorTest c.toSimpleGraph (cList G A β ε c) = true →
      LogClose (tauQ V ε) (wholeEst G A p β ε δ c w) (Zc G A β ε c)
  | some ⟨c, some j⟩, w => Potts.Rotor.rotorTest c.toSimpleGraph (cList G A β ε c) = false →
      LogClose (tauQ V ε) (peelEst G A p β ε δ c j w) (Zcj G A β ε c j)

variable {G A p β ε δ}

/-! ### Facts about the component instances -/

/-- Proof: `hA` at `u.1.1`. (S) -/
theorem cList_subset (hA : ∀ v, A v ⊆ range p) (c : TComp G A β ε) (u : c) :
    cList G A β ε c u ⊆ range p := by
  exact hA _

/-- Proof: `compFactor_mem_Icc` with `Counting.tight_factor_mem_Icc` and
`betaR_mem_Icc`. (S) -/
theorem cFactor_mem_Icc (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1) (c : TComp G A β ε) :
    ∀ e ∈ c.toSimpleGraph.edgeFinset, 0 ≤ cFactor G A β ε c e ∧ cFactor G A β ε c e ≤ 1 := by
  exact compFactor_mem_Icc (tight_factor_mem_Icc (betaR_mem_Icc hβ)) c

/-- Tight components are degree-list instances: `deg_c u = |L u|`.
Proof: `compGraph_degree` and `Counting.tight_card_eq_degree`. (S) -/
theorem cGraph_degree_eq (c : TComp G A β ε) (u : c) :
    c.toSimpleGraph.degree u = (cList G A β ε c u).card := by
  exact (compGraph_degree c u).trans (tight_card_eq_degree u.1).symm

/-! ### Decomposition of the target -/

/-- **Decomposition**: `(1 - ε/128) (Π_c Zc) ZR ≤ Z ≤ (Π_c Zc) ZR`.
Proof: `trueZ_eq_sum_pw`, `Counting.partition_decomposition` (hypotheses:
`betaR_mem_Icc`, `effSpare_betaR_nonneg`, `η ≥ 0`), `sum_pw_eq_prod_components`
for `tG` (the definitions of `cFactor`, `cList` are those of `compFactor`,
`compList`), and `2 m η ≤ ε/128` (`etaR_eq_etaOf`, `Counting.two_mul_etaOf_le`)
with `Π_c Zc · ZR ≥ 0` (`sum_pw_nonneg`). (S) -/
theorem decomposition_bounds (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hspare : ∀ v, ∑ e ∈ G.incidenceFinset v, (1 - β e) ≤ ((A v).card : ℚ)) (hε : 0 < ε) :
    (1 - (ε : ℝ) / 128) * ((∏ c, Zc G A β ε c) * ZR G A β ε) ≤ trueZ G β A ∧
      trueZ G β A ≤ (∏ c, Zc G A β ε c) * ZR G A β ε := by
  have hβR := betaR_mem_Icc hβ
  have hsR := effSpare_betaR_nonneg hspare
  have hη0 : 0 ≤ etaR G ε := by exact_mod_cast (etaQ_pos (G := G) hε).le
  obtain ⟨h1, h2⟩ := partition_decomposition (η := etaR G ε) hβR hsR hη0
  have hZT : (∑ y ∈ Fintype.piFinset (tightList G (betaR β) (etaR G ε) A),
      pw (tightGraph G (betaR β) (etaR G ε) A) (tightFactor G (betaR β) (etaR G ε) A)
        (tightList G (betaR β) (etaR G ε) A) y) = ∏ c, Zc G A β ε c :=
    sum_pw_eq_prod_components _ _
  rw [← trueZ_eq_sum_pw, hZT] at h1 h2
  have hm : 2 * (G.edgeFinset.card : ℝ) * etaR G ε ≤ (ε : ℝ) / 128 := by
    rw [etaR_eq_etaOf]
    exact two_mul_etaOf_le (by exact_mod_cast hε.le) _ _
  have hnn : 0 ≤ (∏ c, Zc G A β ε c) * ZR G A β ε :=
    mul_nonneg (prod_nonneg fun c _ => sum_pw_nonneg fun e he => (cFactor_mem_Icc hβ c e he).1)
      (sum_pw_nonneg fun e he => (rem_hβ hβR e he).1)
  refine ⟨le_trans ?_ h1, h2⟩
  exact mul_le_mul_of_nonneg_right (by linarith) hnn

/-- Positive target, positive parts.
Proof: `decomposition_bounds` (upper) and nonnegativity of every factor
(`sum_pw_nonneg`): if `ZR = 0` or some `Zc c = 0` the product vanishes. (S) -/
theorem parts_pos (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hspare : ∀ v, ∑ e ∈ G.incidenceFinset v, (1 - β e) ≤ ((A v).card : ℚ)) (hε : 0 < ε)
    (hZ : 0 < trueZ G β A) : 0 < ZR G A β ε ∧ ∀ c, 0 < Zc G A β ε c := by
  have hdec := (decomposition_bounds hβ hspare hε).2
  have hR0 : 0 ≤ ZR G A β ε :=
    sum_pw_nonneg fun e he => (rem_hβ (betaR_mem_Icc hβ) e he).1
  have hC0 : ∀ c, 0 ≤ Zc G A β ε c := fun c =>
    sum_pw_nonneg fun e he => (cFactor_mem_Icc hβ c e he).1
  have hpos : 0 < (∏ c, Zc G A β ε c) * ZR G A β ε := lt_of_lt_of_le hZ hdec
  refine ⟨lt_of_le_of_ne hR0 fun h => ?_, fun c => lt_of_le_of_ne (hC0 c) fun h => ?_⟩
  · rw [← h, mul_zero] at hpos
    exact lt_irrefl _ hpos
  · rw [prod_eq_zero (mem_univ c) h.symm, zero_mul] at hpos
    exact lt_irrefl _ hpos

/-- Uncolorable components are peeling combinations.
Proof: `sum_pw_peel_of_not_nonempty` with `rotorTest_iff_nonempty (cGraph_degree_eq ·).le`. (S) -/
theorem Zc_eq_peel (c : TComp G A β ε)
    (hunc : Potts.Rotor.rotorTest c.toSimpleGraph (cList G A β ε c) = false) :
    Zc G A β ε c = ∑ j, peelWeight c.toSimpleGraph (cFactor G A β ε c) j * Zcj G A β ε c j := by
  have hd : ∀ u, c.toSimpleGraph.degree u ≤ (cList G A β ε c u).card :=
    fun u => (cGraph_degree_eq c u).le
  have hunc' : ¬ (Ω c.toSimpleGraph (cList G A β ε c)).Nonempty := by
    rw [← Potts.Rotor.rotorTest_iff_nonempty hd, hunc]
    simp
  exact sum_pw_peel_of_not_nonempty _ _ hunc'

/-- Proof: `sum_pw_peel_pos` (`cFactor_mem_Icc`, `compGraph_connected`,
`cGraph_degree_eq`). (S) -/
theorem Zcj_pos (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1) (c : TComp G A β ε)
    (j : Fin c.toSimpleGraph.edgeFinset.card) : 0 < Zcj G A β ε c j := by
  exact sum_pw_peel_pos (cFactor_mem_Icc hβ c) (compGraph_connected c)
    (fun u => (cGraph_degree_eq c u).le) j

/-! ### Success probabilities -/

/-- **Every sub-estimate succeeds with probability at least `1 - δ'`.**
Proof by cases on `s`, each an application of `estimate_logClose` with
`τ = tauQ`, `ε' = accQ = τ/8`, `δ' = failQ` (`tauQ_pos_le`, `failQ_pos_le`):
* `none`: lists `hA`, factors `Counting.rem_hβ`, spares `Counting.rem_effSpare`,
  activity `lamR_pos_le`; bounds `Counting.rem_partition_bounds` (with
  `Counting.etaOf_maxDegree`, `etaR_eq_etaOf`; `K_R λ_R < 1` and `θ = K_R λ_R ≤ τ/8`
  from `repairConst_mul_lamR_le`); `Z₀ = ZR > 0` from `parts_pos hZ`.
* `some ⟨c, none⟩`: if the rotor test fails the event is all tapes
  (`tapeProb_of_forall`); otherwise `soft_partition_bounds` with
  `hd = (cGraph_degree_eq ·).le`, `hcol` from `Potts.Rotor.rotorTest_iff_nonempty`,
  `θ = K_c λ_c = τ/8` (`rotorConst_mul_lamC`), spares
  `effSpare_nonneg_of_degree_le`; `Zc c > 0` from `parts_pos hZ`.
* `some ⟨c, some j⟩`: if the rotor test succeeds the event is all tapes;
  otherwise `soft_partition_bounds` on `peelGraph c.toSimpleGraph j` with
  `peelGraph_degree_le`, `peelGraph_nonempty` (`compGraph_connected`),
  `peelFactor_mem_Icc`; `Zcj c j > 0` from `Zcj_pos`. (M) -/
theorem good_prob (hA : ∀ v, A v ⊆ range p) (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hspare : ∀ v, ∑ e ∈ G.incidenceFinset v, (1 - β e) ≤ ((A v).card : ℚ))
    (hε : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ) (hδ1 : δ < 1) (hZ : 0 < trueZ G β A)
    (s : Sub G A β ε) :
    1 - (failQ G A β ε δ : ℝ) ≤ tapeProb (Good G A p β ε δ s) := by
  have hε1' : (ε : ℝ) ≤ 1 := by exact_mod_cast hε1.le
  obtain ⟨hτ0, hτ1⟩ := tauQ_pos_le (V := V) hε hε1
  have hτ1' : (tauQ V ε : ℝ) ≤ 1 := by
    have h4 : ((tauQ V ε : ℚ) : ℝ) ≤ ((1 / 4 : ℚ) : ℝ) := Rat.cast_le.2 hτ1
    norm_num at h4
    linarith
  have hτ0' : (0 : ℝ) < tauQ V ε := by exact_mod_cast hτ0
  obtain ⟨hf0, hf1⟩ := failQ_pos_le (G := G) (A := A) (β := β) (ε := ε) hδ hδ1
  have hf0' : (0 : ℝ) < failQ G A β ε δ := by exact_mod_cast hf0
  have hf1' : (failQ G A β ε δ : ℝ) ≤ 1 := by exact_mod_cast hf1
  have hacc : (0 : ℝ) < accQ V ε := by
    have : (0 : ℚ) < accQ V ε := by unfold accQ; positivity
    exact_mod_cast this
  have hacc' : (accQ V ε : ℝ) ≤ (tauQ V ε : ℝ) / 8 := by simp [accQ]
  have hβR := betaR_mem_Icc hβ
  have hsR := effSpare_betaR_nonneg hspare
  obtain ⟨hR, hC⟩ := parts_pos hβ hspare hε hZ
  rcases s with _ | ⟨c, _ | j⟩
  · -- the remainder
    have hηpos : 0 < etaR G ε := by exact_mod_cast etaQ_pos (G := G) hε
    have hηΔ : etaR G ε * (G.maxDegree + 2) ≤ 1 := by
      rw [etaR_eq_etaOf]; exact etaOf_maxDegree G hε1'
    obtain ⟨hl0, hl1⟩ := lamR_pos_le (G := G) (A := A) (β := β) hε hε1
    have hl0' : (0 : ℝ) < lamR G A β ε := by exact_mod_cast hl0
    have hl1' : (lamR G A β ε : ℝ) ≤ 1 := by exact_mod_cast hl1
    have hKl := repairConst_mul_lamR_le (G := G) (A := A) (β := β) hε hε1
    have hK1 : repairConst (Fintype.card (RP G A β ε)) (etaR G ε) * (lamR G A β ε : ℝ) < 1 := by
      linarith
    have hK0 : 0 ≤ repairConst (Fintype.card (RP G A β ε)) (etaR G ε) * (lamR G A β ε : ℝ) := by
      unfold repairConst; positivity
    obtain ⟨hlow, hupp⟩ := rem_partition_bounds (p := p) hA hβR hsR hηpos hηΔ hl0'.le hK1
    have h := estimate_logClose (W := RP G A β ε) (H := remGraph G (betaR β) (etaR G ε) A)
      (γ := remFactor G (betaR β) (etaR G ε) A) (L := remList G (betaR β) (etaR G ε) A) (p := p)
      (l := (lamR G A β ε : ℝ)) (ε' := (accQ V ε : ℝ)) (δ' := (failQ G A β ε δ : ℝ))
      (τ := (tauQ V ε : ℝ)) (Z₀ := ZR G A β ε)
      (fun u => hA u.1) (rem_hβ hβR) (rem_effSpare hβR hsR) hl0' hl1' hacc
      hf0' hf1' hτ1' hacc' hK0 hKl hR hlow hupp
    exact h
  · -- the whole component
    by_cases hT : Potts.Rotor.rotorTest c.toSimpleGraph (cList G A β ε c) = true
    · obtain ⟨hl0, hl1⟩ := lamC_pos_le (G := G) (A := A) (β := β) hε hε1 c
      have hl0' : (0 : ℝ) < lamC G A β ε c := by exact_mod_cast hl0
      have hl1' : (lamC G A β ε c : ℝ) ≤ 1 := by exact_mod_cast hl1
      have hKl := rotorConst_mul_lamC (G := G) (A := A) (β := β) c
      have hd : ∀ u, c.toSimpleGraph.degree u ≤ (cList G A β ε c u).card :=
        fun u => (cGraph_degree_eq c u).le
      have hcol := (Potts.Rotor.rotorTest_iff_nonempty hd).1 hT
      have hγ := cFactor_mem_Icc hβ c
      obtain ⟨hlow, hupp⟩ := soft_partition_bounds (p := p) (cList_subset hA c) hγ hd hcol
        hl0'.le (by rw [hKl]; linarith)
      have h := estimate_logClose (cList_subset hA c) hγ
        (fun u => effSpare_nonneg_of_degree_le (fun e he => (hγ e he).1) (hd u)) hl0' hl1'
        hacc hf0' hf1' hτ1' hacc' (by rw [hKl]; positivity) hKl.le (hC c) hlow hupp
      exact h.trans (tapeProb_mono fun w hw _ => hw)
    · have h1 : tapeProb (Good G A p β ε δ (some ⟨c, none⟩)) = 1 :=
        tapeProb_of_forall (E := Good G A p β ε δ (some ⟨c, none⟩)) fun w h => absurd h hT
      rw [h1]
      linarith
  · -- a peeled instance
    by_cases hT : Potts.Rotor.rotorTest c.toSimpleGraph (cList G A β ε c) = false
    · obtain ⟨hl0, hl1⟩ := lamC_pos_le (G := G) (A := A) (β := β) hε hε1 c
      have hl0' : (0 : ℝ) < lamC G A β ε c := by exact_mod_cast hl0
      have hl1' : (lamC G A β ε c : ℝ) ≤ 1 := by exact_mod_cast hl1
      have hKl := rotorConst_mul_lamC (G := G) (A := A) (β := β) c
      have hd : ∀ u, c.toSimpleGraph.degree u ≤ (cList G A β ε c u).card :=
        fun u => (cGraph_degree_eq c u).le
      have hdj := peelGraph_degree_le hd j
      have hcol := peelGraph_nonempty (compGraph_connected c) hd j
      have hγ := peelFactor_mem_Icc (cFactor_mem_Icc hβ c) j
      obtain ⟨hlow, hupp⟩ := soft_partition_bounds (p := p) (cList_subset hA c) hγ hdj hcol
        hl0'.le (by rw [hKl]; linarith)
      have h := estimate_logClose (cList_subset hA c) hγ
        (fun u => effSpare_nonneg_of_degree_le (fun e he => (hγ e he).1) (hdj u)) hl0' hl1'
        hacc hf0' hf1' hτ1' hacc' (by rw [hKl]; positivity) hKl.le (Zcj_pos hβ c j) hlow hupp
      exact h.trans (tapeProb_mono fun w hw _ => hw)
    · have h1 : tapeProb (Good G A p β ε δ (some ⟨c, some j⟩)) = 1 :=
        tapeProb_of_forall (E := Good G A p β ε δ (some ⟨c, some j⟩)) fun w h => absurd h hT
      rw [h1]
      linarith

/-- **Component estimate on the success events.**
Proof: if the rotor test on `c` succeeds, `compEst = wholeEst` and use `hg none`.
Otherwise `compEst = Σ_j w_j Ẑ_{c,j}`, `Zc c = Σ_j w_j Zcj c j` (`Zc_eq_peel`),
`w_j ≥ 0` (`peelWeight_nonneg`, `cFactor_mem_Icc`), each `hg (some j)` gives
`LogClose τ Ẑ_{c,j} (Zcj c j)`, and `LogClose.sum_mul` with `0 < Zc c`. (S) -/
theorem compEst_logClose (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1) (c : TComp G A β ε)
    (ws : (j : Option (Fin c.toSimpleGraph.edgeFinset.card)) →
      Fin (subLen G A p β ε δ (some ⟨c, j⟩)) → Bool)
    (hg : ∀ j, Good G A p β ε δ (some ⟨c, j⟩) (ws j)) (hZc : 0 < Zc G A β ε c) :
    LogClose (tauQ V ε) (compEst G A p β ε δ c ws) (Zc G A β ε c) := by
  unfold compEst
  split_ifs with hT
  · exact hg none hT
  · have hT' : Potts.Rotor.rotorTest c.toSimpleGraph (cList G A β ε c) = false := by
      simpa using hT
    rw [Zc_eq_peel c hT'] at hZc ⊢
    exact LogClose.sum_mul univ (fun j _ => peelWeight_nonneg (cFactor_mem_Icc hβ c) j)
      (fun j _ => hg (some j) hT') hZc

/-- **Positivity on every tape.**
Proof: colorable case: `estimate_pos` (`lamC_pos_le`). Uncolorable case:
`0 < Zc c = Σ_j w_j Zcj c j` (`Zc_eq_peel`) forces some `w_j > 0`
(`peelWeight_nonneg`, `Finset.exists_pos_of_sum_zero_of_exists_nonzero`-style
argument); then `Σ_j w_j Ẑ_{c,j} ≥ w_j Ẑ_{c,j} > 0` by `estimate_pos`. (S) -/
theorem compEst_pos (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1) (hε : 0 < ε) (hε1 : ε < 1)
    (c : TComp G A β ε)
    (ws : (j : Option (Fin c.toSimpleGraph.edgeFinset.card)) →
      Fin (subLen G A p β ε δ (some ⟨c, j⟩)) → Bool)
    (hZc : 0 < Zc G A β ε c) : 0 < compEst G A p β ε δ c ws := by
  unfold compEst
  split_ifs with hT
  · unfold wholeEst
    exact estimate_pos (by exact_mod_cast (lamC_pos_le (G := G) (A := A) (β := β) hε hε1 c).1) _
  · have hT' : Potts.Rotor.rotorTest c.toSimpleGraph (cList G A β ε c) = false := by
      simpa using hT
    rw [Zc_eq_peel c hT'] at hZc
    have hw := fun j => peelWeight_nonneg (cFactor_mem_Icc hβ c) j
    have hl0 : (0 : ℝ) < lamC G A β ε c := by
      exact_mod_cast (lamC_pos_le (G := G) (A := A) (β := β) hε hε1 c).1
    obtain ⟨j, -, hj⟩ := (Finset.sum_pos_iff_of_nonneg fun j _ =>
      mul_nonneg (hw j) (Zcj_pos hβ c j).le).1 hZc
    have hwj : 0 < peelWeight c.toSimpleGraph (cFactor G A β ε c) j :=
      (mul_pos_iff_of_pos_right (Zcj_pos hβ c j)).1 hj
    refine Finset.sum_pos' (fun i _ => mul_nonneg (hw i) (estimate_pos hl0 _).le)
      ⟨j, mem_univ _, mul_pos hwj ?_⟩
    unfold peelEst
    exact estimate_pos hl0 _

end

end Potts.Final
