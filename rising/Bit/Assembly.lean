import Bit.Estimator
import Potts.Counting.FinalRelabel
/-! Reassemble the list estimator using exact integer schedules. The proof
uses the published decomposition, repair, and zero-test theorems. -/
open Finset ColoringFiveQuarters Potts Potts.Counting Potts.Final

noncomputable section
namespace Bit
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (A : V → Finset ℕ) (p : ℕ) (β : Sym2 V → ℚ) (ε δ : ℚ)

def subLen : Sub G A β ε → ℕ
  | none => estLen (RP G A β ε) (remGraph G (betaR β) (etaR G ε) A) p (lamR G A β ε)
      (accQ V ε) (failQ G A β ε δ)
  | some ⟨c, none⟩ => estLen c c.toSimpleGraph p (lamC G A β ε c) (accQ V ε)
      (failQ G A β ε δ)
  | some ⟨c, some j⟩ => estLen c (peelGraph c.toSimpleGraph j) p (lamC G A β ε c)
      (accQ V ε) (failQ G A β ε δ)

def finalLen : ℕ := ∑ s, subLen G A p β ε δ s

/-! ### Sub-estimates -/

def remEst (w : Fin (subLen G A p β ε δ none) → Bool) : ℝ :=
  estimate (remGraph G (betaR β) (etaR G ε) A) (remFactor G (betaR β) (etaR G ε) A)
    (remList G (betaR β) (etaR G ε) A) p (lamR G A β ε) (accQ V ε) (failQ G A β ε δ) w

def wholeEst (c : TComp G A β ε) (w : Fin (subLen G A p β ε δ (some ⟨c, none⟩)) → Bool) : ℝ :=
  estimate c.toSimpleGraph (cFactor G A β ε c) (cList G A β ε c) p (lamC G A β ε c) (accQ V ε)
    (failQ G A β ε δ) w

def peelEst (c : TComp G A β ε) (j : Fin c.toSimpleGraph.edgeFinset.card)
    (w : Fin (subLen G A p β ε δ (some ⟨c, some j⟩)) → Bool) : ℝ :=
  estimate (peelGraph c.toSimpleGraph j) (peelFactor c.toSimpleGraph (cFactor G A β ε c) j)
    (cList G A β ε c) p (lamC G A β ε c) (accQ V ε) (failQ G A β ε δ) w

def compEst (c : TComp G A β ε)
    (ws : (j : Option (Fin c.toSimpleGraph.edgeFinset.card)) →
      Fin (subLen G A p β ε δ (some ⟨c, j⟩)) → Bool) : ℝ :=
  if Potts.Rotor.rotorTest c.toSimpleGraph (cList G A β ε c) = true then
    wholeEst G A p β ε δ c (ws none)
  else
    ∑ j, peelWeight c.toSimpleGraph (cFactor G A β ε c) j * peelEst G A p β ε δ c j (ws (some j))

def finalAlg (w : Fin (finalLen G A p β ε δ) → Bool) : ℝ :=
  if Potts.Rotor.rotorTest (zeroGraph G β) A = true then
    remEst G A p β ε δ (splitTape (subLen G A p β ε δ) w none) *
      ∏ c : TComp G A β ε,
        compEst G A p β ε δ c (fun j => splitTape (subLen G A p β ε δ) w (some ⟨c, j⟩))
  else 0

/-! ### Parameter facts -/

def Good : (s : Sub G A β ε) → (Fin (subLen G A p β ε δ s) → Bool) → Prop
  | none, w => LogClose (tauQ V ε) (remEst G A p β ε δ w) (ZR G A β ε)
  | some ⟨c, none⟩, w => Potts.Rotor.rotorTest c.toSimpleGraph (cList G A β ε c) = true →
      LogClose (tauQ V ε) (wholeEst G A p β ε δ c w) (Zc G A β ε c)
  | some ⟨c, some j⟩, w => Potts.Rotor.rotorTest c.toSimpleGraph (cList G A β ε c) = false →
      LogClose (tauQ V ε) (peelEst G A p β ε δ c j w) (Zcj G A β ε c j)

variable {G A p β ε δ}

set_option maxHeartbeats 800000 in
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
      (l := lamR G A β ε) (ε' := accQ V ε) (δ' := failQ G A β ε δ)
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

theorem finalAlg_of_rotorTest_false (h : Potts.Rotor.rotorTest (zeroGraph G β) A = false)
    (w : Fin (finalLen G A p β ε δ) → Bool) : finalAlg G A p β ε δ w = 0 := by
  simp [finalAlg, h]

theorem finalAlg_pos (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hspare : ∀ v, ∑ e ∈ G.incidenceFinset v, (1 - β e) ≤ ((A v).card : ℚ))
    (hε : 0 < ε) (hε1 : ε < 1) (hZ : 0 < trueZ G β A)
    (w : Fin (finalLen G A p β ε δ) → Bool) : 0 < finalAlg G A p β ε δ w := by
  have hT : Potts.Rotor.rotorTest (zeroGraph G β) A = true :=
    (rotorTest_zeroGraph_iff hβ hspare).2 hZ
  obtain ⟨-, hC⟩ := parts_pos hβ hspare hε hZ
  unfold finalAlg
  rw [if_pos hT]
  apply mul_pos
  · unfold remEst
    exact estimate_pos (by exact_mod_cast (lamR_pos_le (G := G) (A := A) (β := β) hε hε1).1) _
  · exact Finset.prod_pos fun c _ => compEst_pos hβ hε hε1 c _ (hC c)

theorem finalAlg_logClose (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hspare : ∀ v, ∑ e ∈ G.incidenceFinset v, (1 - β e) ≤ ((A v).card : ℚ))
    (hε : 0 < ε) (hε1 : ε < 1) (hZ : 0 < trueZ G β A)
    (w : Fin (finalLen G A p β ε δ) → Bool)
    (hall : ∀ s, Good G A p β ε δ s (splitTape (subLen G A p β ε δ) w s)) :
    LogClose ((ε : ℝ) / 4 + ε / 64) (finalAlg G A p β ε δ w) (trueZ G β A) := by
  have hT : Potts.Rotor.rotorTest (zeroGraph G β) A = true :=
    (rotorTest_zeroGraph_iff hβ hspare).2 hZ
  obtain ⟨-, hC⟩ := parts_pos hβ hspare hε hZ
  have hrem := hall none
  have hcomp : ∀ c ∈ (univ : Finset (TComp G A β ε)),
      LogClose (tauQ V ε) (compEst G A p β ε δ c
        (fun j => splitTape (subLen G A p β ε δ) w (some ⟨c, j⟩))) (Zc G A β ε c) :=
    fun c _ => compEst_logClose hβ c _ (fun j => hall (some ⟨c, j⟩)) (hC c)
  have hmul := hrem.mul (LogClose.prod univ hcomp)
  have hdec := decomposition_bounds hβ hspare hε
  have hε0 : (0 : ℝ) < ε := by exact_mod_cast hε
  have hε1' : (ε : ℝ) < 1 := by exact_mod_cast hε1
  have hD : LogClose (2 * ((ε : ℝ) / 128)) (trueZ G β A)
      ((∏ c, Zc G A β ε c) * ZR G A β ε) :=
    logClose_of_one_sub_mul_le hZ hdec.2 hdec.1 (by positivity) (by linarith)
  have hsum : (tauQ V ε : ℝ) + ∑ _c : TComp G A β ε, (tauQ V ε : ℝ) ≤ (ε : ℝ) / 4 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : (Fintype.card (TComp G A β ε) : ℝ) ≤ Fintype.card V := by
      exact_mod_cast card_TComp_le
    have hτ : (tauQ V ε : ℝ) = (ε : ℝ) / (4 * (Fintype.card V + 1)) := by
      simp [tauQ]
    rw [hτ]
    have hn : (0 : ℝ) < Fintype.card V + 1 := by positivity
    have h0 : (0 : ℝ) ≤ (ε : ℝ) / (4 * (Fintype.card V + 1)) := by positivity
    calc (ε : ℝ) / (4 * (Fintype.card V + 1)) +
          (Fintype.card (TComp G A β ε) : ℝ) * ((ε : ℝ) / (4 * (Fintype.card V + 1)))
        = (1 + (Fintype.card (TComp G A β ε) : ℝ)) * ((ε : ℝ) / (4 * (Fintype.card V + 1))) := by
          ring
      _ ≤ (1 + (Fintype.card V : ℝ)) * ((ε : ℝ) / (4 * (Fintype.card V + 1))) := by
          gcongr
      _ = (ε : ℝ) / 4 := by field_simp; ring
  unfold finalAlg
  rw [if_pos hT]
  have h1 := hmul.mono hsum
  rw [mul_comm (ZR G A β ε)] at h1
  have h2 := h1.trans hD.symm
  exact h2.mono (by linarith)

theorem finalAlg_success (hA : ∀ v, A v ⊆ range p)
    (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hspare : ∀ v, ∑ e ∈ G.incidenceFinset v, (1 - β e) ≤ ((A v).card : ℚ))
    (hε : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ) (hδ1 : δ < 1) (hZ : 0 < trueZ G β A) :
    1 - (δ : ℝ) ≤ tapeProb fun w : Fin (finalLen G A p β ε δ) → Bool =>
      |finalAlg G A p β ε δ w - trueZ G β A| ≤ ε * trueZ G β A := by
  have hε0 : (0 : ℝ) < ε := by exact_mod_cast hε
  have hε1' : (ε : ℝ) < 1 := by exact_mod_cast hε1
  have hsub : ∀ w : Fin (finalLen G A p β ε δ) → Bool,
      (∀ s, Good G A p β ε δ s (splitTape (subLen G A p β ε δ) w s)) →
        |finalAlg G A p β ε δ w - trueZ G β A| ≤ ε * trueZ G β A := by
    intro w hall
    have h2 := abs_sub_le_of_logClose (finalAlg_logClose hβ hspare hε hε1 hZ w hall)
      (by linarith)
    calc _ ≤ 2 * ((ε : ℝ) / 4 + ε / 64) * trueZ G β A := h2
      _ ≤ ε * trueZ G β A := by nlinarith
  have hU := tapeProb_splitTape_union (subLen G A p β ε δ) (Good G A p β ε δ)
    (d := fun _ => (failQ G A β ε δ : ℝ)) (fun s => good_prob hA hβ hspare hε hε1 hδ hδ1 hZ s)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_Sub_mul_failQ] at hU
  exact hU.trans (tapeProb_mono hsub)
end Bit
