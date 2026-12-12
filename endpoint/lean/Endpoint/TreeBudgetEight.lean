import Endpoint.TreeBudgetConstants

/-! # Applying the tree comparison to eight categorical masks -/

open Finset ColoringFiveQuarters Endpoint.Order
open scoped Classical
noncomputable section

namespace Endpoint.History.Frame

open ReportLaw JointReport Thinning

universe u

variable {V S : Type u} {C : Type} [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] [Fintype S] [DecidableEq S] {t : ℕ}
    (A : Frame V C) (d : C) (j : S ↪ V) (good : Record S V C t → Prop)
    {ρ : ℝ} (hρ : 0 < ρ) (hs : 9 * ρ ≤ 1 / 8) (c₁ : ℝ)
    (center : A.Chosen d j good → ℝ)
    (reg : A.Chosen d j good → (V → Option C) → Bool)

local notation "q" => (Fintype.card C : ℝ)


omit [Fintype S] in
theorem eight_tree_of_passed (f : (V → C) → ℝ) {a : ℝ} {K : ℕ}
    (horig : ∀ k, A.original k = A.graph.neighborFinset k)
    (hmargin : ∀ k, (A.original k).card + 2 ≤ Fintype.card C)
    (hsel : ∀ h, good h → Small A.graph j (a * q) (selected h.1))
    (hreg : ∀ (w : A.Chosen d j good) (x : V → Option C), reg w x →
      4 * a * q ≤ ((Reports.legal (A.original (j w.val.2.val)) x).card : ℝ))
    (hc : 0 < c₁) (hsmall : c₁ ≤ ρ * (4*a) / 8)
    (hK : treeConstant c₁ ρ ≤ K)
    (he : ∀ w : A.Chosen d j good, ∀ z,
      (A.endFrame d j w.val.1).eventMass (j w.val.2.val) (some z) ≠ 0 →
      let P := Masks.multiplierConst (c₁/2) (restrictedConstant ρ) 8
      (A.eightDraws d j good hρ hs c₁ center reg).passedEstimate w z
        ((P/q)^2) ((P/q^2)^2) 304) :
    (A.eightDraws d j good hρ hs c₁ center reg).TreeBudget f K := by
  intro w
  let b := A.endFrame d j w.val.1
  let i := j w.val.2.val
  have ho : b.original = A.original := A.original_finish d _ _
  have hm : (b.original i).card + 2 ≤ Fintype.card C := by rw [ho]; exact hmargin i
  have hq : 0 < q := Nat.cast_pos.mpr (by omega)
  have ht := momentConstant_nonneg ρ hρ
  let L := restrictedConstant ρ
  let P := Masks.multiplierConst (c₁/2) L 8
  have hL : 0 ≤ L := restrictedConstant_nonneg hρ
  let D := categorical (b.original i) hρ.le hs
  refine (A.eightDraws d j good hρ hs c₁ center reg).parent_est f w
    (A.eight_disjoint d j good hρ hs c₁ center reg)
    (U := (P/q)^2) (T := (P/q^2)^2) (L := 304)
    (sq_nonneg _) (sq_nonneg _) (by norm_num) (l := 12*q) (Draw.factorC_nonneg hc ρ)
    (div_nonneg (Draw.correctionC_nonneg (c := c₁) ht) (sq_nonneg q))
    (mul_nonneg hL hq.le) ((treeConstant_eq hq c₁ ρ).trans_le hK) (he w) ?_ ?_
  · intro σ m k _
    exact (restricted_raw_bound (b.original i) _ (Draws.slotAt w σ.val)
      (b.graph.neighborFinset i) (b.slack i).le (D.subset m k) hρ (by linarith)).trans
        (mul_le_mul_of_nonneg_right (restrictedConstant_ge hρ) hq.le)
  intro σ
  let x := slots (b.memo i) b.graph i σ.val
  refine D.eight_residual_tree x (b.graph.neighborFinset i) hc ht hρ (by linarith) hm
    (fun _ => filter_subset _ _) ?_
  intro hr
  have hlegal : 4 * a * q ≤ ((Reports.legal (b.original i) x).card : ℝ) := by
    rw [ho]
    exact hreg w x hr
  obtain ⟨m,hlo,hmt⟩ := A.selected_concentrated d j w.val.1 w.val.2 horig w.property.2.1
    (hsel _ w.property.1) hρ (by linarith) σ.val hlegal
  exact ⟨m, le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg _)) (by norm_num)) hlo, hmt⟩

end Endpoint.History.Frame
