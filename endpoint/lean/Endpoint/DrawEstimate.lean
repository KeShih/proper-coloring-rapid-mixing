import Endpoint.DrawEstimateSlots

/-! # The weighted score budget at a selected parent -/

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

def drawConstant (c ρ : ℝ) : ℝ :=
  2 * ((8 : ℝ)^2 * Draw.factorC c ρ + Draw.correctionC c (momentConstant ρ))

omit [Fintype S] in
/-- For any choice of the scalar center, the draw budget follows from
the deterministic slot, schedule and regularity conditions. -/
theorem eight_budget {a : ℝ} {K : ℕ}
    (horig : ∀ k, A.original k = A.graph.neighborFinset k)
    (hmargin : ∀ k, (A.original k).card + 2 ≤ Fintype.card C)
    (hsel : ∀ h, good h → Small A.graph j (a * q) (selected h.1))
    (hreg : ∀ (w : A.Chosen d j good) (x : V → Option C), reg w x →
      4 * a * q ≤ ((Reports.legal (A.original (j w.val.2.val)) x).card : ℝ))
    (hc : 0 < c₁) (hsmall : c₁ ≤ ρ * (4*a) / 8)
    (hK : drawConstant c₁ ρ ≤ K) :
    (A.eightDraws d j good hρ hs c₁ center reg).Budget K := by
  intro w
  let b := A.endFrame d j w.val.1
  let i := j w.val.2.val
  have ho : b.original = A.original := A.original_finish d _ _
  have hm : (b.original i).card + 2 ≤ Fintype.card C := by rw [ho]; exact hmargin i
  have ht := momentConstant_nonneg ρ hρ
  refine ⟨Draw.factorC c₁ ρ,12*q,Draw.correctionC c₁ (momentConstant ρ),
    Draw.factorC_nonneg hc ρ, Draw.correctionC_nonneg ht, ?_, ?_⟩
  · simpa only [drawConstant,eightDraws,Nat.cast_ofNat] using hK
  intro σ
  let x := slots (b.memo i) b.graph i σ.val
  let D := categorical (b.original i) hρ.le hs
  refine D.eight_bounds x (b.graph.neighborFinset i) hc ht hρ (by linarith) hm
    (fun _ => filter_subset _ _) ?_
  intro hr
  have hlegal : 4 * a * q ≤ ((Reports.legal (b.original i) x).card : ℝ) := by
    rw [ho]
    exact hreg w x hr
  obtain ⟨m,hlo,hmt⟩ := A.selected_concentrated d j w.val.1 w.val.2 horig w.property.2.1
    (hsel _ w.property.1) hρ (by linarith) σ.val hlegal
  refine ⟨m, ?_, hmt⟩
  exact le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg _)) (by norm_num)) hlo

end Endpoint.History.Frame
end
