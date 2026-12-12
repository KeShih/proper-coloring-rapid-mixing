import Endpoint.SpareTail

/-! # The empty schedule when there are too few sites -/

open Finset ColoringFiveQuarters
open scoped Classical
noncomputable section

namespace Endpoint.History.Frame

variable {V C S : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  [Fintype S] [DecidableEq S] (A : Frame V C) (d : C) (j : S ↪ V)
  (F : (V → C) → ℝ) (H : Finset V) (b : ℝ)

omit [DecidableEq S] in
theorem near_empty_of_short {ζ : ℝ} {q : ℕ}
    (hnear : ∀ v ∈ H, ζ * q ≤ (A.near j v).card)
    (hm : (Fintype.card S : ℝ) < ζ * q) : H = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun v hv => ?_
  exact hm.not_ge ((hnear v hv).trans (Nat.cast_le.mpr (card_le_univ _)))

theorem accepted_empty_eq {D : ℝ} (hD : 0 ≤ D) (hH : H = ∅) :
    let P := A.acceptedProfile d j F D H b 0
    A.varianceSeq d j F 0 = ∑ h, P.μ h * P.W h (P.count h) := by
  intro P
  unfold P
  rw [A.acceptedProfile_top d j F D H b 0]
  have ha (h : Record S V C 0) : A.accept d j D H b 0 h := by
    simp [accept,Order.Small,Order.selected,hH,hD]
  rw [filter_true_of_mem (fun h _ => ha h)]
  rfl

theorem accepted_empty {D E : ℝ} {R : ℕ} (hD : 0 ≤ D) (hH : H = ∅) (he : 0 ≤ E) :
    let P := A.acceptedProfile d j F D H b 0
    A.varianceSeq d j F 0 ≤ (∑ h, P.μ h * P.W h (P.count h)) + R * E :=
  (A.accepted_empty_eq d j F H b hD hH).trans_le
    (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg R) he))

end Endpoint.History.Frame
