import Bit.Width
import SpareOne.ConcentrationMedian
/-! Median selection by quadratic pairwise comparisons, including ties.
Only comparisons of exact rationals are used. -/
open Finset
namespace Bit
variable {r k : ℕ}
def middle (z : Fin (2*r+1) → ℚ) (i : Fin (2*r+1)) : Bool :=
  decide (r < (univ.filter (fun j => z j ≤ z i)).card ∧
    (univ.filter (fun j => z j < z i)).card ≤ r)

def midIndex (z : Fin (2*r+1) → ℚ) : Fin (2*r+1) :=
  ((List.finRange _).find? (middle z)).getD 0

def median (z : Fin (2*r+1) → ℚ) : ℚ := z (midIndex z)

theorem middle_iff (z : Fin (2*r+1) → ℚ) (i : Fin (2*r+1)) :
    middle z i = true ↔ SpareOne.median (fun j => z j) = (z i : ℝ) := by
  let y : Fin (2*r+1) → ℝ := fun j => z j
  let p := Tuple.sort y
  let m : Fin (2*r+1) := ⟨r,by omega⟩
  have h1 : (univ.filter (fun j => z j ≤ z i)).card =
      (univ.filter (fun j => (y ∘ p) j ≤ (z i : ℝ))).card := by
    symm
    apply card_equiv p
    intro j
    simp [Function.comp,y]
  have h2 : (univ.filter (fun j => z j < z i)).card =
      (univ.filter (fun j => (y ∘ p) j < (z i : ℝ))).card := by
    symm
    apply card_equiv p
    intro j
    simp [Function.comp,y]
  rw [middle,decide_eq_true_eq,h1,h2,← not_lt (a := r)]
  change (m.val < _ ∧ ¬ m.val < _) ↔ (y ∘ p) m = (z i : ℝ)
  rw [Tuple.lt_card_le_iff_apply_le_of_monotone (Tuple.monotone_sort y),
    Tuple.lt_card_lt_iff_apply_lt_of_monotone (Tuple.monotone_sort y),not_lt]
  exact le_antisymm_iff.symm

theorem median_cast (z : Fin (2*r+1) → ℚ) :
    (median z : ℝ) = SpareOne.median (fun i => z i) := by
  apply Eq.symm
  apply (middle_iff z _).mp
  unfold midIndex
  cases hf : (List.finRange _).find? (middle z) with
  | some i => exact List.find?_some hf
  | none =>
    let i := Tuple.sort (fun j => (z j : ℝ)) ⟨r,by omega⟩
    have hm : middle z i = true := (middle_iff z _).mpr rfl
    have hh := List.find?_eq_none.mp hf i (List.mem_finRange _)
    simp [hm] at hh

theorem median_fits {z : Fin (2*r+1) → ℚ} (hz : ∀ i, Fits k (z i)) : Fits k (median z) :=
  hz _

end Bit
