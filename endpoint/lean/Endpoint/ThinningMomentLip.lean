import Endpoint.ThinningMomentLipBound
import Endpoint.ThinningMomentPair

/-! # Bounded differences for the untruncated restricted total -/

open Finset
namespace Endpoint.Thinning

variable {V C : Type*} [DecidableEq V] [Fintype V] [DecidableEq C] [Fintype C]

theorem uncappedMass_insert (s : Finset V) (r : ℝ) (x : V → Option C)
    (realSlots : Finset V) (hr : 0 < r) (hr' : r ≤ 1) {R : Finset V} (hR : R ⊆ s)
    {i : V} (hi : i ∈ s) (hni : i ∉ R) :
    |(∑ y, uncappedMass s r x realSlots (insert i R) y) -
      (∑ y, uncappedMass s r x realSlots R y)| ≤ 4 / r^2 + 4 / r^3 := by
  rw [uncappedMass_sum s r x realSlots _ (insert_subset hi hR),
    uncappedMass_sum s r x realSlots R hR, add_sub_add_left_eq_sub]
  exact restrictedPairTotal_insert r x realSlots hr hr' hni

end Endpoint.Thinning
