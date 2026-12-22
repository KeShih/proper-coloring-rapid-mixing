import Endpoint.SpareTailAccepted

/-! # Variance after true pins on the accepted histories -/

open Finset ColoringFiveQuarters
open scoped Classical
noncomputable section

namespace Endpoint.History.Frame

variable {V C S : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  [Fintype S] [DecidableEq S] (A : Frame V C) (d : C) (j : S ↪ V)
  (F : (V → C) → ℝ) (D : ℝ) (H : Finset V) (b : ℝ) (n : ℕ)

local notation "P" => (A.acceptedProfile d j F D H b n)

/-- Starting with the accepted variance, true pins cost at most a polynomial
factor in the number of tested vertices. The acceptance probability does
not occur in the denominator. -/
theorem accepted_pin_retention {c : ℝ} {k₀ R : ℕ} (hp : A.FixedPins)
    (hmargin : ∀ i, (A.original i).card + 2 ≤ Fintype.card C)
    (hc : 0 < c) (hb : c * Fintype.card C ≤ b)
    (hstart : 2 ≤ c * ((k₀ : ℝ) + 1)) (hR : 2 ≤ c * R) :
    (∑ h : Record S V C n with A.accept d j D H b n h,
      A.ord d j h * (A.endFrame d j h).spread (A.endMean d j F h)) ≤
      ((H.card : ℝ) + 1)^R * (P).variance k₀ := by
  rw [← A.acceptedProfile_top d j F D H b n]
  refine Recurrence.accepted_pins (P).μ (P).count (P).W hc hstart hR
    (A.acceptedProfile_mass d j F D H b n) ?_
    (fun h k _ => A.acceptedProfile_nonneg d j F D H b n h k)
    (fun h k _ => A.acceptedProfile_pin d j F D H b n hp hmargin hc hb h k)
  intro h
  simp only [acceptedProfile]
  split
  · exact card_filter_le _ _
  · exact Nat.zero_le _

end Endpoint.History.Frame
