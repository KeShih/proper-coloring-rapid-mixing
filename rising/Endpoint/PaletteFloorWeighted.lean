import Endpoint.PaletteFloorHigh
import Endpoint.PaletteWeightsPhi

/-! # The high-palette contribution under the original coloring law -/

open Finset ColoringFiveQuarters Endpoint.Link

namespace Endpoint.PaletteFloor

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
  (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset C) (Y : Finset V)

noncomputable section

def highMass (b χ : ℝ) (m : (V → C) → ℝ) (s : V → C) : ℝ :=
  m s * ((outgoing G Y (high G P Y b χ s) : ℝ) / P.card)

/-- The test need not be normalized or centered. -/
theorem high_test {d : ℕ} (hd : Near G P Y d)
    {b χ M : ℝ} (hb : 0 < b) (hχ : 0 ≤ χ) (hM : 0 ≤ M)
    (hedge : (boundary G Y : ℝ) ≤ M * χ * P.card ^ 2)
    {m : (V → C) → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hm : ∀ x ∈ Ω G (fun _ => P), 0 ≤ m x ∧ m x ≤ 1)
    (htilt : ∀ a ∈ Ω G (fun _ => P), ∀ z ∈ Ω G (fun _ => P),
      (univ.filter fun i => a i ≠ z i).card ≤ 2 → m a ≤ R * m z)
    (f : (V → C) → ℝ) :
    finE (Ω G (fun _ => P)) (fun x => f x ^ 2 * highMass G P Y b χ m x) ≤
      (1 + 8 * M / b + 4 * (40 + 4*R)) *
        finE (Ω G (fun _ => P)) (fun x => f x ^ 2 * (m x * islandMean G P Y x)) +
      (2 + 4*(40 + 4*R)) * (4 * P.card) * blockVar G P Y f := by
  have hq := hd.large
  have hs := hd.small
  have hl := hd.lower
  have hu := hd.upper
  have h := original_missing_test G P Y (by omega) hd.spare (by omega) (by omega)
    (fun i => by have := hd.degree i; omega) hR hm htilt f
  let Q := Ω G (fun _ => P)
  let A := fun x => f x ^ 2 * (m x * islandMean G P Y x)
  let H := fun x => f x ^ 2 * (m x * ((orderedMissing (G.induce (Y : Set V)) : ℝ) / P.card))
  have hh : finE Q H ≤ 4 * (40 + 4*R) * finE Q A +
      (2 + 4*(40 + 4*R)) * (4 * P.card) * blockVar G P Y f := by
    simpa only [Q, H, A, islandMean, blockVar, Nat.cast_sum] using h
  have bound (x : V → C) (hx : x ∈ Q) :
      f x ^ 2 * highMass G P Y b χ m x ≤ (1 + 8 * M / b) * A x + H x := by
    have hh' := high_outgoing G P Y hd.spare (by omega) (by omega) hb hχ hM hedge x
    have hmul := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hh' (Nat.cast_nonneg P.card))
      (mul_nonneg (sq_nonneg (f x)) (hm x hx).1)
    unfold highMass A H islandMean
    simp only [availableSum, Nat.cast_sum] at hmul
    rw [← mul_assoc]
    exact hmul.trans_eq (by ring)
  have hlaw := finE_mono Q bound
  rw [finE_add, finE_smul] at hlaw
  refine hlaw.trans ?_
  rw [add_mul (1 + _)]
  exact (add_le_add_right hh _).trans_eq (by ring)

end
end Endpoint.PaletteFloor
