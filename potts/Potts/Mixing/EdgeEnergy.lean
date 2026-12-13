import Potts.Mixing.EdgeLocal

/-! # Energy of a sum of edge-local functions in one hard instance

For one hard instance `(H, L)` with lists inside `range q`, positive masses
`w ≥ deg_E` and edge-local functions `φ_e` (`e ∈ E`), the function
`g = Σ_e φ_e` satisfies `⟨g, L_H g⟩ ≤ 2 (q - 1) Σ_e ‖φ_e‖²` in counting
measure on the proper colorings (MIXING.md, lines 26–33). On each `(a,b)`
cube the mode bound `mode_bound` leaves `Σ_e Σ_S φ̂_e(S)²` over the edges
touching an active tree; Parseval turns it into a cube average of `φ_e²`
and double counting over cubes into a sum over states, where at most
`2 (q - 1)` pairs touch a given edge.
-/

open Finset ColoringFiveQuarters

namespace Potts

namespace EdgeProj

noncomputable section

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
  {H : SimpleGraph V} [DecidableRel H.Adj] {L : V → Finset ℕ}

/-- Parseval for a single function on the cube through `x`. -/
theorem sum_hat_sq (φ : (V → ℕ) → ℝ) (x : V → ℕ) (a b : ℕ) :
    ∑ S ∈ (trees H L x a b).powerset, hat H L φ x a b S ^ 2 =
      (∑ T ∈ (trees H L x a b).powerset, φ (flip x a b T) ^ 2) /
        2 ^ (trees H L x a b).card := by
  have h := cube_parseval (H := H) (L := L) (x := x) (a := a) (b := b) φ φ
  rw [eq_div_iff (by positivity)]
  simp only [sq]
  rw [h]
  ring

/-- Double counting over cubes for a quantity supported on touching pairs. -/
theorem sum_touch_cube {a b : ℕ} (hab : a ≠ b) (U : Finset V) (φ : (V → ℕ) → ℝ) :
    ∑ x ∈ Ω H L, (if Touches H L x a b U then
        (∑ T ∈ (trees H L x a b).powerset, φ (flip x a b T) ^ 2) / 2 ^ (trees H L x a b).card
      else 0) =
      ∑ x ∈ Ω H L, if Touches H L x a b U then φ x ^ 2 else 0 := by
  refine Eq.trans ?_ (sum_cube (H := H) (L := L) hab
    (fun y => if Touches H L y a b U then φ y ^ 2 else 0)).symm
  apply sum_congr rfl
  intro x _
  have : ∀ T ∈ (trees H L x a b).powerset,
      (if Touches H L (flip x a b T) a b U then φ (flip x a b T) ^ 2 else 0) =
        if Touches H L x a b U then φ (flip x a b T) ^ 2 else 0 := by
    intro T hT
    rw [if_congr (touches_flip (mem_powerset.mp hT) U) rfl rfl]
  rw [sum_congr rfl this]
  split_ifs <;> simp

/-- The energy of one pair `(a,b)`. -/
theorem pair_energy_le (E : Finset (Sym2 V)) {w : V → ℝ} (hw : ∀ i, 0 < w i)
    (hwd : ∀ i, (edgeDeg E i : ℝ) ≤ w i) (φ : Sym2 V → (V → ℕ) → ℝ)
    (hφ : ∀ e ∈ E, LocalTo (ends e) (φ e)) {a b : ℕ} (hab : a ≠ b) :
    ∑ x ∈ Ω H L, ∑ S ∈ (trees H L x a b).powerset,
        hat H L (fun y => ∑ e ∈ E, φ e y) x a b S *
          hat H L (fun y => ∑ e ∈ E, φ e y) x a b S / mmin w S ≤
      ∑ e ∈ E, ∑ x ∈ Ω H L, if Touches H L x a b (ends e) then φ e x ^ 2 else 0 := by
  calc _ ≤ ∑ x ∈ Ω H L, ∑ S ∈ (trees H L x a b).powerset, ∑ e ∈ E,
          (if Touches H L x a b (ends e) then hat H L (φ e) x a b S ^ 2 else 0) := by
        apply sum_le_sum
        intro x _
        apply sum_le_sum
        intro S hS
        rw [← sq]
        exact mode_bound E hw hwd φ hφ (mem_powerset.mp hS)
    _ = ∑ x ∈ Ω H L, ∑ e ∈ E, (if Touches H L x a b (ends e) then
          (∑ T ∈ (trees H L x a b).powerset, φ e (flip x a b T) ^ 2) /
            2 ^ (trees H L x a b).card
          else 0) := by
        apply sum_congr rfl
        intro x _
        rw [sum_comm]
        apply sum_congr rfl
        intro e _
        split_ifs
        · exact sum_hat_sq (φ e) x a b
        · simp
    _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro e _
        exact sum_touch_cube hab (ends e) (φ e)

/-- `⟨g, L_H g⟩ ≤ 2 (q - 1) Σ_e ‖φ_e‖²` for `g = Σ_e φ_e` with edge-local
summands, in counting measure on the proper colorings of `(H, L)`. -/
theorem energy_edge_le {q : ℕ} (hq : 1 ≤ q) (hL : ∀ v, L v ⊆ range q)
    (E : Finset (Sym2 V)) {w : V → ℝ} (hw : ∀ i, 0 < w i)
    (hwd : ∀ i, (edgeDeg E i : ℝ) ≤ w i) (φ : Sym2 V → (V → ℕ) → ℝ)
    (hφ : ∀ e ∈ E, LocalTo (ends e) (φ e)) :
    ∑ x ∈ Ω H L, (∑ e ∈ E, φ e x) * gen H L w (fun y => ∑ e ∈ E, φ e y) x ≤
      2 * ((q : ℝ) - 1) * ∑ e ∈ E, ∑ x ∈ Ω H L, φ e x ^ 2 := by
  have h1 : ∑ x ∈ Ω H L, (∑ e ∈ E, φ e x) * gen H L w (fun y => ∑ e ∈ E, φ e y) x =
      ∑ p ∈ pairs L, ∑ x ∈ Ω H L, ∑ S ∈ (trees H L x p.1 p.2).powerset,
        hat H L (fun y => ∑ e ∈ E, φ e y) x p.1 p.2 S *
          hat H L (fun y => ∑ e ∈ E, φ e y) x p.1 p.2 S / mmin w S := by
    simp only [gen, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro p hp
    exact energy_pair H L w (fun y => ∑ e ∈ E, φ e y) (fun y => ∑ e ∈ E, φ e y)
      (ne_of_lt (mem_filter.mp hp).2)
  have hcount : ∀ e x, ∑ p ∈ pairs L,
      (if Touches H L x p.1 p.2 (ends e) then φ e x ^ 2 else 0) ≤
        2 * ((q : ℝ) - 1) * φ e x ^ 2 := by
    intro e x
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have hc := card_touches_le (H := H) hL x e
    have h2 : ((2 * (q - 1) : ℕ) : ℝ) = 2 * ((q : ℝ) - 1) := by
      push_cast [Nat.cast_sub hq]
      ring
    rw [← h2]
    exact_mod_cast hc
  rw [h1]
  calc _ ≤ ∑ p ∈ pairs L, ∑ e ∈ E, ∑ x ∈ Ω H L,
          (if Touches H L x p.1 p.2 (ends e) then φ e x ^ 2 else 0) :=
        sum_le_sum fun p hp => pair_energy_le E hw hwd φ hφ (ne_of_lt (mem_filter.mp hp).2)
    _ = ∑ e ∈ E, ∑ x ∈ Ω H L, ∑ p ∈ pairs L,
          (if Touches H L x p.1 p.2 (ends e) then φ e x ^ 2 else 0) := by
        rw [sum_comm]
        apply sum_congr rfl
        intro e _
        rw [sum_comm]
    _ ≤ ∑ e ∈ E, ∑ x ∈ Ω H L, 2 * ((q : ℝ) - 1) * φ e x ^ 2 :=
        sum_le_sum fun e _ => sum_le_sum fun x _ => hcount e x
    _ = _ := by simp_rw [mul_sum]

end

end EdgeProj

end Potts
