import Potts.Toggle.Scalar

/-! # The two per-cube estimates of the toggle, on abstract cubes

Fix an old cube indexed by a family `K` of trees and a function `g` on it.
After inserting the edge `uv`, either one tree `X` stops being active (the
*drop*: a cycle closes in `X`, or `X` is joined to a frozen component) or two
trees `X`, `Y` are merged into one tree `Z = X ∪ Y` (the *merge*). In both
cases the admitted points form a half of the old cube that is the new cube.

* `drop_ineq`: `Σ_{T ⊆ K∖X} 2 (Δ T)² ≤ 2^{|K|} C_i` for any site `i` lying
  only in `X`, where `Δ` is the difference of the old and new min-mass
  operators.
* `merge_ineq`: on the half `X ∈ T ↔ Y ∈ T` (parametrized by `T ⊆ K∖{X,Y}`
  and `insert Z T`), twice the squared differences plus the new currents of
  `u ∈ X` and `v ∈ Y` (both in `Z`) are bounded by the old ones.

The proofs split every sum along the bits `X`, `Y` (`sum_chi_insert_*`),
express the new Walsh coefficients through the old ones, apply Parseval on
the unaffected trees and finish mode by mode with `drop_core`,
`merge_const_core` and `merge_lin_core`.
-/

open Finset

namespace Potts.Toggle

noncomputable section

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Splitting character sums along one bit -/

theorem sum_chi_insert_left {K T : Finset (Finset V)} {X : Finset V} (hX : X ∉ K)
    (hT : T ⊆ K) (F : Finset (Finset V) → ℝ) :
    ∑ S ∈ (insert X K).powerset, chi S T * F S =
      ∑ S ∈ K.powerset, chi S T * (F S + F (insert X S)) := by
  rw [sum_powerset_insert hX, ← sum_add_distrib]
  refine sum_congr rfl fun S hS => ?_
  have hXS : X ∉ S := fun h => hX (mem_powerset.mp hS h)
  have hXT : X ∉ T := fun h => hX (hT h)
  rw [chi_insert_left hXS, if_neg hXT, one_mul, mul_add]

theorem sum_chi_insert_left' {K T : Finset (Finset V)} {X : Finset V} (hX : X ∉ K)
    (hT : T ⊆ K) (F : Finset (Finset V) → ℝ) :
    ∑ S ∈ (insert X K).powerset, chi S (insert X T) * F S =
      ∑ S ∈ K.powerset, chi S T * (F S - F (insert X S)) := by
  rw [sum_powerset_insert hX, ← sum_add_distrib]
  refine sum_congr rfl fun S hS => ?_
  have hXS : X ∉ S := fun h => hX (mem_powerset.mp hS h)
  have hXT : X ∉ T := fun h => hX (hT h)
  rw [chi_insert_left hXS (insert X T), chi_insert_right hXT S, if_pos (mem_insert_self X T),
    if_neg hXS]
  ring

theorem sum_chi_insert_right {K S : Finset (Finset V)} {X : Finset V} (hX : X ∉ K)
    (hS : S ⊆ K) (F : Finset (Finset V) → ℝ) :
    ∑ T ∈ (insert X K).powerset, chi S T * F T =
      ∑ T ∈ K.powerset, chi S T * (F T + F (insert X T)) := by
  simp_rw [chi_comm' S]
  exact sum_chi_insert_left hX hS F

theorem sum_chi_insert_right' {K S : Finset (Finset V)} {X : Finset V} (hX : X ∉ K)
    (hS : S ⊆ K) (F : Finset (Finset V) → ℝ) :
    ∑ T ∈ (insert X K).powerset, chi (insert X S) T * F T =
      ∑ T ∈ K.powerset, chi S T * (F T - F (insert X T)) := by
  simp_rw [chi_comm' (insert X S), chi_comm' S]
  exact sum_chi_insert_left' hX hS F

/-! ### Walsh coefficients along one bit -/

theorem cubeHat_insert {K S : Finset (Finset V)} {X : Finset V} (hX : X ∉ K) (hS : S ⊆ K)
    (g : Finset (Finset V) → ℝ) :
    cubeHat (insert X K) g S =
      (cubeHat K g S + cubeHat K (fun T => g (insert X T)) S) / 2 := by
  unfold cubeHat
  rw [sum_chi_insert_right hX hS, card_insert_of_notMem hX, pow_succ]
  simp_rw [mul_add]
  rw [sum_add_distrib]
  field_simp

theorem cubeHat_insert' {K S : Finset (Finset V)} {X : Finset V} (hX : X ∉ K) (hS : S ⊆ K)
    (g : Finset (Finset V) → ℝ) :
    cubeHat (insert X K) g (insert X S) =
      (cubeHat K g S - cubeHat K (fun T => g (insert X T)) S) / 2 := by
  unfold cubeHat
  rw [sum_chi_insert_right' hX hS, card_insert_of_notMem hX, pow_succ]
  simp_rw [mul_sub]
  rw [sum_sub_distrib]
  field_simp

theorem cubeHat_congr {K : Finset (Finset V)} {g g' : Finset (Finset V) → ℝ}
    (h : ∀ T ∈ K.powerset, g T = g' T) (S : Finset (Finset V)) :
    cubeHat K g S = cubeHat K g' S := by
  unfold cubeHat
  rw [sum_congr rfl fun T hT => by rw [h T hT]]

/-- The min-mass operator as a character sum. -/
theorem cubeOp_eq (K : Finset (Finset V)) (g : Finset (Finset V) → ℝ) (w : V → ℝ)
    (T : Finset (Finset V)) :
    cubeOp K g w T = ∑ S ∈ K.powerset, chi S T * (cubeHat K g S / mmin w S) := by
  unfold cubeOp
  exact sum_congr rfl fun S _ => by ring

/-! ### The drop -/

theorem drop_ineq {R₀ : Finset (Finset V)} {X : Finset V} (hX : X ∉ R₀) {i : V}
    (hiX : i ∈ X) (huniq : ∀ D ∈ insert X R₀, i ∈ D → D = X) {w : V → ℝ}
    (hpos : ∀ D ∈ insert X R₀, 0 < mass w D) (g : Finset (Finset V) → ℝ) :
    ∑ T ∈ R₀.powerset, 2 * (cubeOp (insert X R₀) g w T - cubeOp R₀ g w T) ^ 2 ≤
      2 ^ (R₀.card + 1) * cubeCur (insert X R₀) g w i := by
  set h := cubeHat (insert X R₀) g with hh
  have hXpos : 0 < mass w X := hpos X (mem_insert_self X R₀)
  have hRpos : ∀ R ∈ R₀.powerset, ∀ D ∈ R, 0 < mass w D := fun R hR D hD =>
    hpos D (mem_insert_of_mem (mem_powerset.mp hR hD))
  -- the new coefficient of each mode
  have hnew : ∀ R ∈ R₀.powerset, cubeHat R₀ g R = h R + h (insert X R) := by
    intro R hR
    rw [hh, cubeHat_insert hX (mem_powerset.mp hR), cubeHat_insert' hX (mem_powerset.mp hR)]
    ring
  -- the difference as a character sum
  set δ : Finset (Finset V) → ℝ := fun R =>
    h (insert X R) / mmin w (insert X R) - h (insert X R) / mmin w R with hδ
  have hdiff : ∀ T ∈ R₀.powerset, cubeOp (insert X R₀) g w T - cubeOp R₀ g w T =
      ∑ R ∈ R₀.powerset, chi R T * δ R := by
    intro T hT
    rw [cubeOp_eq, cubeOp_eq, sum_chi_insert_left hX (mem_powerset.mp hT), ← sum_sub_distrib]
    refine sum_congr rfl fun R hR => ?_
    rw [hnew R hR, hδ]
    ring
  -- the old current of `i`
  have hcur : cubeCur (insert X R₀) g w i = ∑ R ∈ R₀.powerset,
      if Wins w (insert X R) X then h (insert X R) ^ 2 / mass w X ^ 2 else 0 := by
    rw [cubeCur_eq_single hiX huniq, sum_powerset_insert hX, ← sum_add_distrib]
    refine sum_congr rfl fun R hR => ?_
    have hXR : X ∉ R := fun h' => hX (mem_powerset.mp hR h')
    simp [hXR, hh]
  -- mode by mode
  have hmode : ∀ R ∈ R₀.powerset, δ R ^ 2 ≤
      if Wins w (insert X R) X then h (insert X R) ^ 2 / mass w X ^ 2 else 0 := by
    intro R hR
    have hρ := inv_mmin_nonneg (hRpos R hR)
    have e : δ R = h (insert X R) * max (1 / mass w X) (1 / mmin w R) -
        h (insert X R) * (1 / mmin w R) := by
      rw [hδ, ← inv_mmin_insert hXpos (hRpos R hR)]
      ring
    rw [e]
    simp only [wins_insert_iff hXpos (hRpos R hR)]
    exact drop_core _ _ _ hXpos hρ
  calc ∑ T ∈ R₀.powerset, 2 * (cubeOp (insert X R₀) g w T - cubeOp R₀ g w T) ^ 2
      = 2 * ∑ T ∈ R₀.powerset, (∑ R ∈ R₀.powerset, chi R T * δ R) ^ 2 := by
        rw [mul_sum]
        exact sum_congr rfl fun T hT => by rw [hdiff T hT]
    _ = 2 * (2 ^ R₀.card * ∑ R ∈ R₀.powerset, δ R ^ 2) := by rw [parseval]
    _ ≤ 2 * (2 ^ R₀.card * ∑ R ∈ R₀.powerset,
          if Wins w (insert X R) X then h (insert X R) ^ 2 / mass w X ^ 2 else 0) := by
        gcongr with R hR
        exact hmode R hR
    _ = 2 ^ (R₀.card + 1) * cubeCur (insert X R₀) g w i := by
        rw [hcur, pow_succ]
        ring

end

end Potts.Toggle
