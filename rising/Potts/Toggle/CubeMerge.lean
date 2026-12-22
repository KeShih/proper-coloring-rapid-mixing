import Potts.Toggle.CubeCases

/-! # The merge estimate on abstract cubes

Old cube `K = insert X (insert Y R₀)`, new cube `K' = insert Z R₀` where the
new tree `Z` replaces the pair `X`, `Y` (in state coordinates `Z = X ∪ Y`,
so flipping `Z` is flipping both). The admitted half of the old cube is
`{T, insert X (insert Y T) : T ⊆ R₀}`; the second kind of point is the new
cube point `insert Z T`.

With `a_R, b_R, c_R, d_R` the old coefficients on `R, R ∪ X, R ∪ Y,
R ∪ {X,Y}`, the new ones are `a_R + d_R` on `R` and `b_R + c_R` on `R ∪ Z`.
-/

open Finset

namespace Potts.Toggle

noncomputable section

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

section Merge

variable {R₀ : Finset (Finset V)} {X Y Z : Finset V}

/-- The old coefficients in terms of the four subcube functions. -/
theorem merge_hat_old (hX : X ∉ R₀) (hY : Y ∉ R₀) (hXY : X ≠ Y)
    (g : Finset (Finset V) → ℝ) {R : Finset (Finset V)} (hR : R ⊆ R₀) :
    let A := cubeHat R₀ g R
    let B := cubeHat R₀ (fun T => g (insert Y T)) R
    let C := cubeHat R₀ (fun T => g (insert X T)) R
    let D := cubeHat R₀ (fun T => g (insert X (insert Y T))) R
    cubeHat (insert X (insert Y R₀)) g R = (A + B + C + D) / 4 ∧
    cubeHat (insert X (insert Y R₀)) g (insert X R) = (A + B - C - D) / 4 ∧
    cubeHat (insert X (insert Y R₀)) g (insert Y R) = (A - B + C - D) / 4 ∧
    cubeHat (insert X (insert Y R₀)) g (insert X (insert Y R)) = (A - B - C + D) / 4 := by
  intro A B C D
  have hXYR : X ∉ insert Y R₀ := by
    rw [mem_insert, not_or]; exact ⟨hXY, hX⟩
  have hRY : R ⊆ insert Y R₀ := hR.trans (subset_insert _ _)
  have hYRY : insert Y R ⊆ insert Y R₀ := insert_subset_insert _ hR
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [cubeHat_insert hXYR hRY, cubeHat_insert hY hR, cubeHat_insert hY hR]; ring
  · rw [cubeHat_insert' hXYR hRY, cubeHat_insert hY hR, cubeHat_insert hY hR]; ring
  · rw [cubeHat_insert hXYR hYRY, cubeHat_insert' hY hR, cubeHat_insert' hY hR]; ring
  · rw [cubeHat_insert' hXYR hYRY, cubeHat_insert' hY hR, cubeHat_insert' hY hR]; ring

/-- The new coefficients in terms of the old ones. -/
theorem merge_hat_new (hX : X ∉ R₀) (hY : Y ∉ R₀) (hZ : Z ∉ R₀) (hXY : X ≠ Y)
    (g : Finset (Finset V) → ℝ)
    (hg : ∀ T ∈ R₀.powerset, g (insert Z T) = g (insert X (insert Y T)))
    {R : Finset (Finset V)} (hR : R ⊆ R₀) :
    cubeHat (insert Z R₀) g R = cubeHat (insert X (insert Y R₀)) g R +
        cubeHat (insert X (insert Y R₀)) g (insert X (insert Y R)) ∧
    cubeHat (insert Z R₀) g (insert Z R) = cubeHat (insert X (insert Y R₀)) g (insert X R) +
        cubeHat (insert X (insert Y R₀)) g (insert Y R) := by
  obtain ⟨h1, h2, h3, h4⟩ := merge_hat_old hX hY hXY g hR
  have hc : cubeHat R₀ (fun T => g (insert Z T)) R =
      cubeHat R₀ (fun T => g (insert X (insert Y T))) R := cubeHat_congr hg R
  refine ⟨?_, ?_⟩
  · rw [cubeHat_insert hZ hR, hc, h1, h4]; ring
  · rw [cubeHat_insert' hZ hR, hc, h2, h3]; ring

theorem merge_ineq (hX : X ∉ R₀) (hY : Y ∉ R₀) (hZ : Z ∉ R₀) (hXY : X ≠ Y)
    {w : V → ℝ} (hmZ : mass w Z = mass w X + mass w Y)
    (hpos : ∀ D ∈ insert X (insert Y R₀), 0 < mass w D)
    {u v : V} (huX : u ∈ X) (hvY : v ∈ Y) (huZ : u ∈ Z) (hvZ : v ∈ Z)
    (hu : ∀ D ∈ insert X (insert Y R₀), u ∈ D → D = X)
    (hv : ∀ D ∈ insert X (insert Y R₀), v ∈ D → D = Y)
    (hu' : ∀ D ∈ insert Z R₀, u ∈ D → D = Z) (hv' : ∀ D ∈ insert Z R₀, v ∈ D → D = Z)
    (g : Finset (Finset V) → ℝ)
    (hg : ∀ T ∈ R₀.powerset, g (insert Z T) = g (insert X (insert Y T))) :
    ∑ T ∈ R₀.powerset,
        (2 * (cubeOp (insert X (insert Y R₀)) g w T - cubeOp (insert Z R₀) g w T) ^ 2 +
          2 * (cubeOp (insert X (insert Y R₀)) g w (insert X (insert Y T)) -
            cubeOp (insert Z R₀) g w (insert Z T)) ^ 2) +
      2 ^ R₀.card * 2 * (cubeCur (insert Z R₀) g w u + cubeCur (insert Z R₀) g w v) ≤
    2 ^ R₀.card * 4 * (cubeCur (insert X (insert Y R₀)) g w u +
      cubeCur (insert X (insert Y R₀)) g w v) := by
  set K := insert X (insert Y R₀) with hK
  set K' := insert Z R₀ with hK'
  set h := cubeHat K g with hh
  set h' := cubeHat K' g with hh'
  have hXYR : X ∉ insert Y R₀ := by
    rw [mem_insert, not_or]; exact ⟨hXY, hX⟩
  have hYX : Y ≠ X := fun e => hXY e.symm
  have hXpos : 0 < mass w X := hpos X (mem_insert_self _ _)
  have hYpos : 0 < mass w Y := hpos Y (mem_insert_of_mem (mem_insert_self _ _))
  have hZpos : 0 < mass w Z := by rw [hmZ]; exact add_pos hXpos hYpos
  have hRpos : ∀ R ∈ R₀.powerset, ∀ D ∈ R, 0 < mass w D := fun R hR D hD =>
    hpos D (mem_insert_of_mem (mem_insert_of_mem (mem_powerset.mp hR hD)))
  have hnew1 : ∀ R ∈ R₀.powerset, h' R = h R + h (insert X (insert Y R)) := fun R hR =>
    (merge_hat_new hX hY hZ hXY g hg (mem_powerset.mp hR)).1
  have hnew2 : ∀ R ∈ R₀.powerset, h' (insert Z R) = h (insert X R) + h (insert Y R) :=
    fun R hR => (merge_hat_new hX hY hZ hXY g hg (mem_powerset.mp hR)).2
  -- the two discrepancies
  set δ₀ : Finset (Finset V) → ℝ := fun R =>
    h (insert X (insert Y R)) / mmin w (insert X (insert Y R)) -
      h (insert X (insert Y R)) / mmin w R with hδ₀
  set δ₁ : Finset (Finset V) → ℝ := fun R =>
    h (insert X R) / mmin w (insert X R) - h (insert X R) / mmin w (insert Z R) +
      (h (insert Y R) / mmin w (insert Y R) - h (insert Y R) / mmin w (insert Z R)) with hδ₁
  have hdiff0 : ∀ T ∈ R₀.powerset, cubeOp K g w T - cubeOp K' g w T =
      ∑ R ∈ R₀.powerset, chi R T * (δ₀ R + δ₁ R) := by
    intro T hT
    have hT' := mem_powerset.mp hT
    rw [cubeOp_eq, cubeOp_eq, hK, sum_chi_insert_left hXYR (hT'.trans (subset_insert _ _)),
      sum_chi_insert_left hY hT', hK', sum_chi_insert_left hZ hT', ← sum_sub_distrib]
    refine sum_congr rfl fun R hR => ?_
    rw [← hK, ← hh, ← hK', ← hh', hnew1 R hR, hnew2 R hR, hδ₀, hδ₁]
    ring
  have hdiff1 : ∀ T ∈ R₀.powerset,
      cubeOp K g w (insert X (insert Y T)) - cubeOp K' g w (insert Z T) =
      ∑ R ∈ R₀.powerset, chi R T * (δ₀ R - δ₁ R) := by
    intro T hT
    have hT' := mem_powerset.mp hT
    rw [cubeOp_eq, cubeOp_eq, hK, sum_chi_insert_left' hXYR (insert_subset_insert _ hT'),
      sum_chi_insert_left' hY hT', hK', sum_chi_insert_left' hZ hT', ← sum_sub_distrib]
    refine sum_congr rfl fun R hR => ?_
    rw [← hK, ← hh, ← hK', ← hh', hnew1 R hR, hnew2 R hR, hδ₀, hδ₁]
    ring
  -- the currents
  have hcurZ : ∀ i, i ∈ Z → (∀ D ∈ K', i ∈ D → D = Z) →
      cubeCur K' g w i = ∑ R ∈ R₀.powerset,
        if Wins w (insert Z R) Z then h' (insert Z R) ^ 2 / mass w Z ^ 2 else 0 := by
    intro i hiZ hi
    rw [cubeCur_eq_single hiZ hi, hK', sum_powerset_insert hZ, ← sum_add_distrib]
    refine sum_congr rfl fun R hR => ?_
    have hZR : Z ∉ R := fun e => hZ (mem_powerset.mp hR e)
    simp [hZR, hh', hK']
  have hcurX : cubeCur K g w u = ∑ R ∈ R₀.powerset,
      ((if Wins w (insert X R) X then h (insert X R) ^ 2 / mass w X ^ 2 else 0) +
        (if Wins w (insert X (insert Y R)) X then
          h (insert X (insert Y R)) ^ 2 / mass w X ^ 2 else 0)) := by
    rw [cubeCur_eq_single huX hu, hK, sum_powerset_insert hXYR, ← sum_add_distrib,
      sum_powerset_insert hY, ← sum_add_distrib]
    refine sum_congr rfl fun R hR => ?_
    have hXR : X ∉ R := fun e => hX (mem_powerset.mp hR e)
    have hXYR' : X ∉ insert Y R := by rw [mem_insert, not_or]; exact ⟨hXY, hXR⟩
    simp [hXR, hXYR', hh, hK]
  have hcurY : cubeCur K g w v = ∑ R ∈ R₀.powerset,
      ((if Wins w (insert Y R) Y then h (insert Y R) ^ 2 / mass w Y ^ 2 else 0) +
        (if Wins w (insert X (insert Y R)) Y then
          h (insert X (insert Y R)) ^ 2 / mass w Y ^ 2 else 0)) := by
    rw [cubeCur_eq_single hvY hv, hK, sum_powerset_insert hXYR, ← sum_add_distrib,
      sum_powerset_insert hY, ← sum_add_distrib]
    refine sum_congr rfl fun R hR => ?_
    have hYR : Y ∉ R := fun e => hY (mem_powerset.mp hR e)
    have hYXR : Y ∉ insert X R := by rw [mem_insert, not_or]; exact ⟨hYX, hYR⟩
    simp [hYR, hYXR, hh, hK]
  -- mode by mode
  have hmode : ∀ R ∈ R₀.powerset,
      δ₀ R ^ 2 + δ₁ R ^ 2 +
        (if Wins w (insert Z R) Z then h' (insert Z R) ^ 2 / mass w Z ^ 2 else 0) ≤
      ((if Wins w (insert X R) X then h (insert X R) ^ 2 / mass w X ^ 2 else 0) +
        (if Wins w (insert X (insert Y R)) X then
          h (insert X (insert Y R)) ^ 2 / mass w X ^ 2 else 0)) +
      ((if Wins w (insert Y R) Y then h (insert Y R) ^ 2 / mass w Y ^ 2 else 0) +
        (if Wins w (insert X (insert Y R)) Y then
          h (insert X (insert Y R)) ^ 2 / mass w Y ^ 2 else 0)) := by
    intro R hR
    have hRp := hRpos R hR
    have hρ := inv_mmin_nonneg hRp
    have hXRp : ∀ D ∈ insert X R, 0 < mass w D := by
      intro D hD
      rcases mem_insert.mp hD with rfl | hD
      · exact hXpos
      · exact hRp D hD
    have hYRp : ∀ D ∈ insert Y R, 0 < mass w D := by
      intro D hD
      rcases mem_insert.mp hD with rfl | hD
      · exact hYpos
      · exact hRp D hD
    have iX := inv_mmin_insert hXpos hRp
    have iY := inv_mmin_insert hYpos hRp
    have iZ := inv_mmin_insert hZpos hRp
    have iXY : 1 / mmin w (insert X (insert Y R)) =
        max (1 / mass w X) (max (1 / mass w Y) (1 / mmin w R)) := by
      rw [inv_mmin_insert hXpos hYRp, iY]
    have wX := wins_insert_iff hXpos hRp
    have wY := wins_insert_iff hYpos hRp
    have wZ := wins_insert_iff hZpos hRp
    have wXYX : Wins w (insert X (insert Y R)) X ↔
        max (1 / mass w Y) (1 / mmin w R) ≤ 1 / mass w X := by
      rw [wins_insert_iff hXpos hYRp, iY]
    have wXYY : Wins w (insert X (insert Y R)) Y ↔
        max (1 / mass w X) (1 / mmin w R) ≤ 1 / mass w Y := by
      rw [insert_comm, wins_insert_iff hYpos hXRp, iX]
    have e0 : δ₀ R = h (insert X (insert Y R)) *
        max (1 / mass w X) (max (1 / mass w Y) (1 / mmin w R)) -
        h (insert X (insert Y R)) * (1 / mmin w R) := by
      rw [hδ₀, ← iXY]; ring
    have e1 : δ₁ R = h (insert X R) * max (1 / mass w X) (1 / mmin w R) -
        h (insert X R) * max (1 / (mass w X + mass w Y)) (1 / mmin w R) +
        (h (insert Y R) * max (1 / mass w Y) (1 / mmin w R) -
          h (insert Y R) * max (1 / (mass w X + mass w Y)) (1 / mmin w R)) := by
      rw [hδ₁, ← iX, ← iY, ← hmZ, ← iZ]; ring
    rw [e0, e1, hnew2 R hR, hmZ]
    simp only [wX, wY, wXYX, wXYY]
    rw [hmZ] at wZ
    simp only [wZ]
    have c1 := merge_const_core (mass w X) (mass w Y) (1 / mmin w R)
      (h (insert X (insert Y R))) hXpos hYpos hρ
    have c2 := merge_lin_core (mass w X) (mass w Y) (1 / mmin w R)
      (h (insert X R)) (h (insert Y R)) hXpos hYpos hρ
    linarith
  -- assemble
  have hsum : ∑ T ∈ R₀.powerset,
      (2 * (cubeOp K g w T - cubeOp K' g w T) ^ 2 +
        2 * (cubeOp K g w (insert X (insert Y T)) - cubeOp K' g w (insert Z T)) ^ 2) =
      2 ^ R₀.card * 4 * ∑ R ∈ R₀.powerset, (δ₀ R ^ 2 + δ₁ R ^ 2) := by
    rw [sum_congr rfl fun T hT => by rw [hdiff0 T hT, hdiff1 T hT], sum_add_distrib,
      ← mul_sum, ← mul_sum, parseval, parseval]
    have e : ∑ R ∈ R₀.powerset, (δ₀ R + δ₁ R) ^ 2 + ∑ R ∈ R₀.powerset, (δ₀ R - δ₁ R) ^ 2 =
        2 * ∑ R ∈ R₀.powerset, (δ₀ R ^ 2 + δ₁ R ^ 2) := by
      rw [← sum_add_distrib, mul_sum]
      exact sum_congr rfl fun R _ => by ring
    linear_combination (2 * 2 ^ R₀.card) * e
  rw [hsum, hcurZ u huZ hu', hcurZ v hvZ hv', hcurX, hcurY]
  have hfin := sum_le_sum hmode
  simp only [sum_add_distrib] at hfin ⊢
  have hc : (0 : ℝ) ≤ 2 ^ R₀.card * 4 := by positivity
  linarith [mul_le_mul_of_nonneg_left hfin hc]

end Merge

end

end Potts.Toggle
