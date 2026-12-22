import Potts.Mixing.EdgeLocal

/-! # Conditional expectations given edge labels, and the duality step

For a weight `π` positive on a finite set of states `X`, the conditional
expectation `condE X π f U` depends only on the labels on `U`, and it is
the orthogonal projection of `f` onto such functions: for every `φ` local
to `U`, `Σ π φ · condE f U = Σ π φ f` (tower property). The duality step
(MIXING.md, lines 26–33) turns a bound `‖Σ_e r_e‖² ≤ K Σ_e ‖r_e‖²` for
projections `r_e` of `u` into `Σ_e ‖r_e‖² ≤ K ‖u‖²`.
-/

open Finset ColoringFiveQuarters

namespace Potts

namespace EdgeProj

noncomputable section

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Variance as a normalized weighted sum of squared deviations. -/
theorem wVar_eq (X : Finset (V → ℕ)) (π f : (V → ℕ) → ℝ) :
    wVar X π f = (∑ x ∈ X, π x * (f x - wE X π f) ^ 2) / ∑ x ∈ X, π x := rfl

/-- On at most one state every variance vanishes. -/
theorem wVar_eq_zero_of_card_le_one {X : Finset (V → ℕ)} (hX : X.card ≤ 1)
    (π f : (V → ℕ) → ℝ) : wVar X π f = 0 := by
  rcases X.eq_empty_or_nonempty with rfl | ⟨x0, hx0⟩
  · simp [wVar, wE]
  · have hX0 : X = {x0} := (card_le_one_iff_subset_singleton.mp hX).elim fun y hy =>
      eq_singleton_iff_unique_mem.mpr ⟨hx0, fun z hz => by
        have h1 := mem_singleton.mp (hy hz)
        have h2 := mem_singleton.mp (hy hx0)
        rw [h1, h2]⟩
    subst hX0
    simp only [wVar, wE, sum_singleton]
    by_cases h : π x0 = 0
    · simp [h]
    · rw [mul_div_cancel_left₀ _ h]
      simp [mul_div_cancel_left₀ _ h]

/-- The conditional expectation given `U` is local to `U`. -/
theorem condE_local (X : Finset (V → ℕ)) (π f : (V → ℕ) → ℝ) (U : Finset V) :
    LocalTo U (condE X π f U) := by
  intro y z hyz
  have h : X.filter (fun y' => ∀ i ∈ U, y' i = y i) =
      X.filter (fun y' => ∀ i ∈ U, y' i = z i) :=
    filter_congr fun y' _ => forall₂_congr fun i hi => by rw [hyz i hi]
  unfold condE
  rw [h]

/-- Tower property against a function local to `U`. -/
theorem sum_mul_condE {X : Finset (V → ℕ)} {π : (V → ℕ) → ℝ} (hπ : ∀ x ∈ X, 0 < π x)
    {U : Finset V} {φ : (V → ℕ) → ℝ} (hφ : LocalTo U φ) (f : (V → ℕ) → ℝ) :
    ∑ x ∈ X, π x * φ x * condE X π f U x = ∑ x ∈ X, π x * φ x * f x := by
  let D : (V → ℕ) → ℝ := fun x => ∑ y ∈ X.filter (fun y => ∀ i ∈ U, y i = x i), π y
  have hD : ∀ x ∈ X, 0 < D x := fun x hx =>
    sum_pos' (fun y hy => (hπ y (mem_filter.mp hy).1).le)
      ⟨x, mem_filter.mpr ⟨hx, fun _ _ => rfl⟩, hπ x hx⟩
  have hDeq : ∀ x y, (∀ i ∈ U, x i = y i) → D x = D y := by
    intro x y hxy
    show ∑ z ∈ X.filter _, π z = ∑ z ∈ X.filter _, π z
    rw [filter_congr (fun z _ => forall₂_congr fun i hi => by rw [hxy i hi])]
  calc ∑ x ∈ X, π x * φ x * condE X π f U x
      = ∑ x ∈ X, ∑ y ∈ X, if (∀ i ∈ U, y i = x i) then
          π y * f y * (π x * φ x / D x) else 0 := by
        refine sum_congr rfl fun x _ => ?_
        rw [← sum_filter, ← sum_mul]
        simp only [condE, D]
        ring
    _ = ∑ y ∈ X, ∑ x ∈ X, if (∀ i ∈ U, y i = x i) then
          π y * f y * (π x * φ x / D x) else 0 := sum_comm
    _ = ∑ y ∈ X, π y * φ y * f y := by
        refine sum_congr rfl fun y hy => ?_
        have h : ∀ x ∈ X, (if (∀ i ∈ U, y i = x i) then
            π y * f y * (π x * φ x / D x) else 0) =
              if (∀ i ∈ U, x i = y i) then π x * (π y * f y * φ y / D y) else 0 := by
          intro x _
          by_cases hxy : ∀ i ∈ U, x i = y i
          · have hyx : ∀ i ∈ U, y i = x i := fun i hi => (hxy i hi).symm
            rw [if_pos hyx, if_pos hxy, hφ x y hxy, hDeq x y hxy]
            ring
          · have hyx : ¬ ∀ i ∈ U, y i = x i := fun h => hxy fun i hi => (h i hi).symm
            rw [if_neg hyx, if_neg hxy]
        rw [sum_congr rfl h, ← sum_filter, ← sum_mul]
        change D y * _ = _
        field_simp [(hD y hy).ne']

/-- The duality step: if `Σ_e r_e` has weighted squared norm at most `K`
times `Σ_e ‖r_e‖²` and each `r_e` satisfies `⟨r_e, u⟩ = ‖r_e‖²`, then
`Σ_e ‖r_e‖² ≤ K ‖u‖²`. -/
theorem duality_bound {ι : Type*} {X : Finset (V → ℕ)} {π : (V → ℕ) → ℝ}
    (hπ : ∀ x ∈ X, 0 ≤ π x) (E : Finset ι) (r : ι → (V → ℕ) → ℝ) (u : (V → ℕ) → ℝ)
    {K : ℝ} (hK : 0 ≤ K)
    (horth : ∀ e ∈ E, ∑ x ∈ X, π x * r e x * u x = ∑ x ∈ X, π x * r e x ^ 2)
    (hgap : ∑ x ∈ X, π x * (∑ e ∈ E, r e x) ^ 2 ≤
      K * ∑ e ∈ E, ∑ x ∈ X, π x * r e x ^ 2) :
    ∑ e ∈ E, ∑ x ∈ X, π x * r e x ^ 2 ≤ K * ∑ x ∈ X, π x * u x ^ 2 := by
  have hP0 : 0 ≤ ∑ e ∈ E, ∑ x ∈ X, π x * r e x ^ 2 :=
    sum_nonneg fun e _ => sum_nonneg fun x hx => mul_nonneg (hπ x hx) (sq_nonneg _)
  have hQ0 : 0 ≤ ∑ x ∈ X, π x * u x ^ 2 :=
    sum_nonneg fun x hx => mul_nonneg (hπ x hx) (sq_nonneg _)
  have hPeq : ∑ e ∈ E, ∑ x ∈ X, π x * r e x ^ 2 =
      ∑ x ∈ X, π x * (∑ e ∈ E, r e x) * u x := by
    rw [← sum_congr rfl horth, sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum, sum_mul]
  have hCS : (∑ e ∈ E, ∑ x ∈ X, π x * r e x ^ 2) ^ 2 ≤
      (∑ x ∈ X, π x * (∑ e ∈ E, r e x) ^ 2) * ∑ x ∈ X, π x * u x ^ 2 := by
    rw [hPeq]
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul
    · intro x hx
      exact mul_nonneg (hπ x hx) (sq_nonneg _)
    · intro x hx
      exact mul_nonneg (hπ x hx) (sq_nonneg _)
    · intro x _
      apply le_of_eq
      ring
  set P := ∑ e ∈ E, ∑ x ∈ X, π x * r e x ^ 2
  set Q := ∑ x ∈ X, π x * u x ^ 2
  have h3 : P * P ≤ P * (K * Q) := by
    have := mul_le_mul_of_nonneg_right hgap hQ0
    nlinarith
  rcases hP0.eq_or_lt with h0 | hpos
  · rw [← h0]
    exact mul_nonneg hK hQ0
  · exact le_of_mul_le_mul_left h3 hpos

/-- Abstract form of the edge projection estimate: if every centered sum of
edge-local functions satisfies `‖Σ_e φ_e‖² ≤ K Σ_e ‖φ_e‖²` (weighted by
`μ`), then `Σ_e Var(E[f | X_e]) ≤ K Var f`. -/
theorem edge_sum_var_le {X : Finset (V → ℕ)} {μ : (V → ℕ) → ℝ} (hμ : ∀ x ∈ X, 0 < μ x)
    (hX : X.Nonempty) (E : Finset (Sym2 V)) (f : (V → ℕ) → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hgap : ∀ φ : Sym2 V → (V → ℕ) → ℝ, (∀ e ∈ E, LocalTo (ends e) (φ e)) →
      ∑ x ∈ X, μ x * (∑ e ∈ E, φ e x) = 0 →
      ∑ x ∈ X, μ x * (∑ e ∈ E, φ e x) ^ 2 ≤ K * ∑ e ∈ E, ∑ x ∈ X, μ x * φ e x ^ 2) :
    ∑ e ∈ E, wVar X μ (condE X μ f (ends e)) ≤ K * wVar X μ f := by
  have hZ : 0 < ∑ x ∈ X, μ x := sum_pos hμ hX
  have hμnn : ∀ x ∈ X, 0 ≤ μ x := fun x hx => (hμ x hx).le
  obtain ⟨m, hm⟩ : ∃ m, wE X μ f = m := ⟨_, rfl⟩
  have hmZ : m * ∑ x ∈ X, μ x = ∑ x ∈ X, μ x * f x := by
    rw [← hm, wE, div_mul_cancel₀ _ hZ.ne']
  have hmean : ∀ e, ∑ x ∈ X, μ x * condE X μ f (ends e) x = ∑ x ∈ X, μ x * f x := by
    intro e
    have := sum_mul_condE hμ (φ := fun _ => (1 : ℝ)) (U := ends e) (fun _ _ _ => rfl) f
    simpa using this
  have hproj : ∀ e, ∑ x ∈ X, μ x * condE X μ f (ends e) x * condE X μ f (ends e) x =
      ∑ x ∈ X, μ x * condE X μ f (ends e) x * f x :=
    fun e => sum_mul_condE hμ (condE_local X μ f (ends e)) f
  obtain ⟨r, hr⟩ : ∃ r : Sym2 V → (V → ℕ) → ℝ,
      ∀ e x, r e x = condE X μ f (ends e) x - m := ⟨_, fun _ _ => rfl⟩
  have hr_loc : ∀ e ∈ E, LocalTo (ends e) (r e) := by
    intro e _ y z hyz
    rw [hr, hr, condE_local X μ f (ends e) y z hyz]
  have horth : ∀ e ∈ E, ∑ x ∈ X, μ x * r e x * (f x - m) = ∑ x ∈ X, μ x * r e x ^ 2 := by
    intro e _
    have h1 : ∀ x, μ x * r e x * (f x - m) = μ x * condE X μ f (ends e) x * f x -
        m * (μ x * condE X μ f (ends e) x) - m * (μ x * f x) + m ^ 2 * μ x := by
      intro x
      rw [hr]
      ring
    have h2 : ∀ x, μ x * r e x ^ 2 = μ x * condE X μ f (ends e) x * condE X μ f (ends e) x -
        2 * m * (μ x * condE X μ f (ends e) x) + m ^ 2 * μ x := by
      intro x
      rw [hr]
      ring
    simp only [h1, h2, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    rw [hproj e, hmean e]
    ring
  have hmean_r : ∑ x ∈ X, μ x * (∑ e ∈ E, r e x) = 0 := by
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro e _
    have h : ∀ x, μ x * r e x = μ x * condE X μ f (ends e) x - m * μ x := by
      intro x
      rw [hr]
      ring
    simp only [h, sum_sub_distrib, ← mul_sum]
    rw [hmean e, hmZ, sub_self]
  have hdual := duality_bound hμnn E r (fun x => f x - m) hK horth (hgap r hr_loc hmean_r)
  have hlhs : ∀ e, wVar X μ (condE X μ f (ends e)) =
      (∑ x ∈ X, μ x * r e x ^ 2) / ∑ x ∈ X, μ x := by
    intro e
    have hwE : wE X μ (condE X μ f (ends e)) = m := by
      rw [← hm, wE, wE, hmean e]
    rw [wVar_eq, hwE]
    simp only [hr]
  rw [sum_congr rfl fun e _ => hlhs e, ← sum_div, wVar_eq, hm, mul_div_assoc']
  exact div_le_div_of_nonneg_right hdual hZ.le

end

end EdgeProj

end Potts
