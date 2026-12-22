import Potts.Mixing.Spectral

/-! # The uniform-site heat bath and worst-start total variation

`heatBath L π x y`: choose a site `v` uniformly, then resample the label at
`v` from `π` conditioned on the other labels, among the labels of `L v`.
On the list colorings `Ω = piFinset L` with a positive weight `π`, its
action is `K f = (1/n) Σ_v E[f | X_{-v}]`, an average of orthogonal
projections in `L²(π)`: `K` is self-adjoint, positive semidefinite,
preserves means, and `⟨f, f - K f⟩ = (1/n) Σ_v E Var(f | X_{-v})`.

A single-site variance bound `Var f ≤ D Σ_v E Var(f | X_{-v})` gives
`⟨g, K g⟩ ≤ λ ‖g‖²` with `λ = 1 - 1/(n D)` on centered `g`; positivity and
the Cauchy–Schwarz inequality for the form `⟨·, K ·⟩` upgrade this to
`‖K g‖ ≤ λ ‖g‖`. Reversibility turns the distribution at time `t` into
`K^t` applied to the density of the start, and Cauchy–Schwarz bounds the
total variation by `(1/2) λ^t / √π(x₀)` (normalized `π`).
-/

open Finset

namespace Potts.Loc

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- One step of the uniform-site heat bath with lists `L` and weight `π`. -/
def heatBath (L : V → Finset ℕ) (π : (V → ℕ) → ℝ) (x y : V → ℕ) : ℝ :=
  (Fintype.card V : ℝ)⁻¹ * ∑ v, ∑ c ∈ L v,
    if y = Function.update x v c then
      π (Function.update x v c) / ∑ c' ∈ L v, π (Function.update x v c')
    else 0

/-- `t`-step transition probabilities. -/
def heatPow (L : V → Finset ℕ) (π : (V → ℕ) → ℝ) : ℕ → (V → ℕ) → (V → ℕ) → ℝ
  | 0, x, y => if x = y then 1 else 0
  | t + 1, x, y => ∑ z ∈ Fintype.piFinset L, heatBath L π x z * heatPow L π t z y

/-- Total variation distance on `Ω`. -/
def tvDist (Ω : Finset (V → ℕ)) (ν μ : (V → ℕ) → ℝ) : ℝ :=
  1 / 2 * ∑ y ∈ Ω, |ν y - μ y|

/-- The normalized law of the weight `π` on `Ω`. -/
def normLaw (Ω : Finset (V → ℕ)) (π : (V → ℕ) → ℝ) (x : V → ℕ) : ℝ :=
  π x / ∑ y ∈ Ω, π y

section Kernel

variable {L : V → Finset ℕ} {π : (V → ℕ) → ℝ}

theorem update_mem_piFinset {x : V → ℕ} (hx : x ∈ Fintype.piFinset L) {v : V} {c : ℕ}
    (hc : c ∈ L v) : Function.update x v c ∈ Fintype.piFinset L := by
  refine Fintype.mem_piFinset.2 fun i => ?_
  by_cases hi : i = v
  · subst hi; simpa using hc
  · rw [Function.update_of_ne hi]; exact Fintype.mem_piFinset.1 hx i

theorem filter_agree_eq_image {x : V → ℕ} (hx : x ∈ Fintype.piFinset L) (v : V) :
    (Fintype.piFinset L).filter (fun y => ∀ i ∈ univ.erase v, y i = x i) =
      (L v).image (Function.update x v) := by
  ext y
  simp only [mem_filter, mem_image, mem_erase, mem_univ, and_true, ne_eq]
  constructor
  · rintro ⟨hy, hagree⟩
    refine ⟨y v, Fintype.mem_piFinset.1 hy v, funext fun i => ?_⟩
    by_cases hi : i = v
    · subst hi; simp
    · rw [Function.update_of_ne hi]; exact (hagree i hi).symm
  · rintro ⟨c, hc, rfl⟩
    exact ⟨update_mem_piFinset hx hc, fun i hi => by rw [Function.update_of_ne hi]⟩

theorem condE_eq_update {x : V → ℕ} (hx : x ∈ Fintype.piFinset L) (f : (V → ℕ) → ℝ) (v : V) :
    condE (Fintype.piFinset L) π f (univ.erase v) x =
      (∑ c ∈ L v, π (Function.update x v c) * f (Function.update x v c)) /
        ∑ c ∈ L v, π (Function.update x v c) := by
  unfold condE
  rw [filter_agree_eq_image hx v,
    sum_image (fun a _ b _ h => Function.update_injective x v h),
    sum_image (fun a _ b _ h => Function.update_injective x v h)]

/-- One step of the heat bath acts as the operator `K`. -/
theorem heatBath_apply {x : V → ℕ} (hx : x ∈ Fintype.piFinset L) (u : (V → ℕ) → ℝ) :
    ∑ y ∈ Fintype.piFinset L, heatBath L π x y * u y = Kop (Fintype.piFinset L) π u x := by
  unfold heatBath Kop
  have h1 : ∀ y, ((Fintype.card V : ℝ)⁻¹ * ∑ v, ∑ c ∈ L v,
      (if y = Function.update x v c then
        π (Function.update x v c) / ∑ c' ∈ L v, π (Function.update x v c') else 0)) * u y =
      (Fintype.card V : ℝ)⁻¹ * ∑ v, ∑ c ∈ L v,
        (if y = Function.update x v c then
          (π (Function.update x v c) / ∑ c' ∈ L v, π (Function.update x v c')) *
            u (Function.update x v c) else 0) := by
    intro y
    rw [mul_assoc, sum_mul]
    congr 1
    refine sum_congr rfl fun v _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun c _ => ?_
    split_ifs with h
    · rw [h]
    · rw [zero_mul]
  rw [sum_congr rfl (fun y _ => h1 y), ← mul_sum]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm, condE_eq_update hx, sum_div]
  refine sum_congr rfl fun c hc => ?_
  rw [sum_ite_eq' (Fintype.piFinset L) (Function.update x v c), if_pos (update_mem_piFinset hx hc)]
  ring

/-- The `t`-step kernel acts as `K^t`. -/
theorem heatPow_apply (u : (V → ℕ) → ℝ) (t : ℕ) :
    ∀ x ∈ Fintype.piFinset L,
      ∑ y ∈ Fintype.piFinset L, heatPow L π t x y * u y = (Kop (Fintype.piFinset L) π)^[t] u x := by
  induction t with
  | zero =>
    intro x hx
    simp [heatPow, hx]
  | succ t ih =>
    intro x hx
    simp only [heatPow, sum_mul]
    rw [sum_comm]
    have : ∀ z ∈ Fintype.piFinset L, ∑ y ∈ Fintype.piFinset L,
        heatBath L π x z * heatPow L π t z y * u y =
          heatBath L π x z * (Kop (Fintype.piFinset L) π)^[t] u z := by
      intro z hz
      rw [← ih z hz, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [sum_congr rfl this, heatBath_apply hx, Function.iterate_succ_apply']

end Kernel

/-- Worst-start total variation from a single-site variance bound. -/
theorem heat_tv_le [Nonempty V] {L : V → Finset ℕ} {π : (V → ℕ) → ℝ}
    (hπ : ∀ x ∈ Fintype.piFinset L, 0 < π x) {D : ℝ} (hD : 1 ≤ D)
    (hP : ∀ f : (V → ℕ) → ℝ, cvar (Fintype.piFinset L) π f ∅ ≤
      D * ∑ v, cvar (Fintype.piFinset L) π f (univ.erase v))
    {x₀ : V → ℕ} (hx₀ : x₀ ∈ Fintype.piFinset L) (t : ℕ) :
    tvDist (Fintype.piFinset L) (heatPow L π t x₀) (normLaw (Fintype.piFinset L) π) ≤
      1 / 2 * (1 - 1 / (Fintype.card V * D)) ^ t /
        Real.sqrt (normLaw (Fintype.piFinset L) π x₀) := by
  set Ω := Fintype.piFinset L with hΩ
  have hn : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hπ0 : ∀ x ∈ Ω, 0 ≤ π x := fun x hx => (hπ x hx).le
  have hD0 : 0 < D := lt_of_lt_of_le one_pos hD
  set lam := 1 - 1 / (Fintype.card V * D) with hlam
  have hlam0 : 0 ≤ lam := by
    have : 1 / (Fintype.card V * D) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    rw [hlam]; linarith
  set Z := ∑ y ∈ Ω, π y with hZdef
  have hZ : 0 < Z := lt_of_lt_of_le (hπ x₀ hx₀) (single_le_sum hπ0 hx₀)
  set ν := heatPow L π t x₀ with hν
  set μ := normLaw Ω π with hμ
  set φ : (V → ℕ) → ℝ := fun y => if μ y ≤ ν y then 1 else -1 with hφ
  set m := ∑ y ∈ Ω, μ y * φ y with hmdef
  have hTV : tvDist Ω ν μ = 1 / 2 * ∑ y ∈ Ω, (ν y - μ y) * φ y := by
    unfold tvDist
    congr 1
    refine sum_congr rfl fun y _ => ?_
    simp only [hφ]
    split_ifs with h
    · rw [abs_of_nonneg (by linarith), mul_one]
    · rw [abs_of_neg (by linarith)]; ring
  have hφsq : ∀ y, φ y * φ y = 1 := fun y => by simp only [hφ]; split_ifs <;> norm_num
  have hmZ : m * Z = ∑ y ∈ Ω, π y * φ y := by
    rw [hmdef, sum_mul]
    refine sum_congr rfl fun y _ => ?_
    simp only [hμ, normLaw, ← hZdef]
    field_simp
  set g : (V → ℕ) → ℝ := fun y => φ y + -m * 1 with hg
  have hG : (Kop Ω π)^[t] g x₀ = ∑ y ∈ Ω, (ν y - μ y) * φ y := by
    have h1 := Kop_iterate_lin Ω π φ (fun _ => 1) (-m) t x₀
    rw [Kop_iterate_const hπ 1 t x₀ hx₀] at h1
    rw [hg, h1, ← heatPow_apply φ t x₀ hx₀]
    simp only [sub_mul, sum_sub_distrib]
    rw [← hmdef]
    ring
  have hg0 : ∑ x ∈ Ω, π x * g x = 0 := by
    simp only [hg, mul_add, sum_add_distrib]
    rw [← hmZ, ← sum_mul]
    ring
  have hgg : ip Ω π g g ≤ Z := by
    have e : ip Ω π g g = ∑ y ∈ Ω, π y * (φ y * φ y) - 2 * m * ∑ y ∈ Ω, π y * φ y +
        m ^ 2 * ∑ y ∈ Ω, π y := by
      unfold ip
      simp only [hg, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    rw [e]
    simp only [hφsq, mul_one]
    rw [← hmZ, ← hZdef]
    nlinarith [sq_nonneg m]
  have hquad : ∀ w : (V → ℕ) → ℝ, ∑ x ∈ Ω, π x * w x = 0 →
      ip Ω π w (Kop Ω π w) ≤ lam * ip Ω π w w :=
    fun w hw => Kop_quad_le hπ0 hD0 hP w hw
  have hcon := Kop_iterate_contract hπ0 hquad hg0 t
  set G := (Kop Ω π)^[t] g x₀ with hGdef
  have hpt : π x₀ * G ^ 2 ≤ ip Ω π ((Kop Ω π)^[t] g) ((Kop Ω π)^[t] g) := by
    unfold ip
    have := single_le_sum (f := fun x => π x * (Kop Ω π)^[t] g x * (Kop Ω π)^[t] g x)
      (fun x hx => by
        have := hπ0 x hx
        have : 0 ≤ (Kop Ω π)^[t] g x * (Kop Ω π)^[t] g x := mul_self_nonneg _
        rw [mul_assoc]; positivity) hx₀
    simp only [hGdef, sq]
    linarith [this, show π x₀ * ((Kop Ω π)^[t] g x₀ * (Kop Ω π)^[t] g x₀) =
      π x₀ * (Kop Ω π)^[t] g x₀ * (Kop Ω π)^[t] g x₀ by ring]
  have hμ0 : 0 < μ x₀ := div_pos (hπ x₀ hx₀) hZ
  have hbound : (G * Real.sqrt (μ x₀)) ^ 2 ≤ (lam ^ t) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hμ0.le]
    have h1 : π x₀ * G ^ 2 ≤ (lam ^ 2) ^ t * Z :=
      hpt.trans (hcon.trans (mul_le_mul_of_nonneg_left hgg (by positivity)))
    have h2 : G ^ 2 * μ x₀ = π x₀ * G ^ 2 / Z := by
      simp only [hμ, normLaw]; ring
    rw [h2, div_le_iff₀ hZ, ← pow_mul, mul_comm t 2, pow_mul]
    exact h1
  have habs : G * Real.sqrt (μ x₀) ≤ lam ^ t := by
    have := Real.sqrt_le_sqrt hbound
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (pow_nonneg hlam0 t)] at this
    exact (le_abs_self _).trans this
  have hsq : 0 < Real.sqrt (μ x₀) := Real.sqrt_pos.2 hμ0
  rw [hTV, ← hG]
  have : G ≤ lam ^ t / Real.sqrt (μ x₀) := by rw [le_div_iff₀ hsq]; exact habs
  calc 1 / 2 * G ≤ 1 / 2 * (lam ^ t / Real.sqrt (μ x₀)) :=
        mul_le_mul_of_nonneg_left this (by norm_num)
    _ = _ := by ring

end

end Potts.Loc
