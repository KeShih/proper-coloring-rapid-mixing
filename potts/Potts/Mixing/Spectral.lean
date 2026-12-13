import Potts.Mixing.CondVar

/-! # The heat-bath operator as an average of orthogonal projections

For a nonnegative weight `π` on `Ω` let `⟨u, w⟩ = Σ_{x ∈ Ω} π x u x w x` and
`K u = (1/n) Σ_v E[u | X_{-v}]`. Each `E[· | X_{-v}]` is an orthogonal
projection for `⟨·, ·⟩` (tower property), so `K` is self-adjoint and
positive semidefinite, preserves means, and
`⟨u, u⟩ - ⟨u, K u⟩ = (1/n) Σ_v E Var(u | X_{-v})` (unnormalized).

From a single-site variance bound with constant `D`, centered `u` satisfy
`⟨u, K u⟩ ≤ λ ⟨u, u⟩` with `λ = 1 - 1/(n D)`. The Cauchy–Schwarz inequality
for the positive form `⟨·, K ·⟩` then gives `‖K u‖² ≤ λ² ‖u‖²`.
-/

open Finset

namespace Potts.Loc

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Weighted inner product. -/
def ip (Ω : Finset (V → ℕ)) (π u w : (V → ℕ) → ℝ) : ℝ := ∑ x ∈ Ω, π x * u x * w x

/-- The heat-bath operator `K u = (1/n) Σ_v E[u | X_{-v}]`. -/
def Kop (Ω : Finset (V → ℕ)) (π u : (V → ℕ) → ℝ) : (V → ℕ) → ℝ :=
  fun x => (Fintype.card V : ℝ)⁻¹ * ∑ v, condE Ω π u (univ.erase v) x

section Linear

variable (Ω : Finset (V → ℕ)) (π : (V → ℕ) → ℝ)

theorem condE_lin (u w : (V → ℕ) → ℝ) (s : ℝ) (U : Finset V) (x : V → ℕ) :
    condE Ω π (fun y => u y + s * w y) U x = condE Ω π u U x + s * condE Ω π w U x := by
  unfold condE
  have : ∀ y, π y * (u y + s * w y) = π y * u y + s * (π y * w y) := fun y => by ring
  simp only [this, sum_add_distrib, ← mul_sum, add_div, mul_div_assoc]

theorem Kop_lin (u w : (V → ℕ) → ℝ) (s : ℝ) (x : V → ℕ) :
    Kop Ω π (fun y => u y + s * w y) x = Kop Ω π u x + s * Kop Ω π w x := by
  unfold Kop
  simp only [condE_lin, sum_add_distrib, ← mul_sum]
  ring

theorem condE_local {u w : (V → ℕ) → ℝ} (h : ∀ x ∈ Ω, u x = w x) (U : Finset V)
    (x : V → ℕ) : condE Ω π u U x = condE Ω π w U x := by
  unfold condE
  congr 1
  exact sum_congr rfl fun y hy => by rw [h y (mem_filter.1 hy).1]

theorem Kop_local {u w : (V → ℕ) → ℝ} (h : ∀ x ∈ Ω, u x = w x) (x : V → ℕ) :
    Kop Ω π u x = Kop Ω π w x := by
  unfold Kop
  simp only [condE_local Ω π h]

theorem Kop_iterate_lin (u w : (V → ℕ) → ℝ) (s : ℝ) (t : ℕ) (x : V → ℕ) :
    (Kop Ω π)^[t] (fun y => u y + s * w y) x = (Kop Ω π)^[t] u x + s * (Kop Ω π)^[t] w x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
    have : (Kop Ω π)^[t] (fun y => u y + s * w y) =
        fun y => (Kop Ω π)^[t] u y + s * (Kop Ω π)^[t] w y := funext ih
    rw [this, Kop_lin]

end Linear

section Positive

variable {Ω : Finset (V → ℕ)} {π : (V → ℕ) → ℝ}

theorem condE_const (hπ : ∀ x ∈ Ω, 0 ≤ π x) {x : V → ℕ} (hx : x ∈ Ω) (hpos : 0 < π x)
    (c : ℝ) (U : Finset V) : condE Ω π (fun _ => c) U x = c := by
  unfold condE
  rw [← sum_mul]
  have : 0 < ∑ y ∈ Ω.filter (fun y => ∀ i ∈ U, y i = x i), π y :=
    lt_of_lt_of_le hpos (single_le_sum (fun y hy => hπ y (mem_filter.1 hy).1)
      (mem_filter.2 ⟨hx, fun _ _ => rfl⟩))
  field_simp

theorem Kop_const [Nonempty V] (hπ : ∀ x ∈ Ω, 0 < π x) {x : V → ℕ} (hx : x ∈ Ω) (c : ℝ) :
    Kop Ω π (fun _ => c) x = c := by
  unfold Kop
  simp only [condE_const (fun y hy => (hπ y hy).le) hx (hπ x hx)]
  rw [sum_const, card_univ, nsmul_eq_mul]
  have : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

theorem Kop_iterate_const [Nonempty V] (hπ : ∀ x ∈ Ω, 0 < π x) (c : ℝ) (t : ℕ) :
    ∀ x ∈ Ω, (Kop Ω π)^[t] (fun _ => c) x = c := by
  induction t with
  | zero => intro x _; rfl
  | succ t ih =>
    intro x hx
    rw [Function.iterate_succ_apply', Kop_local Ω π ih x]
    exact Kop_const hπ hx c

omit [Fintype V] [DecidableEq V] in
theorem ip_comm (u w : (V → ℕ) → ℝ) : ip Ω π u w = ip Ω π w u :=
  sum_congr rfl fun _ _ => by ring

omit [Fintype V] [DecidableEq V] in
theorem ip_self_nonneg (hπ : ∀ x ∈ Ω, 0 ≤ π x) (u : (V → ℕ) → ℝ) : 0 ≤ ip Ω π u u :=
  sum_nonneg fun x hx => by
    have := hπ x hx
    have : 0 ≤ u x * u x := mul_self_nonneg _
    rw [mul_assoc]; positivity

/-- Conditional expectations are orthogonal projections. -/
theorem ip_condE (hπ : ∀ x ∈ Ω, 0 ≤ π x) (u w : (V → ℕ) → ℝ) (U : Finset V) :
    ip Ω π u (condE Ω π w U) = ip Ω π (condE Ω π u U) (condE Ω π w U) := by
  have h := sum_mul_condE u hπ (uconst_condE Ω π w U)
  unfold ip
  calc ∑ x ∈ Ω, π x * u x * condE Ω π w U x = ∑ x ∈ Ω, π x * condE Ω π w U x * u x :=
        sum_congr rfl fun _ _ => by ring
    _ = ∑ x ∈ Ω, π x * condE Ω π w U x * condE Ω π u U x := h.symm
    _ = _ := sum_congr rfl fun _ _ => by ring

theorem ip_Kop (u w : (V → ℕ) → ℝ) :
    ip Ω π w (Kop Ω π u) = (Fintype.card V : ℝ)⁻¹ * ∑ v, ip Ω π w (condE Ω π u (univ.erase v)) := by
  unfold ip Kop
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun v _ => sum_congr rfl fun x _ => by ring

theorem Kop_symm (hπ : ∀ x ∈ Ω, 0 ≤ π x) (u w : (V → ℕ) → ℝ) :
    ip Ω π w (Kop Ω π u) = ip Ω π u (Kop Ω π w) := by
  rw [ip_Kop, ip_Kop]
  congr 1
  refine sum_congr rfl fun v _ => ?_
  rw [ip_condE hπ w u, ip_condE hπ u w, ip_comm]

theorem Kop_psd (hπ : ∀ x ∈ Ω, 0 ≤ π x) (u : (V → ℕ) → ℝ) : 0 ≤ ip Ω π u (Kop Ω π u) := by
  rw [ip_Kop]
  refine mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (sum_nonneg fun v _ => ?_)
  rw [ip_condE hπ]
  exact ip_self_nonneg hπ _

/-- The defect of one projection is the expected conditional variance. -/
theorem ip_sub_condE (hπ : ∀ x ∈ Ω, 0 ≤ π x) (u : (V → ℕ) → ℝ) (U : Finset V) :
    ip Ω π u u - ip Ω π u (condE Ω π u U) = cvar Ω π u U := by
  have h := ip_condE hπ u u U
  unfold ip at h ⊢
  unfold cvar
  have e : ∀ x ∈ Ω, π x * (u x - condE Ω π u U x) ^ 2 =
      π x * u x * u x - 2 * (π x * u x * condE Ω π u U x) +
        π x * condE Ω π u U x * condE Ω π u U x := fun _ _ => by ring
  rw [sum_congr rfl e, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← h]
  ring

theorem Kop_mean [Nonempty V] (hπ : ∀ x ∈ Ω, 0 ≤ π x) (u : (V → ℕ) → ℝ) :
    ∑ x ∈ Ω, π x * Kop Ω π u x = ∑ x ∈ Ω, π x * u x := by
  unfold Kop
  have : ∀ x ∈ Ω, π x * ((Fintype.card V : ℝ)⁻¹ * ∑ v, condE Ω π u (univ.erase v) x) =
      (Fintype.card V : ℝ)⁻¹ * ∑ v, π x * condE Ω π u (univ.erase v) x := fun x _ => by
    rw [mul_left_comm]; congr 1; exact mul_sum _ _ _
  rw [sum_congr rfl this, ← mul_sum, sum_comm]
  simp only [sum_condE u hπ]
  rw [sum_const, card_univ, nsmul_eq_mul]
  have : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

theorem Kop_iterate_mean [Nonempty V] (hπ : ∀ x ∈ Ω, 0 ≤ π x) (u : (V → ℕ) → ℝ) (t : ℕ) :
    ∑ x ∈ Ω, π x * (Kop Ω π)^[t] u x = ∑ x ∈ Ω, π x * u x := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', Kop_mean hπ, ih]

/-- Cauchy–Schwarz for the positive form `⟨·, K ·⟩`. -/
theorem Kop_cauchy_schwarz (hπ : ∀ x ∈ Ω, 0 ≤ π x) (u w : (V → ℕ) → ℝ) :
    ip Ω π u (Kop Ω π w) ^ 2 ≤ ip Ω π u (Kop Ω π u) * ip Ω π w (Kop Ω π w) := by
  have hquad : ∀ s : ℝ, 0 ≤ ip Ω π w (Kop Ω π w) * (s * s) +
      2 * ip Ω π u (Kop Ω π w) * s + ip Ω π u (Kop Ω π u) := by
    intro s
    have h0 := Kop_psd hπ (fun y => u y + s * w y)
    have hsym := Kop_symm hπ u w
    have e : ip Ω π (fun y => u y + s * w y) (Kop Ω π fun y => u y + s * w y) =
        ip Ω π u (Kop Ω π u) + s * ip Ω π u (Kop Ω π w) + s * ip Ω π w (Kop Ω π u) +
          s * s * ip Ω π w (Kop Ω π w) := by
      unfold ip
      simp only [Kop_lin]
      simp only [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    rw [e, hsym] at h0
    linarith
  have := discrim_le_zero hquad
  unfold discrim at this
  nlinarith

/-- Contraction of centered functions. -/
theorem Kop_contract [Nonempty V] (hπ : ∀ x ∈ Ω, 0 ≤ π x) {lam : ℝ}
    (hquad : ∀ w : (V → ℕ) → ℝ, ∑ x ∈ Ω, π x * w x = 0 →
      ip Ω π w (Kop Ω π w) ≤ lam * ip Ω π w w)
    {u : (V → ℕ) → ℝ} (hu : ∑ x ∈ Ω, π x * u x = 0) :
    ip Ω π (Kop Ω π u) (Kop Ω π u) ≤ lam ^ 2 * ip Ω π u u := by
  set w := Kop Ω π u
  have hw : ∑ x ∈ Ω, π x * w x = 0 := by rw [Kop_mean hπ, hu]
  have hww : ip Ω π w w = ip Ω π u (Kop Ω π w) := (Kop_symm hπ w u).symm.trans (by rw [ip_comm])
  have hcs := Kop_cauchy_schwarz hπ u w
  have h1 := hquad u hu
  have h2 := hquad w hw
  have h3 := Kop_psd hπ u
  have h4 := Kop_psd hπ w
  have h5 := ip_self_nonneg hπ u
  have h6 := ip_self_nonneg hπ w
  rw [← hww] at hcs
  have h7 : ip Ω π w w ^ 2 ≤ (lam * ip Ω π u u) * (lam * ip Ω π w w) :=
    hcs.trans (mul_le_mul h1 h2 h4 (h3.trans h1))
  rcases h6.eq_or_lt with h0 | hpos
  · rw [← h0]; nlinarith [sq_nonneg lam]
  · nlinarith

theorem Kop_iterate_contract [Nonempty V] (hπ : ∀ x ∈ Ω, 0 ≤ π x) {lam : ℝ}
    (hquad : ∀ w : (V → ℕ) → ℝ, ∑ x ∈ Ω, π x * w x = 0 →
      ip Ω π w (Kop Ω π w) ≤ lam * ip Ω π w w)
    {u : (V → ℕ) → ℝ} (hu : ∑ x ∈ Ω, π x * u x = 0) (t : ℕ) :
    ip Ω π ((Kop Ω π)^[t] u) ((Kop Ω π)^[t] u) ≤ (lam ^ 2) ^ t * ip Ω π u u := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have hm : ∑ x ∈ Ω, π x * (Kop Ω π)^[t] u x = 0 := by rw [Kop_iterate_mean hπ, hu]
    calc ip Ω π (Kop Ω π ((Kop Ω π)^[t] u)) (Kop Ω π ((Kop Ω π)^[t] u))
        ≤ lam ^ 2 * ip Ω π ((Kop Ω π)^[t] u) ((Kop Ω π)^[t] u) := Kop_contract hπ hquad hm
      _ ≤ lam ^ 2 * ((lam ^ 2) ^ t * ip Ω π u u) :=
          mul_le_mul_of_nonneg_left ih (sq_nonneg _)
      _ = (lam ^ 2) ^ (t + 1) * ip Ω π u u := by ring

/-- A single-site variance bound gives the quadratic-form bound on centered functions. -/
theorem Kop_quad_le [Nonempty V] (hπ : ∀ x ∈ Ω, 0 ≤ π x) {D : ℝ} (hD : 0 < D)
    (hP : ∀ f : (V → ℕ) → ℝ, cvar Ω π f ∅ ≤ D * ∑ v, cvar Ω π f (univ.erase v))
    (u : (V → ℕ) → ℝ) (hu : ∑ x ∈ Ω, π x * u x = 0) :
    ip Ω π u (Kop Ω π u) ≤ (1 - 1 / (Fintype.card V * D)) * ip Ω π u u := by
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hsplit : ip Ω π u (Kop Ω π u) =
      ip Ω π u u - (Fintype.card V : ℝ)⁻¹ * ∑ v, cvar Ω π u (univ.erase v) := by
    rw [ip_Kop]
    simp only [← ip_sub_condE hπ u, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    field_simp
    ring
  have hvar : cvar Ω π u ∅ = ip Ω π u u := by
    unfold cvar ip
    simp only [condE_empty]
    have : wE Ω π u = 0 := by unfold wE; rw [hu, zero_div]
    rw [this]
    exact sum_congr rfl fun _ _ => by ring
  have h1 := hP u
  rw [hvar] at h1
  have h2 : ip Ω π u u / (Fintype.card V * D) ≤
      (Fintype.card V : ℝ)⁻¹ * ∑ v, cvar Ω π u (univ.erase v) := by
    calc ip Ω π u u / (Fintype.card V * D) ≤
          (D * ∑ v, cvar Ω π u (univ.erase v)) / (Fintype.card V * D) :=
          div_le_div_of_nonneg_right h1 (by positivity)
      _ = (Fintype.card V : ℝ)⁻¹ * ∑ v, cvar Ω π u (univ.erase v) := by
          field_simp
  rw [hsplit]
  have : (1 - 1 / (Fintype.card V * D)) * ip Ω π u u =
      ip Ω π u u - ip Ω π u u / (Fintype.card V * D) := by ring
  linarith

end Positive

end

end Potts.Loc
