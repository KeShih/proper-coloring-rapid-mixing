import Mathlib

/-! # From the gap inequality to a Poincaré inequality

Let `M` be a weighted generator on the finite support `Ω` of a positive
weight `μ` (so `M f = μ · L f`): linear, local to `Ω`, symmetric and
positive semidefinite in counting measure, with kernel the constants. If
`a ⟨f, L f⟩_μ ≤ 2 ‖L f‖²_μ` for all `f`, every positive eigenvalue of `L`
is at least `a/2`, so `a · Var_μ f ≤ 2 ⟨f, L f⟩_μ` (unnormalized `μ`).
-/

open Finset

namespace Potts

noncomputable section

/-! ### Auxiliary lemmas

The proof is elementary. On functions `g = L v` in the range of `L = μ⁻¹ M`,
Cauchy–Schwarz for the form `⟨f, M g⟩` and the gap hypothesis applied to `v`
give `a ‖g‖²_μ ≤ 2 ⟨g, M g⟩`. Every centred function (or, when `M` does not
kill the constants, every function) lies in that range, since a suitable
finite-dimensional linear map built from `M` is injective, hence surjective.
-/

section Aux

variable {X : Type*} (Ω : Finset X)

/-- Cauchy–Schwarz for a symmetric positive semidefinite form. -/
theorem form_cauchy_schwarz (M : (X → ℝ) → X → ℝ)
    (hadd : ∀ f g x, M (f + g) x = M f x + M g x)
    (hsmul : ∀ (c : ℝ) f x, M (c • f) x = c * M f x)
    (hsymm : ∀ f g, ∑ x ∈ Ω, g x * M f x = ∑ x ∈ Ω, f x * M g x)
    (hpsd : ∀ f, 0 ≤ ∑ x ∈ Ω, f x * M f x) (f g : X → ℝ) :
    (∑ x ∈ Ω, g x * M f x) ^ 2 ≤ (∑ x ∈ Ω, f x * M f x) * ∑ x ∈ Ω, g x * M g x := by
  have hquad : ∀ t : ℝ, 0 ≤ (∑ x ∈ Ω, g x * M g x) * (t * t) +
      2 * (∑ x ∈ Ω, g x * M f x) * t + ∑ x ∈ Ω, f x * M f x := by
    intro t
    have h := hpsd (f + t • g)
    have hB : ∑ x ∈ Ω, f x * M g x = ∑ x ∈ Ω, g x * M f x := (hsymm f g).symm
    have e : ∀ x, (f + t • g) x * M (f + t • g) x =
        f x * M f x + t * (f x * M g x) + t * (g x * M f x) + t * t * (g x * M g x) := by
      intro x
      rw [hadd, hsmul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    simp only [e, sum_add_distrib, ← mul_sum, hB] at h
    linarith
  have hd := discrim_le_zero hquad
  unfold discrim at hd
  nlinarith [hd]

/-- The gap inequality on the range of `μ⁻¹ M`. -/
theorem gap_on_range (μ : X → ℝ) (hμ : ∀ x ∈ Ω, 0 < μ x) (M : (X → ℝ) → X → ℝ)
    (hadd : ∀ f g x, M (f + g) x = M f x + M g x)
    (hsmul : ∀ (c : ℝ) f x, M (c • f) x = c * M f x)
    (hsymm : ∀ f g, ∑ x ∈ Ω, g x * M f x = ∑ x ∈ Ω, f x * M g x)
    (hpsd : ∀ f, 0 ≤ ∑ x ∈ Ω, f x * M f x) {a : ℝ} (ha : 0 < a)
    (hgap : ∀ f, a * ∑ x ∈ Ω, f x * M f x ≤ 2 * ∑ x ∈ Ω, M f x ^ 2 / μ x)
    {v g : X → ℝ} (hvg : ∀ x ∈ Ω, M v x = μ x * g x) :
    a * ∑ x ∈ Ω, μ x * g x ^ 2 ≤ 2 * ∑ x ∈ Ω, g x * M g x := by
  have hN0 : 0 ≤ ∑ x ∈ Ω, μ x * g x ^ 2 :=
    sum_nonneg fun x hx => mul_nonneg (hμ x hx).le (sq_nonneg _)
  have hB : ∑ x ∈ Ω, g x * M v x = ∑ x ∈ Ω, μ x * g x ^ 2 :=
    sum_congr rfl fun x hx => by rw [hvg x hx]; ring
  have hcs := form_cauchy_schwarz Ω M hadd hsmul hsymm hpsd v g
  rw [hB] at hcs
  have hv := hgap v
  have hsq : ∑ x ∈ Ω, M v x ^ 2 / μ x = ∑ x ∈ Ω, μ x * g x ^ 2 :=
    sum_congr rfl fun x hx => by
      rw [hvg x hx, div_eq_iff (hμ x hx).ne']
      ring
  rw [hsq] at hv
  have hEg := hpsd g
  set N := ∑ x ∈ Ω, μ x * g x ^ 2
  set Ev := ∑ x ∈ Ω, v x * M v x
  set Eg := ∑ x ∈ Ω, g x * M g x
  rcases hN0.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]
    linarith
  · have h1 : N * (a * N) ≤ N * (2 * Eg) := by
      nlinarith [mul_le_mul_of_nonneg_left hcs ha.le, mul_le_mul_of_nonneg_right hv hEg]
    exact le_of_mul_le_mul_left h1 hpos

open Classical in
/-- Extension by zero of a function on `Ω`. -/
def extZero (u : Ω → ℝ) : X → ℝ := fun x => if h : x ∈ Ω then u ⟨x, h⟩ else 0

theorem extZero_mem (u : Ω → ℝ) {x : X} (hx : x ∈ Ω) : extZero Ω u x = u ⟨x, hx⟩ := by
  simp [extZero, hx]

theorem extZero_add (u v : Ω → ℝ) : extZero Ω (u + v) = extZero Ω u + extZero Ω v := by
  funext x
  by_cases hx : x ∈ Ω <;> simp [extZero, hx]

theorem extZero_smul (c : ℝ) (u : Ω → ℝ) : extZero Ω (c • u) = c • extZero Ω u := by
  funext x
  by_cases hx : x ∈ Ω <;> simp [extZero, hx]

theorem sum_coe_extZero (μ : X → ℝ) (u : Ω → ℝ) :
    ∑ z : Ω, μ z * u z = ∑ x ∈ Ω, μ x * extZero Ω u x := by
  rw [← sum_coe_sort Ω]
  refine sum_congr rfl fun z _ => ?_
  rw [extZero_mem Ω u z.2]

/-- `u ↦ μ⁻¹ M u + t ⟨1, u⟩_μ` on functions on `Ω`. -/
def gapMap (μ : X → ℝ) (M : (X → ℝ) → X → ℝ)
    (hadd : ∀ f g x, M (f + g) x = M f x + M g x)
    (hsmul : ∀ (c : ℝ) f x, M (c • f) x = c * M f x) (t : ℝ) :
    (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ) where
  toFun u := fun y => M (extZero Ω u) y / μ y + t * ∑ z : Ω, μ z * u z
  map_add' u v := by
    funext y
    simp only [extZero_add, hadd, Pi.add_apply, mul_add, sum_add_distrib]
    ring
  map_smul' c u := by
    funext y
    simp only [extZero_smul, hsmul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have : ∑ z : Ω, μ z * (c * u z) = c * ∑ z : Ω, μ z * u z := by
      rw [mul_sum]
      exact sum_congr rfl fun z _ => by ring
    rw [this]
    ring

theorem gapMap_apply (μ : X → ℝ) (M : (X → ℝ) → X → ℝ)
    (hadd : ∀ f g x, M (f + g) x = M f x + M g x)
    (hsmul : ∀ (c : ℝ) f x, M (c • f) x = c * M f x) (t : ℝ) (u : Ω → ℝ) (y : Ω) :
    gapMap Ω μ M hadd hsmul t u y =
      M (extZero Ω u) y / μ y + t * ∑ x ∈ Ω, μ x * extZero Ω u x := by
  rw [← sum_coe_extZero]
  rfl

end Aux

theorem poincare_of_gap {X : Type*} (Ω : Finset X) (μ : X → ℝ) (hμ : ∀ x ∈ Ω, 0 < μ x)
    (M : (X → ℝ) → X → ℝ)
    (hadd : ∀ f g x, M (f + g) x = M f x + M g x)
    (hsmul : ∀ (c : ℝ) f x, M (c • f) x = c * M f x)
    (hloc : ∀ f g, (∀ x ∈ Ω, f x = g x) → ∀ x ∈ Ω, M f x = M g x)
    (hsymm : ∀ f g, ∑ x ∈ Ω, g x * M f x = ∑ x ∈ Ω, f x * M g x)
    (hpsd : ∀ f, 0 ≤ ∑ x ∈ Ω, f x * M f x)
    (hker : ∀ f, ∑ x ∈ Ω, f x * M f x = 0 → ∃ c, ∀ x ∈ Ω, f x = c)
    {a : ℝ} (ha : 0 < a)
    (hgap : ∀ f, a * ∑ x ∈ Ω, f x * M f x ≤ 2 * ∑ x ∈ Ω, M f x ^ 2 / μ x)
    (f : X → ℝ) :
    a * (∑ x ∈ Ω, μ x * f x ^ 2 - (∑ x ∈ Ω, μ x * f x) ^ 2 / ∑ x ∈ Ω, μ x) ≤
      2 * ∑ x ∈ Ω, f x * M f x := by
  classical
  rcases Ω.eq_empty_or_nonempty with hΩ | hΩ
  · subst hΩ
    simp
  have hμsum : 0 < ∑ x ∈ Ω, μ x := sum_pos (fun x hx => hμ x hx) hΩ
  have key := fun {v g : X → ℝ} (hvg : ∀ x ∈ Ω, M v x = μ x * g x) =>
    gap_on_range Ω μ hμ M hadd hsmul hsymm hpsd ha hgap hvg
  by_cases h1 : ∀ y ∈ Ω, M (fun _ => (1 : ℝ)) y = 0
  · -- Constants are in the kernel: work with centred functions.
    have hsumM : ∀ F : X → ℝ, ∑ y ∈ Ω, M F y = 0 := fun F => by
      have := hsymm F (fun _ => 1)
      simp only [one_mul] at this
      rw [this]
      exact sum_eq_zero fun y hy => by rw [h1 y hy, mul_zero]
    set m := (∑ x ∈ Ω, μ x * f x) / ∑ x ∈ Ω, μ x with hm
    have hm' : m * ∑ x ∈ Ω, μ x = ∑ x ∈ Ω, μ x * f x := div_mul_cancel₀ _ hμsum.ne'
    have hinj : Function.Injective (gapMap Ω μ M hadd hsmul 1) := by
      rw [injective_iff_map_eq_zero]
      intro u hu
      set F := extZero Ω u
      set s := ∑ x ∈ Ω, μ x * F x
      have hF : ∀ y ∈ Ω, M F y = -(s * μ y) := fun y hy => by
        have := congrFun hu ⟨y, hy⟩
        rw [gapMap_apply] at this
        simp only [Pi.zero_apply, one_mul] at this
        have hμy := (hμ y hy).ne'
        field_simp at this
        linarith
      have hE : ∑ y ∈ Ω, F y * M F y = -(s ^ 2) := by
        rw [sum_congr rfl fun y hy => by rw [hF y hy], sq, ← neg_mul, mul_sum]
        refine sum_congr rfl fun y _ => ?_
        ring
      have hs : s = 0 := by nlinarith [hpsd F]
      obtain ⟨c, hc⟩ := hker F (by rw [hE, hs]; ring)
      have hc0 : c = 0 := by
        have : s = c * ∑ x ∈ Ω, μ x := by
          rw [mul_sum]
          exact sum_congr rfl fun x hx => by rw [hc x hx]; ring
        rw [hs] at this
        rcases mul_eq_zero.mp this.symm with h | h
        · exact h
        · exact absurd h hμsum.ne'
      funext z
      rw [Pi.zero_apply, ← extZero_mem Ω u z.2]
      exact (hc z z.2).trans hc0
    obtain ⟨u, hu⟩ := LinearMap.injective_iff_surjective.mp hinj (fun y => f y - m)
    set F := extZero Ω u
    set s := ∑ x ∈ Ω, μ x * F x
    have hF : ∀ y ∈ Ω, M F y = μ y * (f y - m - s) := fun y hy => by
      have := congrFun hu ⟨y, hy⟩
      rw [gapMap_apply] at this
      simp only [one_mul] at this
      have hμy := (hμ y hy).ne'
      field_simp at this
      linarith
    have hs : s = 0 := by
      have h := hsumM F
      rw [sum_congr rfl hF] at h
      have : ∑ y ∈ Ω, μ y * (f y - m - s) = ∑ y ∈ Ω, μ y * f y - (m + s) * ∑ y ∈ Ω, μ y := by
        rw [mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun y _ => by ring
      rw [this, add_mul, hm'] at h
      rcases mul_eq_zero.mp (by linarith : s * ∑ y ∈ Ω, μ y = 0) with h' | h'
      · exact h'
      · exact absurd h' hμsum.ne'
    have hR := key (v := F) (g := fun x => f x - m) fun y hy => by rw [hF y hy, hs, sub_zero]
    -- The centred function has the same form as `f`.
    have hMc : ∀ y ∈ Ω, M (fun x => f x - m) y = M f y := fun y hy => by
      have e : (fun x => f x - m) = f + (-m) • (fun _ => (1 : ℝ)) := by
        funext x
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [e, hadd, hsmul, h1 y hy, mul_zero, add_zero]
    have hEc : ∑ x ∈ Ω, (f x - m) * M (fun x => f x - m) x = ∑ x ∈ Ω, f x * M f x := by
      rw [sum_congr rfl fun y hy => by rw [hMc y hy]]
      have : ∑ x ∈ Ω, (f x - m) * M f x = ∑ x ∈ Ω, f x * M f x - m * ∑ x ∈ Ω, M f x := by
        rw [mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun y _ => by ring
      rw [this, hsumM f, mul_zero, sub_zero]
    have hVar : ∑ x ∈ Ω, μ x * (f x - m) ^ 2 =
        ∑ x ∈ Ω, μ x * f x ^ 2 - (∑ x ∈ Ω, μ x * f x) ^ 2 / ∑ x ∈ Ω, μ x := by
      have : ∑ x ∈ Ω, μ x * (f x - m) ^ 2 = ∑ x ∈ Ω, μ x * f x ^ 2 -
          2 * m * ∑ x ∈ Ω, μ x * f x + m ^ 2 * ∑ x ∈ Ω, μ x := by
        rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun y _ => by ring
      rw [this, hm]
      field_simp
      ring
    rw [← hVar, ← hEc]
    exact hR
  · -- Constants are not in the kernel: `μ⁻¹ M` is invertible.
    push Not at h1
    obtain ⟨x₀, hx₀, hM1⟩ := h1
    have hinj : Function.Injective (gapMap Ω μ M hadd hsmul 0) := by
      rw [injective_iff_map_eq_zero]
      intro u hu
      set F := extZero Ω u
      have hF : ∀ y ∈ Ω, M F y = 0 := fun y hy => by
        have := congrFun hu ⟨y, hy⟩
        rw [gapMap_apply] at this
        simp only [Pi.zero_apply, zero_mul, add_zero] at this
        rcases div_eq_zero_iff.mp this with h | h
        · exact h
        · exact absurd h (hμ y hy).ne'
      obtain ⟨c, hc⟩ := hker F (sum_eq_zero fun y hy => by rw [hF y hy, mul_zero])
      have hc0 : c = 0 := by
        have h := hloc F (c • fun _ => (1 : ℝ)) (fun x hx => by
          rw [hc x hx, Pi.smul_apply, smul_eq_mul, mul_one]) x₀ hx₀
        rw [hF x₀ hx₀, hsmul] at h
        rcases mul_eq_zero.mp h.symm with h' | h'
        · exact h'
        · exact absurd h' hM1
      funext z
      rw [Pi.zero_apply, ← extZero_mem Ω u z.2]
      exact (hc z z.2).trans hc0
    obtain ⟨u, hu⟩ := LinearMap.injective_iff_surjective.mp hinj (fun y => f y)
    have hR := key (v := extZero Ω u) (g := f) fun y hy => by
      have := congrFun hu ⟨y, hy⟩
      rw [gapMap_apply] at this
      simp only [zero_mul, add_zero] at this
      rw [div_eq_iff (hμ y hy).ne'] at this
      rw [this]
      ring
    have hq : 0 ≤ (∑ x ∈ Ω, μ x * f x) ^ 2 / ∑ x ∈ Ω, μ x := div_nonneg (sq_nonneg _) hμsum.le
    nlinarith


end

end Potts
