import Mathlib

/-!
# Layer (ii), §1: the finite-dimensional extremal problem

**Finite-dimensional.** PORTS.md §1, first paragraph; 01 lines 19–37.

Fix `d ≥ 1` and put `Δ = d + 1`, `p = Δ / d` (the conjugate exponent of `Δ`). For a
nonnegative table `T : ι → κ → ℝ`, `c_T = ‖T‖_{p → Δ}` is the maximum of `uᵀ T v` over
nonnegative `u, v` with `‖u‖_p = ‖v‖_p = 1` (duality on nonnegative vectors).

We use the polynomial parametrization `u = α^d`, `v = β^d` (coordinatewise) with
`α, β ≥ 0` and `Σ α_i^Δ = Σ β_j^Δ = 1`; indeed `u_i^p = α_i^{dp} = α_i^Δ`, and
`α ↦ α^d` is a bijection between the two unit spheres. In this parametrization
`u^{1/d} = α`, so the Hölder equality equations of 01 (lines 31–35),
`T v = c_T u^{1/d}` and `Tᵀ u = c_T v^{1/d}`, read
`Σ_j T_ij β_j^d = c_T α_i` (`IsMaxPair.row_eq`) and `Σ_i α_i^d T_ij = c_T β_j`
(`IsMaxPair.col_eq`). Hölder duality on nonnegative vectors is replaced by the polynomial
Young inequality `Δ a^d b ≤ d a^Δ + b^Δ` (`young_poly`) and its equality case `a = b`
(`young_poly_eq`).

Main declarations:
* `Sph Δ ι`, `obj T d α β = Σ α_i^d T_ij β_j^d`, `normT T d = c_T`, `IsMaxPair T d α β`;
* `exists_isMaxPair` (compactness), `obj_le_normT`, `obj_le_normT_mul` (homogeneous form);
* `IsMaxPair.row_eq`, `IsMaxPair.col_eq` (maximizer equations);
* `IsMaxPair.right_unique`, `IsMaxPair.left_unique` (one side determines the other).
-/

open Finset
open scoped Classical

namespace Potts.Hardness.Ports

noncomputable section

/-! ### The polynomial Young inequality -/

/-- Polynomial Young inequality (weighted AM–GM with weights `d/(d+1)`, `1/(d+1)`):
`(d+1) a^d b ≤ d a^(d+1) + b^(d+1)` for `a, b ≥ 0`. -/
theorem young_poly {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (d : ℕ) :
    ((d : ℝ) + 1) * a ^ d * b ≤ d * a ^ (d + 1) + b ^ (d + 1) := by
  rcases ha.eq_or_lt with rfl | ha'
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · rw [zero_pow (by omega), zero_pow (by omega)]; simp; positivity
  · have hB := one_add_mul_le_pow (a := b / a - 1)
      (by have := div_nonneg hb ha; linarith) (d + 1)
    have h1 : (1 : ℝ) + (b / a - 1) = b / a := by ring
    rw [h1, div_pow] at hB
    have hpow : 0 < a ^ (d + 1) := pow_pos ha' _
    rw [le_div_iff₀ hpow] at hB
    have hba : b / a * a = b := div_mul_cancel₀ b ha'.ne'
    have h2 : (1 + ((d + 1 : ℕ) : ℝ) * (b / a - 1)) * a ^ (d + 1) =
        ((d : ℝ) + 1) * a ^ d * b - d * a ^ (d + 1) := by
      rw [pow_succ]; push_cast; linear_combination ((d : ℝ) + 1) * a ^ d * hba
    linarith

/-- Equality case of the polynomial Young inequality: for `d ≥ 1`, equality forces `a = b`. -/
theorem young_poly_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {d : ℕ} (hd : 1 ≤ d)
    (h : ((d : ℝ) + 1) * a ^ d * b = d * a ^ (d + 1) + b ^ (d + 1)) : a = b := by
  rcases ha.eq_or_lt with rfl | ha'
  · rw [zero_pow (by omega), zero_pow (by omega)] at h
    have : b ^ (d + 1) = 0 := by linarith
    exact ((pow_eq_zero_iff (by omega)).1 this).symm
  · by_contra hab
    have hs : b / a - 1 ≠ 0 := by
      intro h0
      apply hab
      have : b / a = 1 := by linarith
      rw [div_eq_one_iff_eq ha'.ne'] at this
      exact this.symm
    have hp : (1 : ℝ) < ((d + 1 : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      push_cast; linarith
    have key := one_add_mul_self_lt_rpow_one_add
      (by have := div_nonneg hb ha; linarith) hs hp
    rw [Real.rpow_natCast] at key
    have h1 : (1 : ℝ) + (b / a - 1) = b / a := by ring
    rw [h1, div_pow] at key
    have hpow : 0 < a ^ (d + 1) := pow_pos ha' _
    rw [lt_div_iff₀ hpow] at key
    have hba : b / a * a = b := div_mul_cancel₀ b ha'.ne'
    have h2 : (1 + ((d + 1 : ℕ) : ℝ) * (b / a - 1)) * a ^ (d + 1) =
        ((d : ℝ) + 1) * a ^ d * b - d * a ^ (d + 1) := by
      rw [pow_succ]; push_cast; linear_combination ((d : ℝ) + 1) * a ^ d * hba
    linarith

/-! ### The unit sphere, the objective and the norm -/

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Nonnegative vectors with `Σ α_i^Δ = 1` (`α^d` then lies on the `ℓ^p` unit sphere). -/
def Sph (Δ : ℕ) (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {α | (∀ i, 0 ≤ α i) ∧ ∑ i, α i ^ Δ = 1}

/-- The bilinear objective `uᵀ T v` with `u = α^d`, `v = β^d`. -/
def obj (T : ι → κ → ℝ) (d : ℕ) (α : ι → ℝ) (β : κ → ℝ) : ℝ :=
  ∑ i, ∑ j, α i ^ d * T i j * β j ^ d

/-- `c_T = ‖T‖_{p → Δ}`: the supremum of `obj T d` over pairs of unit vectors. -/
def normT (T : ι → κ → ℝ) (d : ℕ) : ℝ :=
  sSup ((fun z : (ι → ℝ) × (κ → ℝ) => obj T d z.1 z.2) '' (Sph (d + 1) ι ×ˢ Sph (d + 1) κ))

/-- A maximizing pair: unit vectors attaining `c_T`. -/
def IsMaxPair (T : ι → κ → ℝ) (d : ℕ) (α : ι → ℝ) (β : κ → ℝ) : Prop :=
  α ∈ Sph (d + 1) ι ∧ β ∈ Sph (d + 1) κ ∧ obj T d α β = normT T d

/-- The `ℓ^Δ` norm of a nonnegative vector, `(Σ α_i^Δ)^{1/Δ}`. -/
def rnorm (Δ : ℕ) (α : ι → ℝ) : ℝ := (∑ i, α i ^ Δ) ^ ((Δ : ℝ)⁻¹)

/-- The transposed table. -/
def tr (T : ι → κ → ℝ) : κ → ι → ℝ := fun j i => T i j

theorem Sph.le_one {Δ : ℕ} (hΔ : Δ ≠ 0) {α : ι → ℝ} (hα : α ∈ Sph Δ ι) (i : ι) :
    α i ≤ 1 := by
  have h1 : α i ^ Δ ≤ 1 := by
    rw [← hα.2]
    exact Finset.single_le_sum (f := fun j => α j ^ Δ)
      (fun j _ => pow_nonneg (hα.1 j) _) (Finset.mem_univ i)
  exact (pow_le_one_iff_of_nonneg (hα.1 i) hΔ).1 h1

theorem isCompact_sph {Δ : ℕ} (hΔ : Δ ≠ 0) : IsCompact (Sph Δ ι) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · have h1 : IsClosed {α : ι → ℝ | ∀ i, 0 ≤ α i} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {α : ι → ℝ | ∑ i, α i ^ Δ = 1} :=
      isClosed_eq (by fun_prop) continuous_const
    exact h1.inter h2
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun α hα => ?_⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs, abs_of_nonneg (hα.1 i)]
    exact Sph.le_one hΔ hα i

theorem single_mem_sph {Δ : ℕ} (hΔ : Δ ≠ 0) (i₀ : ι) : Pi.single i₀ 1 ∈ Sph Δ ι := by
  refine ⟨fun i => ?_, ?_⟩
  · by_cases h : i = i₀ <;> simp [h]
  · rw [Finset.sum_eq_single i₀]
    · simp
    · intro b _ hb; simp [hb, zero_pow hΔ]
    · simp

theorem continuous_obj (T : ι → κ → ℝ) (d : ℕ) :
    Continuous fun z : (ι → ℝ) × (κ → ℝ) => obj T d z.1 z.2 := by
  unfold obj; fun_prop

theorem bddAbove_obj (T : ι → κ → ℝ) (d : ℕ) :
    BddAbove ((fun z : (ι → ℝ) × (κ → ℝ) => obj T d z.1 z.2) ''
      (Sph (d + 1) ι ×ˢ Sph (d + 1) κ)) :=
  (((isCompact_sph (Nat.succ_ne_zero d)).prod (isCompact_sph (Nat.succ_ne_zero d))).image
    (continuous_obj T d)).bddAbove

theorem obj_le_normT {T : ι → κ → ℝ} {d : ℕ} {α : ι → ℝ} {β : κ → ℝ}
    (hα : α ∈ Sph (d + 1) ι) (hβ : β ∈ Sph (d + 1) κ) : obj T d α β ≤ normT T d :=
  le_csSup (bddAbove_obj T d) ⟨(α, β), ⟨hα, hβ⟩, rfl⟩

/-- Maximizing pairs exist (compactness of the unit spheres). -/
theorem exists_isMaxPair [Nonempty ι] [Nonempty κ] (T : ι → κ → ℝ) (d : ℕ) :
    ∃ α β, IsMaxPair T d α β := by
  have hK := (isCompact_sph (ι := ι) (Nat.succ_ne_zero d)).prod
    (isCompact_sph (ι := κ) (Nat.succ_ne_zero d))
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨j₀⟩ := ‹Nonempty κ›
  have hne : (Sph (d + 1) ι ×ˢ Sph (d + 1) κ).Nonempty :=
    ⟨(Pi.single i₀ 1, Pi.single j₀ 1), single_mem_sph (Nat.succ_ne_zero d) i₀,
      single_mem_sph (Nat.succ_ne_zero d) j₀⟩
  obtain ⟨z, hz, hmax⟩ := hK.exists_isMaxOn hne (continuous_obj T d).continuousOn
  refine ⟨z.1, z.2, hz.1, hz.2, ?_⟩
  apply le_antisymm (obj_le_normT hz.1 hz.2)
  apply csSup_le (hne.image _)
  rintro _ ⟨w, hw, rfl⟩
  exact isMaxOn_iff.1 hmax w hw

/-! ### Elementary algebra of the objective -/

theorem obj_nonneg {T : ι → κ → ℝ} (hT : ∀ i j, 0 ≤ T i j) (d : ℕ) {α : ι → ℝ} {β : κ → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j) : 0 ≤ obj T d α β :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (pow_nonneg (hα i) _) (hT i j)) (pow_nonneg (hβ j) _)

theorem obj_eq_sum_row (T : ι → κ → ℝ) (d : ℕ) (α : ι → ℝ) (β : κ → ℝ) :
    obj T d α β = ∑ i, α i ^ d * ∑ j, T i j * β j ^ d := by
  unfold obj; simp_rw [Finset.mul_sum, mul_assoc]

theorem obj_eq_sum_col (T : ι → κ → ℝ) (d : ℕ) (α : ι → ℝ) (β : κ → ℝ) :
    obj T d α β = ∑ j, (∑ i, α i ^ d * T i j) * β j ^ d := by
  unfold obj; rw [Finset.sum_comm]; simp_rw [Finset.sum_mul]

theorem obj_smul (T : ι → κ → ℝ) (d : ℕ) (α : ι → ℝ) (β : κ → ℝ) (a b : ℝ) :
    obj T d (a • α) (b • β) = a ^ d * b ^ d * obj T d α β := by
  unfold obj
  simp_rw [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem obj_tr (T : ι → κ → ℝ) (d : ℕ) (α : ι → ℝ) (β : κ → ℝ) :
    obj (tr T) d β α = obj T d α β := by
  unfold obj tr; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem normT_tr (T : ι → κ → ℝ) (d : ℕ) : normT (tr T) d = normT T d := by
  unfold normT; congr 1; ext x
  constructor
  · rintro ⟨z, hz, rfl⟩; exact ⟨(z.2, z.1), ⟨hz.2, hz.1⟩, (obj_tr T d z.2 z.1).symm⟩
  · rintro ⟨z, hz, rfl⟩; exact ⟨(z.2, z.1), ⟨hz.2, hz.1⟩, obj_tr T d z.1 z.2⟩

theorem IsMaxPair.tr {T : ι → κ → ℝ} {d : ℕ} {α : ι → ℝ} {β : κ → ℝ}
    (h : IsMaxPair T d α β) : IsMaxPair (tr T) d β α :=
  ⟨h.2.1, h.1, by rw [obj_tr, normT_tr]; exact h.2.2⟩

/-- `c_T > 0` as soon as `T` has a positive entry. -/
theorem normT_pos {T : ι → κ → ℝ} {d : ℕ} (hd : 1 ≤ d) {i₀ : ι} {j₀ : κ}
    (h : 0 < T i₀ j₀) : 0 < normT T d := by
  have hle := obj_le_normT (T := T) (single_mem_sph (Nat.succ_ne_zero d) i₀)
    (single_mem_sph (Nat.succ_ne_zero d) j₀)
  have hobj : obj T d (Pi.single i₀ 1) (Pi.single j₀ 1) = T i₀ j₀ := by
    unfold obj
    rw [Finset.sum_eq_single i₀, Finset.sum_eq_single j₀]
    · simp
    · intro b _ hb; simp [hb, zero_pow (show d ≠ 0 by omega)]
    · simp
    · intro b _ hb; simp [hb, zero_pow (show d ≠ 0 by omega)]
    · simp
  linarith

/-! ### The `ℓ^Δ` norm and normalization -/

theorem rnorm_nonneg {Δ : ℕ} {α : ι → ℝ} (hα : ∀ i, 0 ≤ α i) : 0 ≤ rnorm Δ α :=
  Real.rpow_nonneg (Finset.sum_nonneg fun i _ => pow_nonneg (hα i) _) _

theorem rnorm_pow {Δ : ℕ} (hΔ : Δ ≠ 0) {α : ι → ℝ} (hα : ∀ i, 0 ≤ α i) :
    rnorm Δ α ^ Δ = ∑ i, α i ^ Δ :=
  Real.rpow_inv_natCast_pow (Finset.sum_nonneg fun i _ => pow_nonneg (hα i) _) hΔ

theorem eq_zero_of_rnorm_eq_zero {Δ : ℕ} (hΔ : Δ ≠ 0) {α : ι → ℝ} (hα : ∀ i, 0 ≤ α i)
    (h : rnorm Δ α = 0) : α = 0 := by
  have hs : ∑ i, α i ^ Δ = 0 := by rw [← rnorm_pow hΔ hα, h, zero_pow hΔ]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => pow_nonneg (hα i) _] at hs
  funext i
  exact (pow_eq_zero_iff hΔ).1 (hs i (Finset.mem_univ i))

theorem rnorm_of_mem_sph {Δ : ℕ} {α : ι → ℝ} (hα : α ∈ Sph Δ ι) : rnorm Δ α = 1 := by
  unfold rnorm; rw [hα.2, Real.one_rpow]

theorem inv_smul_mem_sph {Δ : ℕ} (hΔ : Δ ≠ 0) {α : ι → ℝ} (hα : ∀ i, 0 ≤ α i)
    (h0 : rnorm Δ α ≠ 0) : (rnorm Δ α)⁻¹ • α ∈ Sph Δ ι := by
  have hn := rnorm_nonneg (Δ := Δ) hα
  refine ⟨fun i => ?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_nonneg (inv_nonneg.2 hn) (hα i)
  · simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
    rw [← Finset.mul_sum, ← rnorm_pow hΔ hα, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ h0)]

/-- Hölder (in Young form): for `α` on the unit sphere and `w ≥ 0`,
`Σ α_i^d w_i ≤ ‖w‖_Δ`. -/
theorem sum_pow_mul_le_rnorm {d : ℕ} {α w : ι → ℝ} (hα : α ∈ Sph (d + 1) ι)
    (hw : ∀ i, 0 ≤ w i) :
    ((d : ℝ) + 1) * rnorm (d + 1) w ^ d * ∑ i, α i ^ d * w i ≤
      ((d : ℝ) + 1) * rnorm (d + 1) w ^ (d + 1) := by
  set lam := rnorm (d + 1) w
  have hlam0 : 0 ≤ lam := rnorm_nonneg hw
  have hpow : lam ^ (d + 1) = ∑ i, w i ^ (d + 1) := rnorm_pow (Nat.succ_ne_zero d) hw
  have hY : ∀ i, ((d : ℝ) + 1) * (lam * α i) ^ d * w i ≤
      d * (lam * α i) ^ (d + 1) + w i ^ (d + 1) :=
    fun i => young_poly (mul_nonneg hlam0 (hα.1 i)) (hw i) d
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset ι)) => hY i)
  rw [Finset.sum_add_distrib, ← hpow] at hs
  have e1 : ∑ i, ((d : ℝ) + 1) * (lam * α i) ^ d * w i =
      ((d : ℝ) + 1) * lam ^ d * ∑ i, α i ^ d * w i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, (d : ℝ) * (lam * α i) ^ (d + 1) = d * lam ^ (d + 1) * ∑ i, α i ^ (d + 1) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [hα.2, mul_one] at e2
  rw [e1, e2] at hs
  linarith

/-- Equality case of `sum_pow_mul_le_rnorm`: `‖w‖_Δ α = w`. -/
theorem eq_of_sum_pow_mul_eq {d : ℕ} (hd : 1 ≤ d) {α w : ι → ℝ} (hα : α ∈ Sph (d + 1) ι)
    (hw : ∀ i, 0 ≤ w i) (h : ∑ i, α i ^ d * w i = rnorm (d + 1) w) (i : ι) :
    rnorm (d + 1) w * α i = w i := by
  set lam := rnorm (d + 1) w
  have hlam0 : 0 ≤ lam := rnorm_nonneg hw
  have hpow : lam ^ (d + 1) = ∑ i, w i ^ (d + 1) := rnorm_pow (Nat.succ_ne_zero d) hw
  set D : ι → ℝ := fun i => d * (lam * α i) ^ (d + 1) + w i ^ (d + 1) -
    ((d : ℝ) + 1) * (lam * α i) ^ d * w i
  have hD : ∀ i, 0 ≤ D i := fun i => by
    have := young_poly (mul_nonneg hlam0 (hα.1 i)) (hw i) d
    simp only [D]; linarith
  have hsum : ∑ i, D i = 0 := by
    simp only [D]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← hpow]
    have e1 : ∑ i, ((d : ℝ) + 1) * (lam * α i) ^ d * w i =
        ((d : ℝ) + 1) * lam ^ d * ∑ i, α i ^ d * w i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have e2 : ∑ i, (d : ℝ) * (lam * α i) ^ (d + 1) =
        d * lam ^ (d + 1) * ∑ i, α i ^ (d + 1) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1, e2, hα.2, h]; ring
  have hDi : D i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hD i).1 hsum i (Finset.mem_univ i)
  exact young_poly_eq (mul_nonneg hlam0 (hα.1 i)) (hw i) hd (by simp only [D] at hDi; linarith)

/-- Homogeneous form of the norm bound: `obj T α β ≤ c_T ‖α‖_Δ^d ‖β‖_Δ^d` for `α, β ≥ 0`. -/
theorem obj_le_normT_mul {T : ι → κ → ℝ} {d : ℕ} (hd : 1 ≤ d) {α : ι → ℝ} {β : κ → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j) :
    obj T d α β ≤ normT T d * (rnorm (d + 1) α ^ d * rnorm (d + 1) β ^ d) := by
  by_cases ha : rnorm (d + 1) α = 0
  · have := eq_zero_of_rnorm_eq_zero (Nat.succ_ne_zero d) hα ha
    subst this
    simp [obj, ha, zero_pow (show d ≠ 0 by omega)]
  by_cases hb : rnorm (d + 1) β = 0
  · have := eq_zero_of_rnorm_eq_zero (Nat.succ_ne_zero d) hβ hb
    subst this
    simp [obj, hb, zero_pow (show d ≠ 0 by omega)]
  have h1 := obj_le_normT (T := T) (inv_smul_mem_sph (Nat.succ_ne_zero d) hα ha)
    (inv_smul_mem_sph (Nat.succ_ne_zero d) hβ hb)
  rw [obj_smul] at h1
  have hpa : 0 < rnorm (d + 1) α ^ d := pow_pos ((rnorm_nonneg hα).lt_of_ne' ha) d
  have hpb : 0 < rnorm (d + 1) β ^ d := pow_pos ((rnorm_nonneg hβ).lt_of_ne' hb) d
  rw [inv_pow, inv_pow] at h1
  have key : obj T d α β = rnorm (d + 1) α ^ d * rnorm (d + 1) β ^ d *
      ((rnorm (d + 1) α ^ d)⁻¹ * (rnorm (d + 1) β ^ d)⁻¹ * obj T d α β) := by
    field_simp
  rw [key]
  have hprod : 0 ≤ rnorm (d + 1) α ^ d * rnorm (d + 1) β ^ d := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 hprod]

/-! ### The maximizer (Hölder equality) equations -/

/-- **Maximizer equation** `T v = c_T u^{1/d}`: `Σ_j T_ij β_j^d = c_T α_i`. -/
theorem IsMaxPair.row_eq {T : ι → κ → ℝ} {d : ℕ} {α : ι → ℝ} {β : κ → ℝ}
    (hT : ∀ i j, 0 ≤ T i j) (hd : 1 ≤ d) (hc : 0 < normT T d) (h : IsMaxPair T d α β)
    (i : ι) : ∑ j, T i j * β j ^ d = normT T d * α i := by
  set w : ι → ℝ := fun i => ∑ j, T i j * β j ^ d with hw_def
  have hw : ∀ i, 0 ≤ w i := fun i =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hT i j) (pow_nonneg (h.2.1.1 j) _)
  have hobj : obj T d α β = ∑ i, α i ^ d * w i := obj_eq_sum_row T d α β
  set lam := rnorm (d + 1) w
  have hlam0 : 0 ≤ lam := rnorm_nonneg hw
  have hH := sum_pow_mul_le_rnorm h.1 hw
  -- `lam > 0`, otherwise `w = 0` and `c_T = obj = 0`.
  have hlam : 0 < lam := by
    rcases hlam0.eq_or_lt with h0 | h0
    · exfalso
      have hw0 := eq_zero_of_rnorm_eq_zero (Nat.succ_ne_zero d) hw h0.symm
      have : obj T d α β = 0 := by rw [hobj, hw0]; simp
      linarith [h.2.2]
    · exact h0
  have hle : obj T d α β ≤ lam := by
    rw [hobj]
    have hp : 0 < ((d : ℝ) + 1) * lam ^ d := by positivity
    have : ((d : ℝ) + 1) * lam ^ (d + 1) = ((d : ℝ) + 1) * lam ^ d * lam := by ring
    rw [this] at hH
    exact le_of_mul_le_mul_left hH hp
  have hα' : lam⁻¹ • w ∈ Sph (d + 1) ι := inv_smul_mem_sph (Nat.succ_ne_zero d) hw hlam.ne'
  have hobj' : obj T d (lam⁻¹ • w) β = lam := by
    rw [obj_eq_sum_row]
    simp only [Pi.smul_apply, smul_eq_mul]
    have : ∑ i, (lam⁻¹ * w i) ^ d * w i = (lam⁻¹) ^ d * ∑ i, w i ^ (d + 1) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, ← rnorm_pow (Nat.succ_ne_zero d) hw]
    change lam⁻¹ ^ d * lam ^ (d + 1) = lam
    rw [pow_succ, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hlam.ne', one_pow, one_mul]
  have hge : lam ≤ normT T d := hobj' ▸ obj_le_normT hα' h.2.1
  have hlamc : lam = normT T d := le_antisymm hge (h.2.2 ▸ hle)
  have heq : ∑ i, α i ^ d * w i = lam := by rw [← hobj, h.2.2, hlamc]
  have := eq_of_sum_pow_mul_eq hd h.1 hw heq i
  rw [← hlamc]; exact this.symm

/-- **Maximizer equation** `Tᵀ u = c_T v^{1/d}`: `Σ_i α_i^d T_ij = c_T β_j`. -/
theorem IsMaxPair.col_eq {T : ι → κ → ℝ} {d : ℕ} {α : ι → ℝ} {β : κ → ℝ}
    (hT : ∀ i j, 0 ≤ T i j) (hd : 1 ≤ d) (hc : 0 < normT T d) (h : IsMaxPair T d α β)
    (j : κ) : ∑ i, α i ^ d * T i j = normT T d * β j := by
  have := h.tr.row_eq (T := Ports.tr T) (fun j i => hT i j) hd (by rw [normT_tr]; exact hc) j
  rw [normT_tr] at this
  rw [← this]
  exact Finset.sum_congr rfl fun i _ => by simp only [Ports.tr]; ring

/-- The right vector of a maximizing pair is determined by the left one. -/
theorem IsMaxPair.right_unique {T : ι → κ → ℝ} {d : ℕ} {α : ι → ℝ} {β β' : κ → ℝ}
    (hT : ∀ i j, 0 ≤ T i j) (hd : 1 ≤ d) (hc : 0 < normT T d) (h₁ : IsMaxPair T d α β)
    (h₂ : IsMaxPair T d α β') : β = β' := by
  funext j
  exact mul_left_cancel₀ hc.ne' ((h₁.col_eq hT hd hc j).symm.trans (h₂.col_eq hT hd hc j))

/-- The left vector of a maximizing pair is determined by the right one. -/
theorem IsMaxPair.left_unique {T : ι → κ → ℝ} {d : ℕ} {α α' : ι → ℝ} {β : κ → ℝ}
    (hT : ∀ i j, 0 ≤ T i j) (hd : 1 ≤ d) (hc : 0 < normT T d) (h₁ : IsMaxPair T d α β)
    (h₂ : IsMaxPair T d α' β) : α = α' := by
  funext i
  exact mul_left_cancel₀ hc.ne' ((h₁.row_eq hT hd hc i).symm.trans (h₂.row_eq hT hd hc i))

end

end Potts.Hardness.Ports
