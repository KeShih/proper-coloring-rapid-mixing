import Potts.Hardness.Ports.Extremal

/-!
# Layer (ii), §1: the entropy functional and the variational identity (1)

**Finite-dimensional.** PORTS.md §1, first paragraph; 01 lines 19–37, identity (1).

For an edge distribution `Q` on `ι × κ` with marginals `a, b`, and `Δ = d + 1`,
`Φ_T(Q) = (1 - Δ) [H(a) + H(b)] + Δ [H(Q) + Σ Q_ij log T_ij]`
(`Phi`). On the allowed face (`Q_ij > 0 ⇒ T_ij > 0`) put `α_i = a_i^{1/Δ}`,
`β_j = b_j^{1/Δ}` (so `u = α^d = a^{1/p}`); then (01, (1))
`Φ_T(Q) = Δ log(uᵀ T v) - Δ D(Q ‖ diag(u) T diag(v) / uᵀ T v)` (`Phi_eq`),
with the conventions `0 log 0 = 0` built into `Real.log`. Consequences:
* `Phi_le`: `Φ_T(Q) ≤ Δ log c_T` (Gibbs' inequality and duality);
* `Phi_eq_max_iff`: equality holds iff `Q = diag(u) T diag(v) / c_T` for a maximizing pair;
* `Phi_table`: conversely every maximizing pair gives an allowed optimal table, whose
  marginals are `α^Δ, β^Δ` (by the maximizer equations).
These are the dominant edge types `Q_s` of 01 (2).
-/

open Finset Real
open scoped Classical

namespace Potts.Hardness.Ports

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Row marginal. -/
def rowM (Q : ι → κ → ℝ) : ι → ℝ := fun i => ∑ j, Q i j

/-- Column marginal. -/
def colM (Q : ι → κ → ℝ) : κ → ℝ := fun j => ∑ i, Q i j

/-- Shannon entropy of a vector. -/
def ent (a : ι → ℝ) : ℝ := ∑ i, negMulLog (a i)

/-- Shannon entropy of a table. -/
def ent2 (Q : ι → κ → ℝ) : ℝ := ∑ i, ∑ j, negMulLog (Q i j)

/-- The type exponent `Φ_T(Q)` of 01, with `Δ = d + 1`. -/
def Phi (T Q : ι → κ → ℝ) (d : ℕ) : ℝ :=
  -(d : ℝ) * (ent (rowM Q) + ent (colM Q)) +
    ((d : ℝ) + 1) * (ent2 Q + ∑ i, ∑ j, Q i j * log (T i j))

/-- Relative entropy `D(Q ‖ P) = Σ Q_ij log (Q_ij / P_ij)`. -/
def kl (Q P : ι → κ → ℝ) : ℝ := ∑ i, ∑ j, Q i j * log (Q i j / P i j)

/-- An allowed probability table for `T`: nonnegative, total mass one, supported where
`T > 0` (positive mass on a zero entry has value `-∞` in 01). -/
structure Allowed (T Q : ι → κ → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ Q i j
  sum_one : ∑ i, ∑ j, Q i j = 1
  supp : ∀ i j, 0 < Q i j → 0 < T i j

/-- `a ↦ a^{1/Δ}` coordinatewise (`Δ = d + 1`). -/
def root (d : ℕ) (a : ι → ℝ) : ι → ℝ := fun i => a i ^ (((d + 1 : ℕ) : ℝ)⁻¹)

/-- The product-scaled table `diag(α^d) T diag(β^d) / c`. -/
def table (T : ι → κ → ℝ) (d : ℕ) (c : ℝ) (α : ι → ℝ) (β : κ → ℝ) : ι → κ → ℝ :=
  fun i j => α i ^ d * T i j * β j ^ d / c

/-! ### Gibbs' inequality -/

theorem sub_le_mul_log_div {Q P : ℝ} (hQ : 0 ≤ Q) (hP : 0 ≤ P) (h : 0 < Q → 0 < P) :
    Q - P ≤ Q * log (Q / P) := by
  rcases hQ.eq_or_lt with rfl | hQ'
  · simp; exact hP
  · have hP' := h hQ'
    have h1 : log (P / Q) ≤ P / Q - 1 := log_le_sub_one_of_pos (div_pos hP' hQ')
    have h2 : log (Q / P) = -log (P / Q) := by rw [← Real.log_inv, inv_div]
    have h3 : Q * (P / Q) = P := mul_div_cancel₀ P hQ'.ne'
    rw [h2]; nlinarith

theorem eq_of_mul_log_div_eq {Q P : ℝ} (hQ : 0 ≤ Q) (hP : 0 ≤ P) (h : 0 < Q → 0 < P)
    (heq : Q * log (Q / P) = Q - P) : Q = P := by
  rcases hQ.eq_or_lt with rfl | hQ'
  · simp at heq; linarith
  · have hP' := h hQ'
    by_contra hne
    have hne' : P / Q ≠ 1 := by
      intro h1; rw [div_eq_one_iff_eq hQ'.ne'] at h1; exact hne h1.symm
    have h1 : log (P / Q) < P / Q - 1 := log_lt_sub_one_of_pos (div_pos hP' hQ') hne'
    have h2 : log (Q / P) = -log (P / Q) := by rw [← Real.log_inv, inv_div]
    have h3 : Q * (P / Q) = P := mul_div_cancel₀ P hQ'.ne'
    rw [h2] at heq; nlinarith

theorem sub_le_kl {Q P : ι → κ → ℝ} (hQ : ∀ i j, 0 ≤ Q i j) (hP : ∀ i j, 0 ≤ P i j)
    (hs : ∀ i j, 0 < Q i j → 0 < P i j) :
    ∑ i, ∑ j, Q i j - ∑ i, ∑ j, P i j ≤ kl Q P := by
  unfold kl
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun j _ => sub_le_mul_log_div (hQ i j) (hP i j) (hs i j)

/-- **Gibbs' inequality.** -/
theorem kl_nonneg {Q P : ι → κ → ℝ} (hQ : ∀ i j, 0 ≤ Q i j) (hP : ∀ i j, 0 ≤ P i j)
    (hs : ∀ i j, 0 < Q i j → 0 < P i j)
    (hsum : ∑ i, ∑ j, P i j ≤ ∑ i, ∑ j, Q i j) : 0 ≤ kl Q P := by
  have := sub_le_kl hQ hP hs; linarith

/-- Equality case of Gibbs' inequality. -/
theorem eq_of_kl_eq_zero {Q P : ι → κ → ℝ} (hQ : ∀ i j, 0 ≤ Q i j) (hP : ∀ i j, 0 ≤ P i j)
    (hs : ∀ i j, 0 < Q i j → 0 < P i j)
    (hsum : ∑ i, ∑ j, P i j = ∑ i, ∑ j, Q i j) (h : kl Q P = 0) : Q = P := by
  set D : ι → κ → ℝ := fun i j => Q i j * log (Q i j / P i j) - (Q i j - P i j)
  have hD : ∀ i j, 0 ≤ D i j := fun i j => by
    have := sub_le_mul_log_div (hQ i j) (hP i j) (hs i j); simp only [D]; linarith
  have hDs : ∑ i, ∑ j, D i j = 0 := by
    simp only [D, Finset.sum_sub_distrib]
    unfold kl at h; rw [h, hsum]; ring
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => hD i j] at hDs
  funext i j
  have hi := hDs i (Finset.mem_univ i)
  rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ => hD i j] at hi
  have hij := hi j (Finset.mem_univ j)
  simp only [D] at hij
  exact eq_of_mul_log_div_eq (hQ i j) (hP i j) (hs i j) (by linarith)

/-! ### The identity (1) -/

theorem Allowed.le_rowM {T Q : ι → κ → ℝ} (hQ : Allowed T Q) (i : ι) (j : κ) :
    Q i j ≤ rowM Q i :=
  Finset.single_le_sum (f := fun j => Q i j) (fun j _ => hQ.nonneg i j) (Finset.mem_univ j)

theorem Allowed.le_colM {T Q : ι → κ → ℝ} (hQ : Allowed T Q) (i : ι) (j : κ) :
    Q i j ≤ colM Q j :=
  Finset.single_le_sum (f := fun i => Q i j) (fun i _ => hQ.nonneg i j) (Finset.mem_univ i)

omit [Fintype ι] in
theorem root_pow {d : ℕ} {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (i : ι) :
    root d a i ^ (d + 1) = a i :=
  Real.rpow_inv_natCast_pow (ha i) (Nat.succ_ne_zero d)

theorem root_mem_sph {d : ℕ} {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hs : ∑ i, a i = 1) :
    root d a ∈ Sph (d + 1) ι :=
  ⟨fun i => Real.rpow_nonneg (ha i) _, by simp_rw [root_pow ha]; exact hs⟩

theorem Allowed.rowM_nonneg {T Q : ι → κ → ℝ} (hQ : Allowed T Q) (i : ι) : 0 ≤ rowM Q i :=
  Finset.sum_nonneg fun j _ => hQ.nonneg i j

theorem Allowed.colM_nonneg {T Q : ι → κ → ℝ} (hQ : Allowed T Q) (j : κ) : 0 ≤ colM Q j :=
  Finset.sum_nonneg fun i _ => hQ.nonneg i j

theorem Allowed.sum_rowM {T Q : ι → κ → ℝ} (hQ : Allowed T Q) : ∑ i, rowM Q i = 1 :=
  hQ.sum_one

theorem Allowed.sum_colM {T Q : ι → κ → ℝ} (hQ : Allowed T Q) : ∑ j, colM Q j = 1 := by
  unfold colM; rw [Finset.sum_comm]; exact hQ.sum_one

/-- The normalizer `Z = uᵀ T v` of identity (1) is positive. -/
theorem Allowed.obj_pos {T Q : ι → κ → ℝ} (hT : ∀ i j, 0 ≤ T i j) (hQ : Allowed T Q)
    (d : ℕ) : 0 < obj T d (root d (rowM Q)) (root d (colM Q)) := by
  obtain ⟨i, j, hij⟩ : ∃ i j, 0 < Q i j := by
    by_contra hne
    push Not at hne
    have : ∑ i, ∑ j, Q i j = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
        le_antisymm (hne i j) (hQ.nonneg i j)
    rw [hQ.sum_one] at this; exact one_ne_zero this
  have ha : 0 < root d (rowM Q) i := Real.rpow_pos_of_pos (hij.trans_le (hQ.le_rowM i j)) _
  have hb : 0 < root d (colM Q) j := Real.rpow_pos_of_pos (hij.trans_le (hQ.le_colM i j)) _
  have hterm : 0 < root d (rowM Q) i ^ d * T i j * root d (colM Q) j ^ d := by
    have := hQ.supp i j hij; positivity
  unfold obj
  have hnn : ∀ i j, 0 ≤ root d (rowM Q) i ^ d * T i j * root d (colM Q) j ^ d := fun i j =>
    mul_nonneg (mul_nonneg (pow_nonneg (Real.rpow_nonneg (hQ.rowM_nonneg i) _) _) (hT i j))
      (pow_nonneg (Real.rpow_nonneg (hQ.colM_nonneg j) _) _)
  calc 0 < root d (rowM Q) i ^ d * T i j * root d (colM Q) j ^ d := hterm
    _ ≤ ∑ j', root d (rowM Q) i ^ d * T i j' * root d (colM Q) j' ^ d :=
        Finset.single_le_sum (f := fun j' => root d (rowM Q) i ^ d * T i j' * root d (colM Q) j' ^ d)
          (fun j' _ => hnn i j') (Finset.mem_univ j)
    _ ≤ _ := Finset.single_le_sum
        (f := fun i' => ∑ j', root d (rowM Q) i' ^ d * T i' j' * root d (colM Q) j' ^ d)
        (fun i' _ => Finset.sum_nonneg fun j' _ => hnn i' j') (Finset.mem_univ i)

/-- **Identity (1) of 01**: `Φ_T(Q) = Δ log Z - Δ D(Q ‖ P)` with `Z = uᵀ T v` and
`P = diag(u) T diag(v) / Z`, `u = a^{1/p}`, `v = b^{1/p}`. -/
theorem Phi_eq {T Q : ι → κ → ℝ} (hT : ∀ i j, 0 ≤ T i j) (hQ : Allowed T Q) (d : ℕ) :
    Phi T Q d = ((d : ℝ) + 1) * log (obj T d (root d (rowM Q)) (root d (colM Q))) -
      ((d : ℝ) + 1) * kl Q (table T d (obj T d (root d (rowM Q)) (root d (colM Q)))
        (root d (rowM Q)) (root d (colM Q))) := by
  set Z := obj T d (root d (rowM Q)) (root d (colM Q)) with hZ
  have hZpos : 0 < Z := hQ.obj_pos hT d
  have hΔ : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  -- termwise identity
  have hterm : ∀ i j, Q i j * log (Q i j / table T d Z (root d (rowM Q)) (root d (colM Q)) i j) =
      Q i j * log (Q i j) - (d / (d + 1 : ℝ)) * (Q i j * log (rowM Q i)) - Q i j * log (T i j) -
        (d / (d + 1 : ℝ)) * (Q i j * log (colM Q j)) + Q i j * log Z := by
    intro i j
    rcases (hQ.nonneg i j).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    have ha : 0 < rowM Q i := hpos.trans_le (hQ.le_rowM i j)
    have hb : 0 < colM Q j := hpos.trans_le (hQ.le_colM i j)
    have hTij := hQ.supp i j hpos
    have hra : 0 < root d (rowM Q) i := Real.rpow_pos_of_pos ha _
    have hrb : 0 < root d (colM Q) j := Real.rpow_pos_of_pos hb _
    have hla : log (root d (rowM Q) i) = (((d + 1 : ℕ) : ℝ))⁻¹ * log (rowM Q i) :=
      Real.log_rpow ha _
    have hlb : log (root d (colM Q) j) = (((d + 1 : ℕ) : ℝ))⁻¹ * log (colM Q j) :=
      Real.log_rpow hb _
    have hA : root d (rowM Q) i ^ d ≠ 0 := (pow_pos hra d).ne'
    have hB : root d (colM Q) j ^ d ≠ 0 := (pow_pos hrb d).ne'
    have hAT : root d (rowM Q) i ^ d * T i j ≠ 0 := mul_ne_zero hA hTij.ne'
    have hN : root d (rowM Q) i ^ d * T i j * root d (colM Q) j ^ d ≠ 0 := mul_ne_zero hAT hB
    have hP : root d (rowM Q) i ^ d * T i j * root d (colM Q) j ^ d / Z ≠ 0 :=
      div_ne_zero hN hZpos.ne'
    unfold table
    rw [Real.log_div hpos.ne' hP, Real.log_div hN hZpos.ne', Real.log_mul hAT hB,
      Real.log_mul hA hTij.ne', Real.log_pow, Real.log_pow, hla, hlb]
    push_cast
    ring
  have hkl : kl Q (table T d Z (root d (rowM Q)) (root d (colM Q))) =
      -ent2 Q + (d / (d + 1 : ℝ)) * (ent (rowM Q) + ent (colM Q)) -
        ∑ i, ∑ j, Q i j * log (T i j) + log Z := by
    unfold kl
    simp_rw [hterm]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have e1 : ∑ i, ∑ j, Q i j * log Z = log Z := by
      simp_rw [← Finset.sum_mul]; rw [hQ.sum_one, one_mul]
    have e2 : ∑ i, ∑ j, (d / (d + 1 : ℝ)) * (Q i j * log (rowM Q i)) =
        -(d / (d + 1 : ℝ)) * ent (rowM Q) := by
      have h1 : ∀ i, ∑ j, (d / (d + 1 : ℝ)) * (Q i j * log (rowM Q i)) =
          (d / (d + 1 : ℝ)) * (rowM Q i * log (rowM Q i)) := fun i => by
        rw [← Finset.mul_sum, ← Finset.sum_mul]; rfl
      rw [Finset.sum_congr rfl fun i _ => h1 i]
      unfold ent; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [Real.negMulLog]; ring
    have e3 : ∑ i, ∑ j, (d / (d + 1 : ℝ)) * (Q i j * log (colM Q j)) =
        -(d / (d + 1 : ℝ)) * ent (colM Q) := by
      rw [Finset.sum_comm]
      have h1 : ∀ j, ∑ i, (d / (d + 1 : ℝ)) * (Q i j * log (colM Q j)) =
          (d / (d + 1 : ℝ)) * (colM Q j * log (colM Q j)) := fun j => by
        rw [← Finset.mul_sum, ← Finset.sum_mul]; rfl
      rw [Finset.sum_congr rfl fun j _ => h1 j]
      unfold ent; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [Real.negMulLog]; ring
    have e4 : ∑ i, ∑ j, Q i j * log (Q i j) = -ent2 Q := by
      unfold ent2; simp only [Real.negMulLog, neg_mul, Finset.sum_neg_distrib, neg_neg]
    rw [e1, e2, e3, e4]; ring
  rw [hkl]
  unfold Phi
  field_simp
  ring

theorem sum_table (T : ι → κ → ℝ) (d : ℕ) (c : ℝ) (α : ι → ℝ) (β : κ → ℝ) :
    ∑ i, ∑ j, table T d c α β i j = obj T d α β / c := by
  unfold table obj; rw [Finset.sum_div]; simp_rw [Finset.sum_div]

omit [Fintype ι] [Fintype κ] in
theorem table_nonneg {T : ι → κ → ℝ} (hT : ∀ i j, 0 ≤ T i j) {d : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {α : ι → ℝ} {β : κ → ℝ} (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j) (i : ι) (j : κ) :
    0 ≤ table T d c α β i j :=
  div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (hα i) _) (hT i j)) (pow_nonneg (hβ j) _)) hc

theorem Allowed.table_pos {T Q : ι → κ → ℝ} (hT : ∀ i j, 0 ≤ T i j) (hQ : Allowed T Q)
    (d : ℕ) (i : ι) (j : κ) (hij : 0 < Q i j) :
    0 < table T d (obj T d (root d (rowM Q)) (root d (colM Q)))
      (root d (rowM Q)) (root d (colM Q)) i j := by
  have hZ := hQ.obj_pos hT d
  have ha : 0 < root d (rowM Q) i := Real.rpow_pos_of_pos (hij.trans_le (hQ.le_rowM i j)) _
  have hb : 0 < root d (colM Q) j := Real.rpow_pos_of_pos (hij.trans_le (hQ.le_colM i j)) _
  have := hQ.supp i j hij
  unfold table; positivity

/-- Gibbs' inequality for the identity (1): `D(Q ‖ P) ≥ 0`. -/
theorem Allowed.kl_nonneg {T Q : ι → κ → ℝ} (hT : ∀ i j, 0 ≤ T i j) (hQ : Allowed T Q)
    (d : ℕ) :
    0 ≤ kl Q (table T d (obj T d (root d (rowM Q)) (root d (colM Q)))
      (root d (rowM Q)) (root d (colM Q))) := by
  have hZ := hQ.obj_pos hT d
  refine Ports.kl_nonneg hQ.nonneg (table_nonneg hT hZ.le (fun i => Real.rpow_nonneg
    (hQ.rowM_nonneg i) _) (fun j => Real.rpow_nonneg (hQ.colM_nonneg j) _))
    (hQ.table_pos hT d) ?_
  rw [sum_table, div_self hZ.ne', hQ.sum_one]

/-- **Upper bound**: `Φ_T(Q) ≤ Δ log c_T` on the allowed face. -/
theorem Phi_le {T Q : ι → κ → ℝ} (hT : ∀ i j, 0 ≤ T i j) (hQ : Allowed T Q) (d : ℕ) :
    Phi T Q d ≤ ((d : ℝ) + 1) * log (normT T d) := by
  have hZ := hQ.obj_pos hT d
  have hZc : obj T d (root d (rowM Q)) (root d (colM Q)) ≤ normT T d :=
    obj_le_normT (root_mem_sph hQ.rowM_nonneg hQ.sum_rowM)
      (root_mem_sph hQ.colM_nonneg hQ.sum_colM)
  have hlog := Real.log_le_log hZ hZc
  have hkl := hQ.kl_nonneg hT d
  rw [Phi_eq hT hQ d]
  have hd : (0 : ℝ) ≤ (d : ℝ) + 1 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hlog hd, mul_nonneg hd hkl]

/-- The product-scaled table of a maximizing pair has marginals `α^Δ` and `β^Δ`. -/
theorem IsMaxPair.rowM_table {T : ι → κ → ℝ} {d : ℕ} {α : ι → ℝ} {β : κ → ℝ}
    (hT : ∀ i j, 0 ≤ T i j) (hd : 1 ≤ d) (hc : 0 < normT T d) (h : IsMaxPair T d α β)
    (i : ι) : rowM (table T d (normT T d) α β) i = α i ^ (d + 1) := by
  unfold rowM table
  rw [← Finset.sum_div]
  have e : ∑ j, α i ^ d * T i j * β j ^ d = α i ^ d * ∑ j, T i j * β j ^ d := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [e, h.row_eq hT hd hc i]
  field_simp
  ring

theorem IsMaxPair.colM_table {T : ι → κ → ℝ} {d : ℕ} {α : ι → ℝ} {β : κ → ℝ}
    (hT : ∀ i j, 0 ≤ T i j) (hd : 1 ≤ d) (hc : 0 < normT T d) (h : IsMaxPair T d α β)
    (j : κ) : colM (table T d (normT T d) α β) j = β j ^ (d + 1) := by
  unfold colM table
  rw [← Finset.sum_div, ← Finset.sum_mul, h.col_eq hT hd hc j]
  field_simp
  ring

/-- The table of a maximizing pair is allowed. -/
theorem IsMaxPair.allowed_table {T : ι → κ → ℝ} {d : ℕ} {α : ι → ℝ} {β : κ → ℝ}
    (hT : ∀ i j, 0 ≤ T i j) (hc : 0 < normT T d) (h : IsMaxPair T d α β) :
    Allowed T (table T d (normT T d) α β) where
  nonneg := table_nonneg hT hc.le h.1.1 h.2.1.1
  sum_one := by rw [sum_table, h.2.2, div_self hc.ne']
  supp i j hij := by
    rcases (hT i j).eq_or_lt with h0 | h0
    · exfalso; unfold table at hij; rw [← h0] at hij; simp at hij
    · exact h0

omit [Fintype ι] [Fintype κ] in
theorem kl_self (Q : ι → κ → ℝ) [Fintype ι] [Fintype κ] : kl Q Q = 0 := by
  unfold kl
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  by_cases h : Q i j = 0
  · rw [h]; simp
  · rw [div_self h, Real.log_one, mul_zero]

theorem IsMaxPair.root_rowM_table {T : ι → κ → ℝ} {d : ℕ} {α : ι → ℝ} {β : κ → ℝ}
    (hT : ∀ i j, 0 ≤ T i j) (hd : 1 ≤ d) (hc : 0 < normT T d) (h : IsMaxPair T d α β) :
    root d (rowM (table T d (normT T d) α β)) = α := by
  funext i
  unfold root
  rw [h.rowM_table hT hd hc i]
  exact Real.pow_rpow_inv_natCast (h.1.1 i) (Nat.succ_ne_zero d)

theorem IsMaxPair.root_colM_table {T : ι → κ → ℝ} {d : ℕ} {α : ι → ℝ} {β : κ → ℝ}
    (hT : ∀ i j, 0 ≤ T i j) (hd : 1 ≤ d) (hc : 0 < normT T d) (h : IsMaxPair T d α β) :
    root d (colM (table T d (normT T d) α β)) = β := by
  funext j
  unfold root
  rw [h.colM_table hT hd hc j]
  exact Real.pow_rpow_inv_natCast (h.2.1.1 j) (Nat.succ_ne_zero d)

/-- **Converse equality statement**: the table of a maximizing pair attains `Δ log c_T`. -/
theorem IsMaxPair.Phi_table {T : ι → κ → ℝ} {d : ℕ} {α : ι → ℝ} {β : κ → ℝ}
    (hT : ∀ i j, 0 ≤ T i j) (hd : 1 ≤ d) (hc : 0 < normT T d) (h : IsMaxPair T d α β) :
    Phi T (table T d (normT T d) α β) d = ((d : ℝ) + 1) * log (normT T d) := by
  have := Phi_eq hT (h.allowed_table hT hc) d
  rw [h.root_rowM_table hT hd hc, h.root_colM_table hT hd hc, h.2.2, kl_self] at this
  rw [this]; ring

/-- **Equality case** (01, line 37): an allowed table attains `Δ log c_T` iff it is the
product-scaled table of a maximizing pair. -/
theorem Phi_eq_max_iff {T Q : ι → κ → ℝ} (hT : ∀ i j, 0 ≤ T i j) {d : ℕ} (hd : 1 ≤ d)
    (hQ : Allowed T Q) :
    Phi T Q d = ((d : ℝ) + 1) * log (normT T d) ↔
      ∃ α β, IsMaxPair T d α β ∧ Q = table T d (normT T d) α β := by
  constructor
  · intro hPhi
    set α := root d (rowM Q)
    set β := root d (colM Q)
    have hZ := hQ.obj_pos hT d
    have hα : α ∈ Sph (d + 1) ι := root_mem_sph hQ.rowM_nonneg hQ.sum_rowM
    have hβ : β ∈ Sph (d + 1) κ := root_mem_sph hQ.colM_nonneg hQ.sum_colM
    have hZc : obj T d α β ≤ normT T d := obj_le_normT hα hβ
    have hlog := Real.log_le_log hZ hZc
    have hkl := hQ.kl_nonneg hT d
    rw [Phi_eq hT hQ d] at hPhi
    have hd' : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    have hkl0 : kl Q (table T d (obj T d α β) α β) = 0 := by
      nlinarith [mul_le_mul_of_nonneg_left hlog hd'.le, mul_nonneg hd'.le hkl]
    have hlogeq : log (obj T d α β) = log (normT T d) := by
      rw [hkl0, mul_zero, sub_zero] at hPhi
      exact mul_left_cancel₀ hd'.ne' hPhi
    have hZeq : obj T d α β = normT T d :=
      Real.log_injOn_pos (Set.mem_Ioi.2 hZ) (Set.mem_Ioi.2 (hZ.trans_le hZc)) hlogeq
    refine ⟨α, β, ⟨hα, hβ, hZeq⟩, ?_⟩
    rw [← hZeq]
    refine eq_of_kl_eq_zero hQ.nonneg (table_nonneg hT hZ.le hα.1 hβ.1) (hQ.table_pos hT d)
      ?_ hkl0
    rw [sum_table, div_self hZ.ne', hQ.sum_one]
  · rintro ⟨α, β, h, rfl⟩
    have hc : 0 < normT T d := by
      rcases (h.2.2 ▸ obj_nonneg hT d h.1.1 h.2.1.1 : 0 ≤ normT T d).eq_or_lt with h0 | h0
      · exfalso
        have := hQ.sum_one
        rw [sum_table, ← h0, div_zero] at this
        exact zero_ne_one this
      · exact h0
    exact h.Phi_table hT hd hc

end

end Potts.Hardness.Ports
