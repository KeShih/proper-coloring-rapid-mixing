import Potts.Hardness.Ports.PottsTable

/-!
# Layer (ii), §1: no maximizing phase is uniform

**Finite-dimensional.** PORTS.md §1, paragraph 2; 01 lines 46–50.

When `q < (1 - B) Δ` (`Δ = d + 1`, `r = 1 - B`), the uniform pair is not a maximizer
(`exists_sph_obj_gt_uniform`): with `z = e₀ - e₁` the unnormalized pair
`α = 1 + t z`, `β = 1 - t z` (that is `u = (1 + t z)^d`, `v = (1 - t z)^d`) beats the
uniform value for small `t > 0`. Writing `x = t²`, `P₀ = q (q - r)` and `S = Σ α^Δ`, the
comparison `P₀^Δ S^{2d} < q^{2d} (Σ α^d K β^d)^Δ` is reduced, by elementary polynomial
bounds, to `x Ψ(x) > 0` where `Ψ` is continuous with
`Ψ(0) = 2 d Δ (Δ r - q)`:
the second-order coefficient of the gain has the sign of `Δ r - q`, as in 01 line 48.
Hence (`IsMaxPair.Kt_nonuniform`) no maximizing pair has a constant left vector, since a
constant left vector forces a constant right vector by the maximizer equations.
-/

open Finset Filter Topology
open scoped Classical

namespace Potts.Hardness.Ports

noncomputable section

/-! ### Elementary polynomial bounds -/

/-- `(1+t)^n + (1-t)^n ≥ 2 + n(n-1) t²` and `(1+t)^n - (1-t)^n ≥ 2 n t` for `t ≥ 0`. -/
theorem binom_pair_ge (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    2 + (n : ℝ) * (n - 1) * t ^ 2 ≤ (1 + t) ^ n + (1 - t) ^ n ∧
      2 * (n : ℝ) * t ≤ (1 + t) ^ n - (1 - t) ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    have hk : (0 : ℝ) ≤ (k : ℝ) * (k - 1) := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · have : (1 : ℝ) ≤ k := by exact_mod_cast hk
        nlinarith
    have ef : (1 + t) ^ (k + 1) + (1 - t) ^ (k + 1) =
        ((1 + t) ^ k + (1 - t) ^ k) + t * ((1 + t) ^ k - (1 - t) ^ k) := by ring
    have eg : (1 + t) ^ (k + 1) - (1 - t) ^ (k + 1) =
        ((1 + t) ^ k - (1 - t) ^ k) + t * ((1 + t) ^ k + (1 - t) ^ k) := by ring
    have m2 := mul_le_mul_of_nonneg_left h2 ht
    have m1 := mul_le_mul_of_nonneg_left h1 ht
    push_cast
    constructor
    · rw [ef]; nlinarith
    · rw [eg]; nlinarith [mul_nonneg (mul_nonneg ht hk) (sq_nonneg t)]

/-- `(1+t)^n + (1-t)^n ≤ 2 + n(n-1) t² + 4^n t⁴` and `(1+t)^n - (1-t)^n ≤ 2 n t + 4^n t³`
for `0 ≤ t ≤ 1`. -/
theorem binom_pair_le (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 + t) ^ n + (1 - t) ^ n ≤ 2 + (n : ℝ) * (n - 1) * t ^ 2 + 4 ^ n * t ^ 4 ∧
      (1 + t) ^ n - (1 - t) ^ n ≤ 2 * (n : ℝ) * t + 4 ^ n * t ^ 3 := by
  induction n with
  | zero => constructor <;> norm_num <;> positivity
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    have ef : (1 + t) ^ (k + 1) + (1 - t) ^ (k + 1) =
        ((1 + t) ^ k + (1 - t) ^ k) + t * ((1 + t) ^ k - (1 - t) ^ k) := by ring
    have eg : (1 + t) ^ (k + 1) - (1 - t) ^ (k + 1) =
        ((1 + t) ^ k - (1 - t) ^ k) + t * ((1 + t) ^ k + (1 - t) ^ k) := by ring
    have m2 := mul_le_mul_of_nonneg_left h2 ht
    have m1 := mul_le_mul_of_nonneg_left h1 ht
    have hP : (0 : ℝ) ≤ 4 ^ k := by positivity
    have hk2 : (k : ℝ) ^ 2 ≤ 4 ^ k := by
      have h1 : (k : ℝ) ≤ 2 ^ k := by exact_mod_cast (Nat.lt_two_pow_self).le
      have : (4 : ℝ) ^ k = (2 ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [this]; exact pow_le_pow_left₀ (Nat.cast_nonneg k) h1 2
    have ht2 : t ^ 2 ≤ 1 := by nlinarith
    have ht3 : 0 ≤ t ^ 3 := by positivity
    have ht4 : 0 ≤ t ^ 4 := by positivity
    have ht53 : t ^ 5 ≤ t ^ 3 := by nlinarith
    have e4 : (4 : ℝ) ^ (k + 1) = 4 * 4 ^ k := by rw [pow_succ]; ring
    push_cast
    rw [e4]
    constructor
    · rw [ef]
      have : t * (2 * k * t + 4 ^ k * t ^ 3) = 2 * k * t ^ 2 + 4 ^ k * t ^ 4 := by ring
      nlinarith [mul_nonneg hP ht4]
    · rw [eg]
      have : t * (2 + k * (k - 1) * t ^ 2 + 4 ^ k * t ^ 4) =
          2 * t + k * (k - 1) * t ^ 3 + 4 ^ k * t ^ 5 := by ring
      have hkk : (k : ℝ) * (k - 1) ≤ k ^ 2 := by nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      nlinarith [mul_le_mul_of_nonneg_left ht53 hP, mul_le_mul_of_nonneg_right hkk ht3,
        mul_le_mul_of_nonneg_right hk2 ht3, mul_nonneg hP ht3]

/-- `(1 - x)^n ≤ 1 - n x + n² x²` for `0 ≤ x ≤ 1`. -/
theorem one_sub_pow_le (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    (1 - x) ^ n ≤ 1 - n * x + (n : ℝ) ^ 2 * x ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : (1 - x) ^ (k + 1) ≤ (1 - k * x + (k : ℝ) ^ 2 * x ^ 2) * (1 - x) := by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_right ih (by linarith)
    push_cast
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (k : ℝ)) (sq_nonneg x)) hx, sq_nonneg x,
      mul_nonneg hk (sq_nonneg x)]

/-- `(1 + y)^n ≤ 1 + n y + 4^n y²` for `0 ≤ y ≤ 1`. -/
theorem one_add_pow_le (n : ℕ) {y : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    (1 + y) ^ n ≤ 1 + n * y + 4 ^ n * y ^ 2 := by
  induction n with
  | zero => simp; positivity
  | succ k ih =>
    have h1 : (1 + y) ^ (k + 1) ≤ (1 + k * y + 4 ^ k * y ^ 2) * (1 + y) := by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_right ih (by linarith)
    have hP : (0 : ℝ) ≤ 4 ^ k := by positivity
    have hk : (k : ℝ) ≤ 4 ^ k := by
      have : (k : ℝ) ≤ 2 ^ k := by exact_mod_cast (Nat.lt_two_pow_self).le
      have h2 : (2 : ℝ) ^ k ≤ 4 ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
      linarith
    have hy32 : y ^ 3 ≤ y ^ 2 := by nlinarith
    have e4 : (4 : ℝ) ^ (k + 1) = 4 * 4 ^ k := by rw [pow_succ]; ring
    push_cast
    rw [e4]
    nlinarith [mul_le_mul_of_nonneg_left hy32 hP, mul_le_mul_of_nonneg_right hk (sq_nonneg y),
      sq_nonneg y]

/-! ### The perturbation witness -/

/-- The function `Ψ` (with `Q = q`, `D = d`, `r = 1 - B`). -/
def psiFun (Q D r : ℝ) (d : ℕ) (x : ℝ) : ℝ :=
  (D + 1) * (2 * Q * D * (D - 1) + 2 * r * D - 2 * r * D ^ 2 * x) -
    (Q - r) * (2 * D * ((D + 1) * D + 4 ^ (d + 1) * x) +
      4 ^ (2 * d) * x * ((D + 1) * D + 4 ^ (d + 1) * x) ^ 2 / Q)

/-- The relative excess `y` of `Σ α^Δ` over `q`. -/
def yFun (Q D : ℝ) (d : ℕ) (x : ℝ) : ℝ := ((D + 1) * D * x + 4 ^ (d + 1) * x ^ 2) / Q

theorem psiFun_zero (Q D r : ℝ) (d : ℕ) :
    psiFun Q D r d 0 = 2 * D * (D + 1) * (r * (D + 1) - Q) := by
  unfold psiFun; ring

/-- The second-order coefficient at the uniform point has the sign of `Δ r - q`
(01 line 48): for `d ≥ 1`, `Ψ(0) > 0 ↔ q < r (d + 1)`. -/
theorem psiFun_zero_pos_iff {Q D r : ℝ} (hD : 0 < D) (d : ℕ) :
    0 < psiFun Q D r d 0 ↔ Q < r * (D + 1) := by
  rw [psiFun_zero]
  have h : 0 < 2 * D * (D + 1) := by positivity
  constructor
  · intro h1
    by_contra h2; push Not at h2
    have : 2 * D * (D + 1) * (r * (D + 1) - Q) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos h.le (by linarith)
    linarith
  · intro h1
    exact mul_pos h (by linarith)

/-- The key algebraic identity: `(D+1) W - P₀ (2 D y + 4^{2d} y²) = x Ψ(x)`. -/
theorem psiFun_identity {Q D r : ℝ} (hQ : Q ≠ 0) (d : ℕ) (x : ℝ) :
    (D + 1) * ((2 * Q * D * (D - 1) + 2 * r * D) * x - 2 * r * D ^ 2 * x ^ 2) -
      Q * (Q - r) * (2 * D * yFun Q D d x + 4 ^ (2 * d) * yFun Q D d x ^ 2) =
      x * psiFun Q D r d x := by
  unfold psiFun yFun
  field_simp

variable {q : ℕ} {B : ℝ} {d : ℕ}

/-- The objective at a pair of constant unit vectors: `q^{2d} obj^Δ = (q (q - r))^Δ`. -/
theorem obj_pow_of_const {α β : Fin q → ℝ} (hq : 1 ≤ q) (hα : α ∈ Sph (d + 1) (Fin q))
    (hβ : β ∈ Sph (d + 1) (Fin q)) (hαc : ∀ a b, α a = α b) (hβc : ∀ a b, β a = β b) :
    (q : ℝ) ^ (2 * d) * obj (Kt q B) d α β ^ (d + 1) = ((q : ℝ) * (q - (1 - B))) ^ (d + 1) := by
  set a0 : Fin q := ⟨0, by omega⟩
  have hsα : (q : ℝ) * α a0 ^ (d + 1) = 1 := by
    rw [← hα.2]; simp [hαc _ a0, Finset.sum_const]
  have hsβ : (q : ℝ) * β a0 ^ (d + 1) = 1 := by
    rw [← hβ.2]; simp [hβc _ a0, Finset.sum_const]
  have hobj : obj (Kt q B) d α β = q * (q - (1 - B)) * (α a0 ^ d * β a0 ^ d) := by
    rw [obj_Kt]; simp only [hαc _ a0, hβc _ a0, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]; ring
  have e1 : (α a0 ^ d) ^ (d + 1) = (α a0 ^ (d + 1)) ^ d := by
    rw [← pow_mul, ← pow_mul, mul_comm]
  have e2 : (β a0 ^ d) ^ (d + 1) = (β a0 ^ (d + 1)) ^ d := by
    rw [← pow_mul, ← pow_mul, mul_comm]
  have key : (q : ℝ) ^ (2 * d) * ((α a0 ^ d) ^ (d + 1) * (β a0 ^ d) ^ (d + 1)) = 1 := by
    rw [e1, e2, two_mul, pow_add]
    calc (q : ℝ) ^ d * (q : ℝ) ^ d * ((α a0 ^ (d + 1)) ^ d * (β a0 ^ (d + 1)) ^ d)
        = ((q : ℝ) * α a0 ^ (d + 1)) ^ d * ((q : ℝ) * β a0 ^ (d + 1)) ^ d := by
          rw [mul_pow, mul_pow]; ring
      _ = 1 := by rw [hsα, hsβ, one_pow, one_mul]
  rw [hobj, mul_pow ((q : ℝ) * (q - (1 - B))) (α a0 ^ d * β a0 ^ d) (d + 1),
    mul_pow (α a0 ^ d) (β a0 ^ d) (d + 1), mul_left_comm, key, mul_one]

set_option maxHeartbeats 1000000 in
/-- **The uniform point is not a maximizer** when `q < (1 - B) Δ` (01 lines 46–50): there is
a pair of unit vectors whose objective beats the uniform value `(q (q - r))^Δ / q^{2d}`. -/
theorem exists_sph_obj_gt_uniform (hq : 2 ≤ q) (hB : 0 ≤ B) (hd : 1 ≤ d)
    (hqΔ : (q : ℝ) < (1 - B) * (d + 1)) :
    ∃ α β, α ∈ Sph (d + 1) (Fin q) ∧ β ∈ Sph (d + 1) (Fin q) ∧
      ((q : ℝ) * (q - (1 - B))) ^ (d + 1) <
        (q : ℝ) ^ (2 * d) * obj (Kt q B) d α β ^ (d + 1) := by
  have hQ2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hD1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hQ0 : (0 : ℝ) < q := by linarith
  have hr : 0 < 1 - B := by
    by_contra hcon; push Not at hcon
    have : (1 - B) * ((d : ℝ) + 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hcon (by positivity)
    linarith
  have hQr : 0 < (q : ℝ) - (1 - B) := by linarith
  -- Step 1: choose `t`.
  have hΨ0 : 0 < psiFun q d (1 - B) d 0 := by
    rw [psiFun_zero]
    apply mul_pos (mul_pos (mul_pos two_pos (by linarith)) (by linarith))
    linarith
  have hcΨ : Continuous fun t : ℝ => psiFun q d (1 - B) d (t ^ 2) := by
    unfold psiFun; fun_prop
  have hcy : Continuous fun t : ℝ => yFun q d d (t ^ 2) := by
    unfold yFun; fun_prop
  have ev1 : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < psiFun q d (1 - B) d (t ^ 2) :=
    (hcΨ.tendsto' 0 (psiFun q d (1 - B) d 0) (by norm_num)).eventually (lt_mem_nhds hΨ0)
  have ev2 : ∀ᶠ t in 𝓝 (0 : ℝ), yFun q d d (t ^ 2) < 1 :=
    (hcy.tendsto' 0 0 (by simp [yFun])).eventually (gt_mem_nhds one_pos)
  have ev3 : ∀ᶠ t in 𝓝 (0 : ℝ), t < 1 := gt_mem_nhds one_pos
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (ev1.and (ev2.and ev3))
  have ht0 : 0 < ε / 2 := by positivity
  obtain ⟨hΨt, hyt, ht1⟩ := hball (show dist (ε / 2) 0 < ε by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht0]; linarith)
  set t := ε / 2 with ht_def
  set x := t ^ 2 with hx_def
  have hx0 : 0 < x := by rw [hx_def]; positivity
  have hx1 : x ≤ 1 := by rw [hx_def]; nlinarith
  -- Step 2: the perturbed vectors and their power sums.
  set a₀ : Fin q := ⟨0, by omega⟩
  set a₁ : Fin q := ⟨1, by omega⟩
  have hne : a₀ ≠ a₁ := by simp [a₀, a₁, Fin.ext_iff]
  have hsum3 : ∀ X Y Z : ℝ,
      ∑ a, (if a = a₀ then X else if a = a₁ then Y else Z) = X + Y + ((q : ℝ) - 2) * Z := by
    intro X Y Z
    have e : ∀ a, (if a = a₀ then X else if a = a₁ then Y else Z) =
        Z + (if a = a₀ then X - Z else 0) + (if a = a₁ then Y - Z else 0) := by
      intro a
      by_cases h1 : a = a₀
      · rw [if_pos h1, if_pos h1, if_neg (by rw [h1]; exact hne)]; ring
      · by_cases h2 : a = a₁
        · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2]; ring
        · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]; ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  set u : Fin q → ℝ := fun a => if a = a₀ then 1 + t else if a = a₁ then 1 - t else 1
  set v : Fin q → ℝ := fun a => if a = a₀ then 1 - t else if a = a₁ then 1 + t else 1
  have hu0 : ∀ a, 0 ≤ u a := fun a => by
    simp only [u]; split_ifs <;> linarith
  have hv0 : ∀ a, 0 ≤ v a := fun a => by
    simp only [v]; split_ifs <;> linarith
  have hupow : ∀ k : ℕ, ∑ a, u a ^ k = (1 + t) ^ k + (1 - t) ^ k + ((q : ℝ) - 2) := by
    intro k
    have := hsum3 ((1 + t) ^ k) ((1 - t) ^ k) 1
    rw [mul_one] at this
    rw [← this]
    exact Finset.sum_congr rfl fun a _ => by simp only [u]; split_ifs <;> simp
  have hvpow : ∀ k : ℕ, ∑ a, v a ^ k = (1 + t) ^ k + (1 - t) ^ k + ((q : ℝ) - 2) := by
    intro k
    have := hsum3 ((1 - t) ^ k) ((1 + t) ^ k) 1
    rw [mul_one] at this
    rw [show (1 + t) ^ k + (1 - t) ^ k + ((q : ℝ) - 2) =
      (1 - t) ^ k + (1 + t) ^ k + ((q : ℝ) - 2) by ring, ← this]
    exact Finset.sum_congr rfl fun a _ => by simp only [v]; split_ifs <;> simp
  have huv : ∑ a, u a ^ d * v a ^ d = 2 * (1 - x) ^ d + ((q : ℝ) - 2) := by
    have := hsum3 ((1 - x) ^ d) ((1 - x) ^ d) 1
    rw [mul_one] at this
    rw [show 2 * (1 - x) ^ d + ((q : ℝ) - 2) = (1 - x) ^ d + (1 - x) ^ d + ((q : ℝ) - 2) by ring,
      ← this]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [u, v]
    split_ifs
    · rw [← mul_pow, hx_def]; congr 1; ring
    · rw [← mul_pow, hx_def]; congr 1; ring
    · simp
  -- Step 3: the bounds.
  obtain ⟨hF, -⟩ := binom_pair_ge d ht0.le
  obtain ⟨hH, -⟩ := binom_pair_le (d + 1) ht0.le ht1.le
  have hG := one_sub_pow_le d hx0.le hx1
  set F := (1 + t) ^ d + (1 - t) ^ d with hF_def
  set H := (1 + t) ^ (d + 1) + (1 - t) ^ (d + 1) with hH_def
  set P₀ : ℝ := q * (q - (1 - B)) with hP₀_def
  set W : ℝ := (2 * q * d * (d - 1) + 2 * (1 - B) * d) * x - 2 * (1 - B) * d ^ 2 * x ^ 2
    with hW_def
  set y := yFun q d d x with hy_def
  set P := obj (Kt q B) d u v with hP_def
  set S := H + ((q : ℝ) - 2) with hS_def
  have ht4 : t ^ 4 = x ^ 2 := by rw [hx_def]; ring
  have hP : P = (F + ((q : ℝ) - 2)) ^ 2 - (1 - B) * (2 * (1 - x) ^ d + ((q : ℝ) - 2)) := by
    rw [hP_def, obj_Kt, hupow, hvpow, huv, hF_def]; ring
  have hA0 : (q : ℝ) + d * (d - 1) * x ≤ F + ((q : ℝ) - 2) := by
    have : (2 : ℝ) + d * (d - 1) * t ^ 2 ≤ F := hF
    rw [← hx_def] at this; linarith
  have hdd : (0 : ℝ) ≤ d * (d - 1) := by nlinarith
  have hPW : P₀ + W ≤ P := by
    rw [hP]
    have h1 : ((q : ℝ) + d * (d - 1) * x) ^ 2 ≤ (F + ((q : ℝ) - 2)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hA0 2
    have h2 : (1 - B) * (2 * (1 - x) ^ d + ((q : ℝ) - 2)) ≤
        (1 - B) * (2 * (1 - d * x + (d : ℝ) ^ 2 * x ^ 2) + ((q : ℝ) - 2)) :=
      mul_le_mul_of_nonneg_left (by linarith) hr.le
    have h3 : (0 : ℝ) ≤ (d * (d - 1) * x) ^ 2 := sq_nonneg _
    rw [hP₀_def, hW_def]
    linarith
  have hy0 : 0 ≤ y := by
    rw [hy_def]; unfold yFun
    have : 0 ≤ ((d : ℝ) + 1) * d * x + 4 ^ (d + 1) * x ^ 2 := by
      have := hx0.le; positivity
    exact div_nonneg this hQ0.le
  have hS : S ≤ (q : ℝ) * (1 + y) := by
    have h1 : H ≤ 2 + ((d + 1 : ℕ) : ℝ) * (((d + 1 : ℕ) : ℝ) - 1) * t ^ 2 +
        4 ^ (d + 1) * t ^ 4 := hH
    rw [ht4, ← hx_def] at h1
    push_cast at h1
    have h2 : (q : ℝ) * (1 + y) = q + (((d : ℝ) + 1) * d * x + 4 ^ (d + 1) * x ^ 2) := by
      rw [hy_def]; unfold yFun; field_simp
    rw [h2, hS_def]
    have e : ((d : ℝ) + 1) * ((d : ℝ) + 1 - 1) * x = ((d : ℝ) + 1) * d * x := by ring
    linarith
  have hSpos : 0 < S := by
    have h1 := pow_pos (show (0 : ℝ) < 1 + t by linarith) (d + 1)
    have h2 := pow_pos (show (0 : ℝ) < 1 - t by linarith) (d + 1)
    rw [hS_def, hH_def]; linarith
  -- the key strict inequality
  have hkey : P₀ * (2 * d * y + 4 ^ (2 * d) * y ^ 2) < (d + 1) * W := by
    have hid := psiFun_identity (r := 1 - B) (D := (d : ℝ)) hQ0.ne' d x
    rw [← hy_def] at hid
    have : 0 < x * psiFun q d (1 - B) d x := mul_pos hx0 hΨt
    rw [hP₀_def, hW_def]
    linarith
  have hP₀pos : 0 < P₀ := by rw [hP₀_def]; exact mul_pos hQ0 hQr
  have hWpos : 0 < W := by
    have h1 : 0 ≤ P₀ * (2 * d * y + 4 ^ (2 * d) * y ^ 2) :=
      mul_nonneg hP₀pos.le (by have := hy0; positivity)
    by_contra hcon; push Not at hcon
    have : ((d : ℝ) + 1) * W ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hcon
    linarith
  -- Step 4: the normalized pair.
  have hSu : ∑ a, u a ^ (d + 1) = S := by rw [hupow, hS_def, hH_def]
  have hSv : ∑ a, v a ^ (d + 1) = S := by rw [hvpow, hS_def, hH_def]
  have hlam : rnorm (d + 1) u ^ (d + 1) = S := by rw [rnorm_pow (Nat.succ_ne_zero d) hu0, hSu]
  have hmu : rnorm (d + 1) v ^ (d + 1) = S := by rw [rnorm_pow (Nat.succ_ne_zero d) hv0, hSv]
  have hlam0 : rnorm (d + 1) u ≠ 0 := by
    intro h0; rw [h0, zero_pow (Nat.succ_ne_zero d)] at hlam; linarith
  have hmu0 : rnorm (d + 1) v ≠ 0 := by
    intro h0; rw [h0, zero_pow (Nat.succ_ne_zero d)] at hmu; linarith
  refine ⟨(rnorm (d + 1) u)⁻¹ • u, (rnorm (d + 1) v)⁻¹ • v,
    inv_smul_mem_sph (Nat.succ_ne_zero d) hu0 hlam0, inv_smul_mem_sph (Nat.succ_ne_zero d) hv0 hmu0,
    ?_⟩
  have hobj' : obj (Kt q B) d ((rnorm (d + 1) u)⁻¹ • u) ((rnorm (d + 1) v)⁻¹ • v) ^ (d + 1) =
      P ^ (d + 1) / (S ^ d * S ^ d) := by
    rw [obj_smul, ← hP_def]
    have e1 : (((rnorm (d + 1) u)⁻¹) ^ d) ^ (d + 1) = (S ^ d)⁻¹ := by
      rw [inv_pow, inv_pow, ← pow_mul, mul_comm, pow_mul, hlam]
    have e2 : (((rnorm (d + 1) v)⁻¹) ^ d) ^ (d + 1) = (S ^ d)⁻¹ := by
      rw [inv_pow, inv_pow, ← pow_mul, mul_comm, pow_mul, hmu]
    rw [mul_pow, mul_pow, e1, e2]
    field_simp
  rw [hobj', ← mul_div_assoc, lt_div_iff₀ (mul_pos (pow_pos hSpos d) (pow_pos hSpos d))]
  -- Step 5: the chain of inequalities.
  have hS2 : S ^ d * S ^ d ≤ (q : ℝ) ^ (2 * d) * (1 + 2 * d * y + 4 ^ (2 * d) * y ^ 2) := by
    have h1 : S ^ d * S ^ d ≤ ((q : ℝ) * (1 + y)) ^ (2 * d) := by
      rw [← pow_add, ← two_mul]; exact pow_le_pow_left₀ hSpos.le hS _
    have h2 := one_add_pow_le (2 * d) hy0 hyt.le
    rw [mul_pow] at h1
    push_cast at h2
    calc S ^ d * S ^ d ≤ (q : ℝ) ^ (2 * d) * (1 + y) ^ (2 * d) := h1
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hBern : P₀ ^ (d + 1) + (d + 1) * P₀ ^ d * W ≤ P ^ (d + 1) := by
    have h1 := pow_add_mul_le_add_pow hP₀pos.le (by linarith : 0 ≤ 2 * P₀ + W) (d + 1)
    simp only [Nat.add_sub_cancel] at h1
    push_cast at h1
    exact h1.trans (pow_le_pow_left₀ (by linarith) hPW _)
  have hP₀d : 0 < P₀ ^ d := pow_pos hP₀pos d
  calc P₀ ^ (d + 1) * (S ^ d * S ^ d)
      ≤ P₀ ^ (d + 1) * ((q : ℝ) ^ (2 * d) * (1 + 2 * d * y + 4 ^ (2 * d) * y ^ 2)) :=
        mul_le_mul_of_nonneg_left hS2 (pow_pos hP₀pos _).le
    _ = (q : ℝ) ^ (2 * d) * (P₀ ^ (d + 1) + P₀ ^ d * (P₀ * (2 * d * y + 4 ^ (2 * d) * y ^ 2))) := by
        ring
    _ < (q : ℝ) ^ (2 * d) * (P₀ ^ (d + 1) + P₀ ^ d * ((d + 1) * W)) :=
        mul_lt_mul_of_pos_left (by have := mul_lt_mul_of_pos_left hkey hP₀d; linarith)
          (pow_pos hQ0 _)
    _ ≤ (q : ℝ) ^ (2 * d) * P ^ (d + 1) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith [show P₀ ^ d * ((d + 1) * W) = (d + 1) * P₀ ^ d * W by ring]

/-- **No maximizing pair is uniform** (01 line 46): its left vector is nonconstant. -/
theorem IsMaxPair.Kt_nonuniform {α β : Fin q → ℝ} (hq : 2 ≤ q) (hB : 0 ≤ B) (hd : 1 ≤ d)
    (hqΔ : (q : ℝ) < (1 - B) * (d + 1)) (h : IsMaxPair (Kt q B) d α β) :
    ∃ a b, α a ≠ α b := by
  by_contra hcon
  push Not at hcon
  have hc := normT_Kt_pos (B := B) hq hd
  set a0 : Fin q := ⟨0, by omega⟩
  have e : ∀ b, ∑ a', α a' ^ d * Kt q B a' b = α a0 ^ d * (q - (1 - B)) := by
    intro b
    rw [← Kt_row_sum b, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a' _ => by rw [hcon a' a0]; unfold Kt; rw [K_comm]
  have hβc : ∀ a b, β a = β b := by
    intro a b
    have h1 := h.col_eq (Kt_nonneg hB) hd hc a
    have h2 := h.col_eq (Kt_nonneg hB) hd hc b
    rw [e] at h1 h2
    exact mul_left_cancel₀ hc.ne' (h1.symm.trans h2)
  obtain ⟨α', β', hα', hβ', hgt⟩ := exists_sph_obj_gt_uniform hq hB hd hqΔ
  have hunif := obj_pow_of_const (B := B) (by omega) h.1 h.2.1 hcon hβc
  have hle : obj (Kt q B) d α' β' ≤ obj (Kt q B) d α β := h.2.2 ▸ obj_le_normT hα' hβ'
  have h0 : 0 ≤ obj (Kt q B) d α' β' := obj_nonneg (Kt_nonneg hB) d hα'.1 hβ'.1
  have hpow := pow_le_pow_left₀ h0 hle (d + 1)
  have hq0 : (0 : ℝ) ≤ (q : ℝ) ^ (2 * d) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hpow hq0]

end

end Potts.Hardness.Ports
