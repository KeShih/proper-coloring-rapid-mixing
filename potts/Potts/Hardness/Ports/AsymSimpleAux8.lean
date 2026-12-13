import Potts.Hardness.Ports.AsymSimpleAux7

/-! # Simplicity under the regular tilt, part 8: rounding and `typeSum_ge`

Round an allowed table `Q` to `F_n` with `Σ F_n = n` (floors plus the remainder in one
occupied cell), use the count table `Δ F_n`, and pass to the limit with continuity of `Φ_T`.
-/

open Finset Filter Topology
open scoped Classical

namespace Potts.Hardness.Ports.AsymSimple

open Potts.Hardness Potts.Hardness.Ports

noncomputable section

variable {ι : Type*} [Fintype ι] {n d : ℕ}

/-- The rounding of `n Q`: floors, with the remainder added to the cell `p₀`. -/
def roundT (Q : ι → ι → ℝ) (p₀ : ι × ι) (n : ℕ) (a b : ι) : ℕ :=
  ⌊(n : ℝ) * Q a b⌋₊ + if (a, b) = p₀ then n - ∑ a', ∑ b', ⌊(n : ℝ) * Q a' b'⌋₊ else 0

theorem sum_floor_le {Q : ι → ι → ℝ} (hQ0 : ∀ a b, 0 ≤ Q a b) (hQ1 : ∑ a, ∑ b, Q a b = 1)
    (n : ℕ) : ∑ a, ∑ b, ⌊(n : ℝ) * Q a b⌋₊ ≤ n := by
  have h : ((∑ a, ∑ b, ⌊(n : ℝ) * Q a b⌋₊ : ℕ) : ℝ) ≤ n := by
    push_cast
    calc ∑ a, ∑ b, (⌊(n : ℝ) * Q a b⌋₊ : ℝ) ≤ ∑ a, ∑ b, (n : ℝ) * Q a b :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
            Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (hQ0 a b))
      _ = n := by simp_rw [← Finset.mul_sum]; rw [hQ1, mul_one]
  exact_mod_cast h

theorem sum_roundT {Q : ι → ι → ℝ} (hQ0 : ∀ a b, 0 ≤ Q a b) (hQ1 : ∑ a, ∑ b, Q a b = 1)
    (p₀ : ι × ι) (n : ℕ) : ∑ a, ∑ b, roundT Q p₀ n a b = n := by
  unfold roundT
  simp_rw [Finset.sum_add_distrib]
  have h : ∑ a, ∑ b, (if (a, b) = p₀ then n - ∑ a', ∑ b', ⌊(n : ℝ) * Q a' b'⌋₊ else 0) =
      n - ∑ a', ∑ b', ⌊(n : ℝ) * Q a' b'⌋₊ := by
    rw [← Fintype.sum_prod_type (f := fun p : ι × ι =>
      if p = p₀ then n - ∑ a', ∑ b', ⌊(n : ℝ) * Q a' b'⌋₊ else 0)]
    simp
  rw [h]
  have := sum_floor_le hQ0 hQ1 n
  omega

theorem roundT_close {Q : ι → ι → ℝ} (hQ0 : ∀ a b, 0 ≤ Q a b) (hQ1 : ∑ a, ∑ b, Q a b = 1)
    (p₀ : ι × ι) (n : ℕ) (a b : ι) :
    |(roundT Q p₀ n a b : ℝ) - n * Q a b| ≤ (Fintype.card ι : ℝ) * Fintype.card ι + 1 := by
  have hfl := sum_floor_le hQ0 hQ1 n
  have hx : ∀ a b, 0 ≤ (n : ℝ) * Q a b := fun a b => mul_nonneg (Nat.cast_nonneg _) (hQ0 a b)
  have hrem : ((n - ∑ a', ∑ b', ⌊(n : ℝ) * Q a' b'⌋₊ : ℕ) : ℝ) ≤
      (Fintype.card ι : ℝ) * Fintype.card ι := by
    rw [Nat.cast_sub hfl]
    push_cast
    have e : (n : ℝ) = ∑ a', ∑ b', (n : ℝ) * Q a' b' := by
      simp_rw [← Finset.mul_sum]; rw [hQ1, mul_one]
    calc (n : ℝ) - ∑ a', ∑ b', (⌊(n : ℝ) * Q a' b'⌋₊ : ℝ)
        = ∑ a', ∑ b', ((n : ℝ) * Q a' b' - ⌊(n : ℝ) * Q a' b'⌋₊) := by
          have : ∑ a', ∑ b', ((n : ℝ) * Q a' b' - ⌊(n : ℝ) * Q a' b'⌋₊) =
              ∑ a', ∑ b', (n : ℝ) * Q a' b' - ∑ a', ∑ b', (⌊(n : ℝ) * Q a' b'⌋₊ : ℝ) := by
            simp_rw [Finset.sum_sub_distrib]
          rw [this, ← e]
      _ ≤ ∑ _a' : ι, ∑ _b' : ι, (1 : ℝ) :=
          Finset.sum_le_sum fun a' _ => Finset.sum_le_sum fun b' _ => by
            have := Nat.lt_floor_add_one ((n : ℝ) * Q a' b')
            linarith
      _ = _ := by simp
  have h1 := Nat.floor_le (hx a b)
  have h2 := Nat.lt_floor_add_one ((n : ℝ) * Q a b)
  unfold roundT
  push_cast
  rw [abs_le]
  split_ifs
  · push_cast at hrem ⊢
    constructor <;> nlinarith
  · constructor <;> nlinarith

theorem roundT_supp {T Q : ι → ι → ℝ} (hQ : Allowed T Q) {p₀ : ι × ι} (hp₀ : 0 < Q p₀.1 p₀.2)
    (n : ℕ) (a b : ι) (h : 0 < roundT Q p₀ n a b) : 0 < T a b := by
  unfold roundT at h
  split_ifs at h with hab
  · have : (a, b) = p₀ := hab
    subst this; exact hQ.supp _ _ hp₀
  · rw [add_zero, Nat.floor_pos] at h
    have : 0 < Q a b := by
      by_contra h'
      push Not at h'
      have : (n : ℝ) * Q a b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h'
      linarith
    exact hQ.supp a b this

theorem tendsto_poly_exp' (C : ℝ) (k : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => C * (n : ℝ) ^ k * Real.exp (-(a * n))) atTop (𝓝 0) := by
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop ha)
  have h2 := h1.const_mul (C / a ^ k)
  rw [mul_zero] at h2
  refine h2.congr fun n => ?_
  simp only [Function.comp_apply]
  rw [mul_pow]
  field_simp

/-- **Lower type bound** (01 (3), lower half). -/
theorem typeSum_ge (T : ι → ι → ℝ) (hT : ∀ i j, 0 ≤ T i j) (d : ℕ) (Q : ι → ι → ℝ)
    (hQ : Allowed T Q) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ((n * (d + 1)).factorial : ℝ) * Real.exp (n * (Phi T Q d - η)) ≤
      ∑ σ : Cfg n (d + 1), ∑ X : Fin n → ι, ∑ Y : Fin n → ι, ∏ s, T (X s.1) (Y (σ s).1) := by
  -- an occupied cell
  obtain ⟨p₀, hp₀⟩ : ∃ p₀ : ι × ι, 0 < Q p₀.1 p₀.2 := by
    by_contra h
    push Not at h
    have h0 : ∀ a b, Q a b = 0 := fun a b => le_antisymm (h (a, b)) (hQ.nonneg a b)
    have := hQ.sum_one
    simp [h0] at this
  set F : ℕ → ι → ι → ℕ := roundT Q p₀ with hFdef
  set N : ℕ → ι → ι → ℕ := fun n a b => (d + 1) * F n a b with hNdef
  set B0 : ℝ := (Fintype.card ι : ℝ) * Fintype.card ι + 1 with hB0
  -- the normalized tables converge to `Q`
  have htab : ∀ n : ℕ, 0 < n → ∀ a b, tTab n d (N n) a b = (F n a b : ℝ) / n := by
    intro n hn a b
    unfold tTab
    simp only [hNdef]
    push_cast
    have : (0 : ℝ) < n := by exact_mod_cast hn
    field_simp
  have hconv : Tendsto (fun n : ℕ => tTab n d (N n)) atTop (𝓝 Q) := by
    refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
    have hlim : Tendsto (fun n : ℕ => B0 / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat B0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun n : ℕ => Q a b - B0 / n)
      (h := fun n : ℕ => Q a b + B0 / n) ?_ ?_ ?_ ?_
    · simpa using (tendsto_const_nhds (x := Q a b)).sub hlim
    · simpa using (tendsto_const_nhds (x := Q a b)).add hlim
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hnR : (0 : ℝ) < n := by exact_mod_cast hn
      rw [htab n hn a b]
      have hc : |(F n a b : ℝ) - n * Q a b| ≤ B0 := roundT_close hQ.nonneg hQ.sum_one p₀ n a b
      rw [abs_le] at hc
      have h1 : (F n a b : ℝ) / n - Q a b = ((F n a b : ℝ) - n * Q a b) / n := by field_simp
      have h2 : -B0 / n ≤ ((F n a b : ℝ) - n * Q a b) / n :=
        div_le_div_of_nonneg_right (by linarith [hc.1]) hnR.le
      have h3 : -B0 / n = -(B0 / n) := neg_div _ _
      linarith
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hnR : (0 : ℝ) < n := by exact_mod_cast hn
      rw [htab n hn a b]
      have hc : |(F n a b : ℝ) - n * Q a b| ≤ B0 := roundT_close hQ.nonneg hQ.sum_one p₀ n a b
      rw [abs_le] at hc
      have h1 : (F n a b : ℝ) / n - Q a b = ((F n a b : ℝ) - n * Q a b) / n := by field_simp
      have h2 : ((F n a b : ℝ) - n * Q a b) / n ≤ B0 / n :=
        div_le_div_of_nonneg_right (by linarith [hc.2]) hnR.le
      linarith
  have hPhi : ∀ᶠ n : ℕ in atTop, Phi T Q d - η / 2 < Phi T (tTab n d (N n)) d :=
    (((continuous_Phi' T d).tendsto Q).comp hconv).eventually
      (lt_mem_nhds (by linarith))
  -- the polynomial factor is eventually below `e^{nη/2}`
  set K := Fintype.card ι + Fintype.card ι + 1 + Fintype.card ι * Fintype.card ι with hK
  set C : ℝ := (Real.exp 1 * ((d : ℝ) + 2)) ^ K with hC
  have hpolyE : ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ K ≤ Real.exp (n * (η / 2)) := by
    have := (tendsto_poly_exp' C K (a := η / 2) (by positivity)).eventually
      (gt_mem_nhds (zero_lt_one))
    filter_upwards [this] with n hn
    have hE := Real.exp_pos (-(η / 2 * n))
    rw [Real.exp_neg] at hn
    have hE' := Real.exp_pos (η / 2 * n)
    rw [mul_inv_lt_iff₀ hE', one_mul] at hn
    rw [mul_comm (n : ℝ)]
    exact hn.le
  filter_upwards [hPhi, hpolyE, eventually_gt_atTop 0] with n hPn hpE hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set L : ℕ := n * (d + 1) with hL
  -- support and total
  have hFsum : ∑ a, ∑ b, F n a b = n := sum_roundT hQ.nonneg hQ.sum_one p₀ n
  have hsupp : ∀ a b, 0 < N n a b → 0 < T a b := by
    intro a b h
    apply roundT_supp hQ hp₀ n a b
    simp only [hNdef] at h
    exact Nat.pos_of_mul_pos_left h
  have hTN : ∏ a, ∏ b, T a b ^ N n a b =
      Real.exp (∑ a, ∑ b, (N n a b : ℝ) * Real.log (T a b)) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun b _ => ?_
    rcases Nat.eq_zero_or_pos (N n a b) with h | h
    · simp [h]
    · rw [Real.exp_nat_mul, Real.exp_log (hsupp a b h)]
  -- the count bound
  have hcount := count_lower (d := d) (F n) hFsum
  have hweight := sum_weight_ge (n := n) (d := d) T hT (N n)
  have hident := entExp_eq (d := d) hn T (N n)
  set P := (∏ a, (Real.exp 1 * (((∑ b, F n a b : ℕ) : ℝ) + 1))) *
      (∏ b, (Real.exp 1 * (((∑ a, F n a b : ℕ) : ℝ) + 1))) *
      ((Real.exp 1 * (((n * (d + 1) : ℕ) : ℝ) + 1)) *
        (∏ a, ∏ b, (Real.exp 1 * ((((d + 1) * F n a b : ℕ) : ℝ) + 1)))) with hP
  have hP0 : 0 < P := by positivity
  -- bound on the polynomial factor
  have hrowle : ∀ a, ∑ b, F n a b ≤ n := fun a =>
    (Finset.single_le_sum (f := fun a => ∑ b, F n a b) (fun _ _ => Nat.zero_le _)
      (mem_univ a)).trans hFsum.le
  have hFle : ∀ a b, F n a b ≤ n := fun a b =>
    (Finset.single_le_sum (f := fun b => F n a b) (fun _ _ => Nat.zero_le _)
      (mem_univ b)).trans (hrowle a)
  have hcolle : ∀ b, ∑ a, F n a b ≤ n := fun b => by
    have h1 : ∑ a, F n a b ≤ ∑ b', ∑ a, F n a b' :=
      Finset.single_le_sum (f := fun b => ∑ a, F n a b) (fun _ _ => Nat.zero_le _) (mem_univ b)
    rw [Finset.sum_comm] at h1
    exact h1.trans hFsum.le
  set E : ℝ := Real.exp 1 * ((d : ℝ) + 2) * n with hE
  have hE0 : 0 ≤ E := by positivity
  have hfac : ∀ m : ℕ, m ≤ n * (d + 1) → Real.exp 1 * ((m : ℝ) + 1) ≤ E := by
    intro m hm
    have hm' : (m : ℝ) ≤ n * ((d : ℝ) + 1) := by exact_mod_cast hm
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [hE]
    have := Real.exp_pos 1
    nlinarith
  have hPle : P ≤ C * (n : ℝ) ^ K := by
    have hrow' : ∀ a, ∑ b, F n a b ≤ n * (d + 1) := fun a =>
      (hrowle a).trans (Nat.le_mul_of_pos_right n (Nat.succ_pos d))
    have hcol' : ∀ b, ∑ a, F n a b ≤ n * (d + 1) := fun b =>
      (hcolle b).trans (Nat.le_mul_of_pos_right n (Nat.succ_pos d))
    have hN' : ∀ a b, (d + 1) * F n a b ≤ n * (d + 1) := fun a b => by
      rw [mul_comm]; exact Nat.mul_le_mul_right _ (hFle a b)
    have h1 : ∏ a, (Real.exp 1 * (((∑ b, F n a b : ℕ) : ℝ) + 1)) ≤ E ^ Fintype.card ι := by
      rw [← Finset.card_univ, ← Finset.prod_const]
      exact Finset.prod_le_prod (fun a _ => by positivity) fun a _ => hfac _ (hrow' a)
    have h2 : ∏ b, (Real.exp 1 * (((∑ a, F n a b : ℕ) : ℝ) + 1)) ≤ E ^ Fintype.card ι := by
      rw [← Finset.card_univ, ← Finset.prod_const]
      exact Finset.prod_le_prod (fun b _ => by positivity) fun b _ => hfac _ (hcol' b)
    have h3 : Real.exp 1 * (((n * (d + 1) : ℕ) : ℝ) + 1) ≤ E := hfac _ le_rfl
    have h4 : ∏ a, ∏ b, (Real.exp 1 * ((((d + 1) * F n a b : ℕ) : ℝ) + 1)) ≤
        E ^ (Fintype.card ι * Fintype.card ι) := by
      rw [pow_mul, ← Finset.card_univ, ← Finset.prod_const]
      refine Finset.prod_le_prod (fun a _ => by positivity) fun a _ => ?_
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod (fun b _ => by positivity) fun b _ => hfac _ (hN' a b)
    calc P ≤ E ^ Fintype.card ι * E ^ Fintype.card ι * (E * E ^ (Fintype.card ι *
          Fintype.card ι)) := by
          rw [hP]
          gcongr
      _ = E ^ K := by rw [hK]; ring
      _ = C * (n : ℝ) ^ K := by rw [hE, hC, mul_pow]
  -- assemble
  have hmain : ((n * (d + 1)).factorial : ℝ) * Real.exp (n * Phi T (tTab n d (N n)) d) ≤
      P * ∑ σ : Cfg n (d + 1), ∑ X : Fin n → ι, ∑ Y : Fin n → ι,
        ∏ s, T (X s.1) (Y (σ s).1) := by
    rw [← hident, Real.exp_add, ← hTN, ← mul_assoc]
    calc ((n * (d + 1)).factorial : ℝ) * Real.exp (entExp n d (N n)) *
          ∏ a, ∏ b, T a b ^ N n a b
        ≤ (P * ∑ X : Fin n → ι, ∑ Y : Fin n → ι,
            (#{σ : Cfg n (d + 1) | ∀ a b, Ncnt σ X Y a b = (d + 1) * F n a b} : ℝ)) *
            ∏ a, ∏ b, T a b ^ N n a b :=
          mul_le_mul_of_nonneg_right hcount (Finset.prod_nonneg fun a _ =>
            Finset.prod_nonneg fun b _ => pow_nonneg (hT a b) _)
      _ = P * ((∑ X : Fin n → ι, ∑ Y : Fin n → ι,
            (#{σ : Cfg n (d + 1) | ∀ a b, Ncnt σ X Y a b = N n a b} : ℝ)) *
            ∏ a, ∏ b, T a b ^ N n a b) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hweight hP0.le
  have hexp : Real.exp (n * (Phi T Q d - η)) * Real.exp (n * (η / 2)) ≤
      Real.exp (n * Phi T (tTab n d (N n)) d) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    nlinarith
  have hPE : P ≤ Real.exp (n * (η / 2)) := hPle.trans hpE
  have hF0 : (0 : ℝ) < ((n * (d + 1)).factorial : ℝ) := by positivity
  have hS0 : 0 ≤ ∑ σ : Cfg n (d + 1), ∑ X : Fin n → ι, ∑ Y : Fin n → ι,
      ∏ s, T (X s.1) (Y (σ s).1) :=
    Finset.sum_nonneg fun σ _ => Finset.sum_nonneg fun X _ => Finset.sum_nonneg fun Y _ =>
      Finset.prod_nonneg fun s _ => hT _ _
  have hA0 := Real.exp_pos (n * (Phi T Q d - η))
  -- `L! e^{n(Φ-η)} P ≤ L! e^{n(Φ-η)} e^{nη/2} ≤ L! e^{nΦ_n} ≤ P Σ`
  have key : ((n * (d + 1)).factorial : ℝ) * Real.exp (n * (Phi T Q d - η)) * P ≤
      P * ∑ σ : Cfg n (d + 1), ∑ X : Fin n → ι, ∑ Y : Fin n → ι,
        ∏ s, T (X s.1) (Y (σ s).1) := by
    calc ((n * (d + 1)).factorial : ℝ) * Real.exp (n * (Phi T Q d - η)) * P
        ≤ ((n * (d + 1)).factorial : ℝ) * (Real.exp (n * (Phi T Q d - η)) *
            Real.exp (n * (η / 2))) := by
          rw [mul_assoc]; gcongr
      _ ≤ ((n * (d + 1)).factorial : ℝ) * Real.exp (n * Phi T (tTab n d (N n)) d) := by
          gcongr
      _ ≤ _ := hmain
  rw [mul_comm P] at key
  exact le_of_mul_le_mul_right key hP0

end

end Potts.Hardness.Ports.AsymSimple
