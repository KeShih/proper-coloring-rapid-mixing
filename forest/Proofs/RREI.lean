import Proofs.RREIExp

/-! Entropic independence at every set of free sites, from the variance bound for sums
of one-site functions and the bounded increase of point probabilities. The marginal
densities are split at 2. Small ratios use exponential moments. Large ratios use the
point bound directly. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset Function
namespace Forest.RR.EI

open Forest.Low (op redraw_nn redraw_row redraw_bal)

variable {n q : ℕ} {W : Weight n q}

/-! ### Scalar inequalities -/

theorem young {a : ℝ} (ha : 0 ≤ a) (s : ℝ) : a * s ≤ xlog a - a + Real.exp s := by
  unfold xlog
  rcases ha.eq_or_lt with rfl | h0
  · simpa using (Real.exp_pos s).le
  have h1 := Real.add_one_le_exp (s - Real.log a)
  rw [Real.exp_sub, Real.exp_log h0, le_div_iff₀ h0] at h1
  linarith

theorem kl_split {x : ℝ} (hx : 0 ≤ x) :
    xlog x - x + 1 ≤ (x-1) * min (x-1) 1 + x * Real.log (max 1 (x/2)) := by
  unfold xlog
  rcases hx.eq_or_lt with rfl | h0
  · norm_num
  rcases le_total x 2 with h2 | h2
  · rw [min_eq_left (by linarith), max_eq_left (by linarith), Real.log_one]
    have := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos h0) hx
    linarith
  · rw [min_eq_right (by linarith), max_eq_right (by linarith),
      Real.log_div h0.ne' (by norm_num)]
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    nlinarith

theorem min_sq (s : ℝ) : (min s 1)^2 ≤ s * min s 1 := by
  rcases le_total s 1 with h | h
  · rw [min_eq_left h, sq]
  · rw [min_eq_right h]; linarith

theorem max_half {r : ℝ} : max 1 (r/2) - 1 ≤ (r-1) * min (r-1) 1 / 2 := by
  rcases le_total r 2 with h | h
  · rw [max_eq_left (by linarith), min_eq_left (by linarith)]
    nlinarith [sq_nonneg (r-1)]
  · rw [max_eq_right (by linarith), min_eq_right (by linarith)]
    linarith

theorem xlog_mul {m s : ℝ} (hm : 0 < m) (hs : 0 ≤ s) :
    xlog (m * s) = m * xlog s + xlog m * s := by
  unfold xlog
  rcases hs.eq_or_lt with rfl | h0
  · simp
  · rw [Real.log_mul hm.ne' h0.ne']; ring

/-- The entropy variational inequality for a density f. -/
theorem ent_var (hW : ∀ x, 0 ≤ W x) (U : Finset (Fin n)) {x : Coloring n q} (hx : 0 < W x)
    {f : Weight n q} (hf : ∀ y, 0 ≤ f y) (h1 : av W U f x = 1) (g : Weight n q) :
    av W U (fun y => f y * g y) x ≤
      av W U (fun y => xlog (f y)) x + Real.log (av W U (fun y => Real.exp (g y)) x) := by
  set Z := av W U (fun y => Real.exp (g y)) x with hZ
  have hZ0 : 0 < Z := av_pos hW (fun z => (Real.exp_pos _).le) hx (agree_refl _ _)
    (Real.exp_pos _)
  have key : av W U (fun y => f y * g y) x ≤ av W U (fun y =>
      (xlog (f y) - f y) + (Real.log Z * f y + Z⁻¹ * Real.exp (g y))) x := by
    refine av_mono hW fun y _ _ => ?_
    have := young (hf y) (g y - Real.log Z)
    rw [Real.exp_sub, Real.exp_log hZ0, div_eq_inv_mul] at this
    linarith
  rw [av_add, av_add, av_sub, av_smul, av_smul, h1, ← hZ, inv_mul_cancel₀ hZ0.ne'] at key
  linarith

section
variable {J : Fin n → Fin n → ℝ} {T K b L : ℝ} (h : Local W J T K b L)
include h

/-- The point bound, applied to the free sites one after the other. -/
theorem prod_dom {U : Finset (Fin n)} {x : Coloring n q} (hx : 0 < W x)
    {φ : Fin n → Fin q → ℝ} (hφ : ∀ i a, 1 ≤ φ i a) (V : Finset (Fin n)) : V ⊆ U →
    av W U (fun z => ∏ i ∈ V, φ i (z i)) x ≤
      ∏ i ∈ V, (1 + K * av W U (fun z => φ i (z i) - 1) x) := by
  induction V using Finset.induction_on with
  | empty => intro _; simp only [prod_empty]; exact (av_one h.nn U hx 1).le
  | insert i V hi ih =>
    intro hU
    have hiU : i ∈ U := hU (mem_insert_self i V)
    have hP : ∀ z : Coloring n q, 0 ≤ ∏ j ∈ V, φ j (z j) := fun z =>
      prod_nonneg fun j _ => zero_le_one.trans (hφ j _)
    have h0 : 0 ≤ av W {i} (fun z => φ i (z i) - 1) x :=
      av_nn h.nn _ (fun z => sub_nonneg.mpr (hφ i _)) x
    rw [prod_insert hi, ← av_av h.nn (singleton_subset_iff.mpr hiU)]
    have h1 : av W U (av W {i} fun z => ∏ j ∈ insert i V, φ j (z j)) x ≤
        av W U (fun z => (1 + K * av W U (fun z => φ i (z i) - 1) x) *
          ∏ j ∈ V, φ j (z j)) x := by
      refine av_mono h.nn fun z hz hxz => ?_
      have e : av W {i} (fun z => ∏ j ∈ insert i V, φ j (z j)) z =
          (∏ j ∈ V, φ j (z j)) * av W {i} (fun w => φ i (w i)) z := by
        rw [← av_mul_const {i} (g := fun w => ∏ j ∈ V, φ j (w j))]
        · congr 1; funext w; rw [prod_insert hi, mul_comm]
        · intro w hw
          refine prod_congr rfl fun j hj => ?_
          rw [hw j (by rw [mem_singleton]; rintro rfl; exact hi hj)]
      rw [e, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (hP z)
      have h2 := dom_site h hx hz hxz hiU (φ := fun a => φ i a - 1)
        fun a => sub_nonneg.mpr (hφ i a)
      rw [av_sub, av_one h.nn {i} hz] at h2
      linarith
    refine h1.trans ?_
    rw [av_smul]
    have hK0 : 0 ≤ K * av W U (fun z => φ i (z i) - 1) x :=
      (av_nn h.nn {i} (fun z => sub_nonneg.mpr (hφ i _)) x).trans
        (dom_site h hx hx (agree_refl _ _) hiU (φ := fun a => φ i a - 1)
          fun a => sub_nonneg.mpr (hφ i a))
    exact mul_le_mul_of_nonneg_left (ih ((subset_insert i V).trans hU)) (by linarith)

/-- Entropic independence for a density under one conditional law. -/
theorem ei_unit (hT : 1 ≤ T) (hK : 1 ≤ K) {U : Finset (Fin n)} {x : Coloring n q}
    (hx : 0 < W x) {f : Weight n q} (hf : ∀ y, 0 ≤ f y) (h1 : av W U f x = 1) :
    ∑ i ∈ U, av W U (fun z => xlog (av W (U.erase i) f z)) x ≤
      eiCost T K * av W U (fun z => xlog (f z)) x := by
  set Ent := av W U (fun z => xlog (f z)) x with hEnt
  let r : Fin n → Fin q → ℝ := fun i a => av W (U.erase i) f (update x i a)
  have hr : ∀ i z, agreeOff U x z → av W (U.erase i) f z = r i (z i) := fun i z hz =>
    av_site W i f hz
  have hr0 : ∀ i a, 0 ≤ r i a := fun i a => av_nn h.nn _ hf _
  have hr1 : ∀ i ∈ U, av W U (fun z => r i (z i)) x = 1 := fun i _ => by
    rw [← h1, ← av_av h.nn (erase_subset i U) f x]
    exact av_congr_fun h.nn fun z _ hz => (hr i z hz).symm
  -- one-site functions see the density through its marginals
  have hpull : ∀ i ∈ U, ∀ φ : Fin q → ℝ, av W U (fun z => f z * φ (z i)) x =
      av W U (fun z => r i (z i) * φ (z i)) x := by
    intro i _ φ
    have := av_pull h.nn (erase_subset i U) (g := fun z => φ (z i))
      (fun a b hab => site_ext φ hab) f x
    rw [show (fun z => f z * φ (z i)) = fun z => φ (z i) * f z from
      funext fun z => mul_comm _ _, ← this]
    exact av_congr_fun h.nn fun z _ hz => by rw [hr i z hz, mul_comm]
  let v : Fin n → Fin q → ℝ := fun i a => min (r i a - 1) 1
  set B := ∑ i ∈ U, av W U (fun z => (r i (z i) - 1) * v i (z i)) x with hB
  have hSB : ∑ i ∈ U, av W U (fun z => (v i (z i))^2) x ≤ B :=
    sum_le_sum fun i _ => av_mono h.nn fun z _ _ => min_sq _
  have hB0 : 0 ≤ B := le_trans
    (sum_nonneg fun i _ => av_nn h.nn U (fun z => sq_nonneg _) x) hSB
  have hdiff : av W U (fun z => f z * ∑ i ∈ U, v i (z i)) x -
      av W U (fun z => ∑ i ∈ U, v i (z i)) x = B := by
    simp only [mul_sum]
    rw [av_sum, av_sum, ← sum_sub_distrib, hB]
    refine sum_congr rfl fun i hi => ?_
    rw [hpull i hi (v i), ← av_sub]
    congr 1; funext z; ring
  have he2 : (1:ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  set c := 2 * Real.exp 2 * K^2 * T^2 with hc
  have hc2 : 2 ≤ c := by
    have a1 : 1 ≤ K^2 := one_le_pow₀ hK
    have a2 : 1 ≤ T^2 := one_le_pow₀ hT
    have a3 : 1 ≤ Real.exp 2 * K^2 := one_le_mul_of_one_le_of_one_le he2 a1
    have a4 := one_le_mul_of_one_le_of_one_le a3 a2
    rw [hc]; linarith
  have hc0 : 0 < c := by linarith
  -- small ratios
  have hsmall : B ≤ c * Ent := by
    have ht0 : 0 < 2/c := by positivity
    have ht1 : 2/c ≤ 1 := (div_le_one hc0).mpr hc2
    have hu : ∀ i a, |2/c * v i a| ≤ 1 := by
      intro i a
      rw [abs_mul, abs_of_pos ht0]
      have : |v i a| ≤ 1 := abs_le.mpr
        ⟨le_min (by linarith [hr0 i a]) (by norm_num), min_le_right _ _⟩
      exact mul_le_one₀ ht1 (abs_nonneg _) this
    have e1 := expm h hT hK hx hu U subset_rfl x hx (agree_refl _ _)
    have e2 := ent_var h.nn U hx hf h1 (fun z => ∑ i ∈ U, 2/c * v i (z i))
    have e3 : av W U (fun z => f z * ∑ i ∈ U, 2/c * v i (z i)) x =
        2/c * av W U (fun z => f z * ∑ i ∈ U, v i (z i)) x := by
      rw [← av_smul]; congr 1; funext z; rw [← mul_sum]; ring
    have e4 : av W U (fun z => ∑ i ∈ U, 2/c * v i (z i)) x =
        2/c * av W U (fun z => ∑ i ∈ U, v i (z i)) x := by
      rw [← av_smul]; congr 1; funext z; rw [← mul_sum]
    have e5 : ∑ i ∈ U, av W U (fun z => (2/c * v i (z i))^2) x =
        (2/c)^2 * ∑ i ∈ U, av W U (fun z => (v i (z i))^2) x := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [← av_smul]; congr 1; funext z; ring
    rw [e4, e5] at e1
    rw [e3] at e2
    have e6 : Real.exp 2 * K^2 * T^2 / 2 * ((2/c)^2 *
        ∑ i ∈ U, av W U (fun z => (v i (z i))^2) x) =
        1/c * ∑ i ∈ U, av W U (fun z => (v i (z i))^2) x := by
      rw [show Real.exp 2 * K^2 * T^2 / 2 = c/4 by rw [hc]; ring]
      field_simp; ring
    rw [e6] at e1
    have e7 : 1/c * ∑ i ∈ U, av W U (fun z => (v i (z i))^2) x ≤ 1/c * B :=
      mul_le_mul_of_nonneg_left hSB (by positivity)
    have e8 : 2/c * B ≤ Ent + 1/c * B := by
      rw [← hdiff, mul_sub]; rw [← hdiff] at e7; linarith
    have e9 : 1/c * B ≤ Ent := by
      have : 2/c * B = 1/c * B + 1/c * B := by ring
      linarith
    rw [one_div, inv_mul_le_iff₀ hc0] at e9
    exact e9
  -- large ratios
  let ψ : Fin n → Fin q → ℝ := fun i a => Real.log (max 1 (r i a / 2))
  have hlarge : ∑ i ∈ U, av W U (fun z => r i (z i) * ψ i (z i)) x ≤ Ent + K * (B/2) := by
    have e1 := ent_var h.nn U hx hf h1 (fun z => ∑ i ∈ U, ψ i (z i))
    have e2 : av W U (fun z => f z * ∑ i ∈ U, ψ i (z i)) x =
        ∑ i ∈ U, av W U (fun z => r i (z i) * ψ i (z i)) x := by
      simp only [mul_sum]
      rw [av_sum]
      exact sum_congr rfl fun i hi => hpull i hi (ψ i)
    have hm1 : ∀ i a, 1 ≤ max 1 (r i a / 2) := fun i a => le_max_left _ _
    have e3 : (fun z : Coloring n q => Real.exp (∑ i ∈ U, ψ i (z i))) =
        fun z => ∏ i ∈ U, max 1 (r i (z i) / 2) := by
      funext z
      rw [Real.exp_sum]
      exact prod_congr rfl fun i _ => Real.exp_log (zero_lt_one.trans_le (hm1 i _))
    have e4 := prod_dom h hx (φ := fun i a => max 1 (r i a / 2)) hm1 U subset_rfl
    have e5 : ∏ i ∈ U, (1 + K * av W U (fun z => max 1 (r i (z i) / 2) - 1) x) ≤
        Real.exp (K * (B/2)) := by
      have e6 : K * (B/2) = ∑ i ∈ U, K * (av W U (fun z => (r i (z i) - 1) * v i (z i)) x / 2) := by
        rw [← mul_sum, ← sum_div]
      rw [e6, Real.exp_sum]
      refine prod_le_prod (fun i _ => ?_) fun i _ => ?_
      · have : 0 ≤ av W U (fun z => max 1 (r i (z i) / 2) - 1) x :=
          av_nn h.nn U (fun z => sub_nonneg.mpr (hm1 i _)) x
        positivity
      · have e7 : av W U (fun z => max 1 (r i (z i) / 2) - 1) x ≤
            av W U (fun z => (r i (z i) - 1) * v i (z i)) x / 2 := by
          rw [div_eq_inv_mul, ← av_smul]
          refine av_mono h.nn fun z _ _ => max_half.trans_eq ?_
          simp only [v]; ring
        have e8 := mul_le_mul_of_nonneg_left e7 (show 0 ≤ K by linarith)
        have e9 := Real.add_one_le_exp
          (K * (av W U (fun z => (r i (z i) - 1) * v i (z i)) x / 2))
        linarith
    rw [e2, e3] at e1
    have e10 : 0 < av W U (fun z => ∏ i ∈ U, max 1 (r i (z i) / 2)) x :=
      av_pos h.nn (fun z => prod_nonneg fun i _ => zero_le_one.trans (hm1 i _)) hx
        (agree_refl _ _) (prod_pos fun i _ => zero_lt_one.trans_le (hm1 i _))
    have e11 := Real.log_le_log e10 (e4.trans e5)
    rw [Real.log_exp] at e11
    linarith
  -- the split at 2
  have hsplit : ∑ i ∈ U, av W U (fun z => xlog (av W (U.erase i) f z)) x ≤
      B + ∑ i ∈ U, av W U (fun z => r i (z i) * ψ i (z i)) x := by
    rw [hB, ← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    have e : av W U (fun z => xlog (av W (U.erase i) f z)) x =
        av W U (fun z => xlog (r i (z i)) - r i (z i) + 1) x := by
      rw [av_add, av_sub, hr1 i hi, av_one h.nn U hx]
      rw [av_congr_fun h.nn fun z _ hz => by rw [hr i z hz]]
      ring
    rw [e, ← av_add]
    exact av_mono h.nn fun z _ _ => kl_split (hr0 i _)
  have hfin : (1 + K/2) * B ≤ (1 + K/2) * (c * Ent) :=
    mul_le_mul_of_nonneg_left hsmall (by linarith)
  have : eiCost T K * Ent = Ent + (1 + K/2) * (c * Ent) := by
    rw [eiCost, hc]; ring
  rw [this]
  linarith

/-- Entropic independence under one conditional law. -/
theorem ei_point (hT : 1 ≤ T) (hK : 1 ≤ K) {U : Finset (Fin n)} {x : Coloring n q}
    (hx : 0 < W x) {f : Weight n q} (hf : ∀ y, 0 ≤ f y) :
    ∑ i ∈ U, (av W U (fun z => xlog (av W (U.erase i) f z)) x - xlog (av W U f x)) ≤
      eiCost T K * (av W U (fun z => xlog (f z)) x - xlog (av W U f x)) := by
  rcases (av_nn h.nn U hf x).eq_or_lt with h0 | h0
  · have hz : ∀ y, 0 < W y → agreeOff U x y → f y = 0 := by
      intro y hy hxy
      by_contra hc
      exact (av_pos h.nn hf hy hxy (lt_of_le_of_ne (hf y) (Ne.symm hc))).ne h0
    have e0 : xlog (0:ℝ) = 0 := by simp [xlog]
    have e1 : av W U (fun z => xlog (f z)) x = 0 := by
      rw [av_congr_fun h.nn (g := fun _ => 0) fun y hy hxy => by rw [hz y hy hxy, e0],
        av_one h.nn U hx]
    have e2 : ∀ i ∈ U, av W U (fun z => xlog (av W (U.erase i) f z)) x = 0 := by
      intro i _
      rw [av_congr_fun h.nn (g := fun _ => 0) fun y hy hxy => by
        rw [av_congr_fun h.nn (g := fun _ => 0) fun w hw hyw =>
          hz w hw (agree_trans hxy (agree_mono (erase_subset i U) hyw)),
          av_one h.nn _ hy, e0], av_one h.nn U hx]
    rw [← h0, e0, e1, sum_congr rfl fun i hi => by rw [e2 i hi]]
    simp
  · set m := av W U f x with hm
    have hf' : ∀ y, 0 ≤ m⁻¹ * f y := fun y => mul_nonneg (inv_pos.mpr h0).le (hf y)
    have h1 : av W U (fun y => m⁻¹ * f y) x = 1 := by
      rw [av_smul, ← hm, inv_mul_cancel₀ h0.ne']
    have key := ei_unit h hT hK hx hf' h1
    have scale : ∀ g : Weight n q, (∀ y, 0 ≤ g y) → av W U g x = m →
        av W U (fun z => xlog (g z)) x - xlog m =
          m * av W U (fun z => xlog (m⁻¹ * g z)) x := by
      intro g hg hgm
      have e : ∀ z, xlog (g z) = m * xlog (m⁻¹ * g z) + xlog m * m⁻¹ * g z := by
        intro z
        have := xlog_mul h0 (mul_nonneg (inv_pos.mpr h0).le (hg z))
        rw [mul_inv_cancel_left₀ h0.ne'] at this
        rw [this]; ring
      rw [show (fun z => xlog (g z)) =
        fun z => m * xlog (m⁻¹ * g z) + xlog m * m⁻¹ * g z from funext e,
        av_add, av_smul, av_smul, hgm]
      field_simp; ring
    rw [scale f hf hm.symm, sum_congr rfl fun i _ =>
      scale (av W (U.erase i) f) (av_nn h.nn _ hf) (av_av h.nn (erase_subset i U) f x),
      ← mul_sum, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ h0.le
    simpa only [av_smul] using key

end

end Forest.RR.EI

namespace Forest.RR

open EI

/-- Entropic independence at every set of free sites. -/
theorem ei {n q : ℕ} {W : Weight n q} {J : Fin n → Fin n → ℝ} {T K b L : ℝ}
    (h : Local W J T K b L) (hT : 1 ≤ T) (hK : 1 ≤ K) (U : Finset (Fin n)) {f : Weight n q}
    (hf : ∀ x, 0 ≤ f x) :
    ∑ i ∈ U, (En W U f - En W (U.erase i) f) ≤ eiCost T K * En W U f := by
  have hsub : ∀ φ χ : Weight n q, expect W (fun x => φ x - χ x) = expect W φ - expect W χ := by
    intro φ χ; simp only [expect, mul_sub, sum_sub_distrib]
  have e1 : ∀ g : Weight n q, En W U g =
      expect W (fun x => av W U (fun z => xlog (g z)) x - xlog (av W U g x)) := by
    intro g
    rw [hsub]; unfold En
    rw [← expect_av h.nn U (fun x => xlog (g x))]
  have e2 : ∀ i ∈ U, En W U f - En W (U.erase i) f = expect W (fun x =>
      av W U (fun z => xlog (av W (U.erase i) f z)) x - xlog (av W U f x)) := by
    intro i _
    rw [En_chain h.nn (erase_subset i U) f, add_sub_cancel_left, e1]
    simp only [av_av h.nn (erase_subset i U)]
  have e3 : ∀ φ : Fin n → Weight n q,
      ∑ i ∈ U, expect W (φ i) = expect W (fun x => ∑ i ∈ U, φ i x) := by
    intro φ; simp only [expect, mul_sum]; exact sum_comm
  have e4 : ∀ φ : Weight n q, eiCost T K * expect W φ =
      expect W (fun x => eiCost T K * φ x) := by
    intro φ; simp only [expect, mul_sum]; exact sum_congr rfl fun x _ => by ring
  rw [sum_congr rfl e2, e3, e1 f, e4]
  exact expect_mono h.nn fun x hx => ei_point h hT hK hx hf

end Forest.RR
