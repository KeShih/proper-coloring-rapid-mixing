import Proofs.RRComp

/-! Two-step factorization for one site against the rest of a free set, and its
consequence for sets of bounded size. Only domination and the common part are used. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset Function
namespace Forest.RR

open Forest.Low (op redraw_nn redraw_row redraw_bal)

variable {n q : ℕ} {W : Weight n q}

theorem av_self_adj (hW : ∀ x, 0 ≤ W x) {F U : Finset (Fin n)} (hFU : F ⊆ U)
    (f g : Weight n q) (x : Coloring n q) :
    av W U (fun y => f y * av W F g y) x = av W U (fun y => av W F f y * av W F g y) x := by
  rw [← av_av hW hFU (fun y => f y * av W F g y) x]
  refine av_congr_fun hW fun y _ _ => ?_
  have : (fun y => f y * av W F g y) = fun y => av W F g y * f y := by
    funext y; exact mul_comm _ _
  rw [this, av_mul_const F (fun z hz => (av_congr W hz g).symm) f, mul_comm]

theorem av_cs (hW : ∀ x, 0 ≤ W x) (U : Finset (Fin n)) (f g : Weight n q) (x : Coloring n q) :
    (av W U (fun y => f y * g y) x)^2 ≤
      av W U (fun y => f y^2) x * av W U (fun y => g y^2) x := by
  unfold av op
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun y _ => mul_nonneg (redraw_nn hW U x y) (sq_nonneg _))
    (fun y _ => mul_nonneg (redraw_nn hW U x y) (sq_nonneg _)) (fun y _ => le_of_eq (by ring))

/-- Marginal of a site through the indicator of its color. -/
theorem mg_eq (W : Weight n q) (U : Finset (Fin n)) (x : Coloring n q) (i : Fin n) (c : Fin q) :
    av W U (fun y => if y i = c then (1:ℝ) else 0) x = mg W U x i c := by
  unfold av op mg
  exact sum_congr rfl fun y _ => by by_cases hy : y i = c <;> simp [hy]

theorem cnd_eq (W : Weight n q) (i : Fin n) (y : Coloring n q) (c : Fin q) :
    av W {i} (fun z => if z i = c then (1:ℝ) else 0) y = cnd W i y c := by
  rw [av_single]
  simp only [update_self, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true]

/-- Conditioning on the color at i. -/
theorem cond_fiber (hW : ∀ x, 0 ≤ W x) {U : Finset (Fin n)} {i : Fin n} (_hi : i ∈ U)
    {x y : Coloring n q} (hxy : agreeOff U x y) (g : Weight n q) :
    mg W U x i (y i) * av W (U.erase i) g y =
      av W U (fun z => (if z i = y i then (1:ℝ) else 0) * g z) x := by
  have hsub : U.erase i ⊆ U := erase_subset _ _
  rw [← av_av hW hsub, ← mg_eq]
  have : ∀ z, 0 < W z → agreeOff U x z →
      av W (U.erase i) (fun z => (if z i = y i then (1:ℝ) else 0) * g z) z =
        av W (U.erase i) g y * (if z i = y i then (1:ℝ) else 0) := by
    intro z _ hz
    rw [av_mul_const (g := fun z => if z i = y i then (1:ℝ) else 0) (U.erase i) (fun w hw => by
      rw [show w i = z i from (hw i (notMem_erase i U)).symm]) g]
    split_ifs with h
    · rw [one_mul, mul_one]
      refine av_congr W (fun k hk => ?_) g
      by_cases hki : k = i
      · rw [hki]; exact h
      · have : k ∉ U := fun hc => hk (mem_erase.mpr ⟨hki, hc⟩)
        exact (hz k this).symm.trans (hxy k this)
    · rw [zero_mul, mul_zero]
  rw [av_congr_fun hW this, av_smul, mul_comm]

/-- Variance of the square root is at most entropy. -/
theorem sqrt_var_le (hW : ∀ x, 0 ≤ W x) (U : Finset (Fin n)) {f : Weight n q}
    (hf : ∀ x, 0 ≤ f x) {x : Coloring n q} (hx : 0 < W x) :
    av W U f x - (av W U (fun y => √(f y)) x)^2 ≤
      av W U (fun y => xlog (f y)) x - xlog (av W U f x) := by
  rcases (av_nn hW U hf x).eq_or_lt with h0 | h0
  · have := jensen hW U hf hx
    rw [← h0] at this ⊢
    nlinarith [sq_nonneg (av W U (fun y => √(f y)) x)]
  · set m := av W U f x with hm
    have hs := Real.sqrt_pos.mpr h0
    have hsq := Real.sq_sqrt h0.le
    have hp : ∀ y, 0 < W y → agreeOff U x y →
        2 * f y - (2*√m) * √(f y) ≤ xlog (f y) - Real.log m * f y := by
      intro y _ _
      rcases (hf y).eq_or_lt with h | h
      · rw [← h]; simp [xlog]
      · have hr := Real.sqrt_pos.mpr h
        have hrq := Real.sq_sqrt h.le
        have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hr hs)
        rw [Real.log_div hr.ne' hs.ne', Real.log_sqrt h.le, Real.log_sqrt h0.le, inv_div] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 h.le
        have h3 : f y * (√m / √(f y)) = √m * √(f y) := by
          nth_rewrite 1 [← hrq]; field_simp
        rw [mul_sub, mul_one, h3] at h2
        unfold xlog
        nlinarith
    have := av_mono hW (U := U) (x := x) hp
    simp only [av_sub, av_smul] at this
    have e : av W U (fun y => f y) x = m := rfl
    rw [e] at this
    unfold xlog at this ⊢
    nlinarith [sq_nonneg (√m - av W U (fun y => √(f y)) x)]

theorem hellinger (hW : ∀ x, 0 ≤ W x) (U : Finset (Fin n)) {f : Weight n q}
    (hf : ∀ x, 0 ≤ f x) {x : Coloring n q} (hx : 0 < W x) :
    (av W U (fun y => |f y - av W U f x|) x)^2 ≤
      4 * av W U f x * (av W U f x - (av W U (fun y => √(f y)) x)^2) := by
  set m := av W U f x with hm
  have hm0 : 0 ≤ m := av_nn hW U hf x
  have e : ∀ y, |f y - m| = |√(f y) - √m| * (√(f y) + √m) := by
    intro y
    rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg (f y)) (Real.sqrt_nonneg m)), ← abs_mul]
    congr 1
    nlinarith [Real.sq_sqrt (hf y), Real.sq_sqrt hm0]
  simp only [e]
  refine (av_cs hW U _ _ x).trans (le_of_eq ?_)
  have e1 : (fun y => |√(f y) - √m|^2) = fun y => (f y - (2*√m) * √(f y)) + m := by
    funext y; rw [sq_abs]; nlinarith [Real.sq_sqrt (hf y), Real.sq_sqrt hm0]
  have e2 : (fun y => (√(f y) + √m)^2) = fun y => (f y + (2*√m) * √(f y)) + m := by
    funext y; nlinarith [Real.sq_sqrt (hf y), Real.sq_sqrt hm0]
  rw [e1, e2]
  simp only [av_add, av_sub, av_smul, av_one hW U hx]
  have e3 : av W U (fun y => f y) x = m := rfl
  rw [e3]
  nlinarith [Real.sq_sqrt hm0]

variable {J : Fin n → Fin n → ℝ} {T K b L : ℝ}

/-- A common part of the update contracts centered functions of one site. -/
theorem contract (h : Local W J T K b L) {U : Finset (Fin n)} {i : Fin n} (hi : i ∈ U)
    {x : Coloring n q} (hx : 0 < W x) (g : Fin q → ℝ)
    (h0 : av W U (fun y => g (y i)) x = 0) :
    av W U (fun y => (av W {i} (fun z => g (z i)) y)^2) x ≤
      (1-b) * av W U (fun y => g (y i)^2) x := by
  have hW := h.nn
  have hiU : {i} ⊆ U := singleton_subset_iff.mpr hi
  let Q : Fin q → Fin q → ℝ := fun c a =>
    ∑ y, if y i = c then redraw W U x y * cnd W i y a else 0
  let π := mg W U x i
  have hQ : ∀ c a, Q c a = av W U (fun y => cnd W i y c * cnd W i y a) x := by
    intro c a
    have e1 : Q c a = av W U (fun y => (if y i = c then (1:ℝ) else 0) *
        av W {i} (fun z => if z i = a then (1:ℝ) else 0) y) x := by
      simp only [Q, cnd_eq]
      unfold av op
      exact sum_congr rfl fun y _ => by by_cases hy : y i = c <;> simp [hy]
    rw [e1, av_self_adj hW hiU]
    simp only [cnd_eq]
  have hsym : ∀ c a, Q c a = Q a c := fun c a => by
    rw [hQ, hQ]; congr 1; funext y; ring
  have hrow : ∀ c, ∑ a, Q c a = π c := by
    intro c
    simp only [Q, π, mg]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    split_ifs
    · rw [← mul_sum]
      by_cases hy : redraw W U x y = 0
      · rw [hy, zero_mul]
      · have hy' : 0 < W y := lt_of_le_of_ne (hW y) (Ne.symm (redraw_supp hy).2)
        have := av_single W i (fun _ => 1) y
        rw [av_one hW {i} hy'] at this
        simp only [mul_one] at this
        rw [← this, mul_one]
    · simp
  have hform : av W U (fun y => (av W {i} (fun z => g (z i)) y)^2) x =
      ∑ c, ∑ a, Q c a * (g c * g a) := by
    have e1 : ∀ y, av W {i} (fun z => g (z i)) y = ∑ c, cnd W i y c * g c := by
      intro y; rw [av_single]; simp only [update_self]
    simp only [e1, hQ]
    unfold av op
    simp only [sum_mul, mul_sum, sq]
    rw [sum_comm]
    refine sum_congr rfl fun c _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun y _ => by ring
  have hπ0 : ∑ c, π c * g c = 0 := by rw [← av_mg]; exact h0
  have hsq : av W U (fun y => g (y i)^2) x = ∑ c, π c * g c^2 :=
    av_mg W U x i (fun c => g c^2)
  rw [hform, hsq]
  have hπ1 : ∑ c, π c = 1 := mg_sum hW U hx i
  have hlow : ∀ c a, 0 ≤ Q c a - b * π c * π a := fun c a => sub_nonneg.mpr (h.low U x hx i hi c a)
  have hzero : ∑ c, ∑ a, (b * π c * π a) * (g c * g a) = 0 := by
    have : ∀ c, ∑ a, (b * π c * π a) * (g c * g a) = b * (π c * g c) * ∑ a, π a * g a := by
      intro c; rw [mul_sum]; exact sum_congr rfl fun a _ => by ring
    simp only [this, hπ0, mul_zero, sum_const_zero]
  have hhalf : ∑ c, ∑ a, (Q c a - b * π c * π a) * g c^2 = (1-b) * ∑ c, π c * g c^2 := by
    rw [mul_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [← sum_mul, sum_sub_distrib, hrow, ← mul_sum, hπ1]; ring
  have hhalf' : ∑ c, ∑ a, (Q c a - b * π c * π a) * g a^2 = (1-b) * ∑ c, π c * g c^2 := by
    rw [sum_comm, ← hhalf]
    exact sum_congr rfl fun c _ => sum_congr rfl fun a _ => by rw [hsym a c]; ring
  calc ∑ c, ∑ a, Q c a * (g c * g a)
      = ∑ c, ∑ a, (Q c a - b * π c * π a) * (g c * g a) := by
        simp only [sub_mul, sum_sub_distrib, hzero, sub_zero]
    _ ≤ ∑ c, ∑ a, ((Q c a - b * π c * π a) * g c^2 + (Q c a - b * π c * π a) * g a^2)/2 := by
        refine sum_le_sum fun c _ => sum_le_sum fun a _ => ?_
        nlinarith [mul_nonneg (hlow c a) (sq_nonneg (g c - g a))]
    _ = _ := by
        simp only [← sum_div, sum_add_distrib, hhalf, hhalf']; ring

/-- Poincaré inequality for the pair of observations (i, the rest). -/
theorem pair_variance (h : Local W J T K b L) (hb : 0 < b) (hb1 : b ≤ 1) {U : Finset (Fin n)}
    {i : Fin n} (hi : i ∈ U) {x : Coloring n q} (hx : 0 < W x) (g : Weight n q) :
    b/2 * (av W U (fun y => g y^2) x - (av W U g x)^2) ≤
      (av W U (fun y => g y^2) x - av W U (fun y => (av W (U.erase i) g y)^2) x) +
        (av W U (fun y => g y^2) x - av W U (fun y => (av W {i} g y)^2) x) := by
  have hW := h.nn
  have hiU : {i} ⊆ U := singleton_subset_iff.mpr hi
  have hrU : U.erase i ⊆ U := erase_subset _ _
  set M := av W U g x with hM
  -- Center g.
  let k : Weight n q := fun y => g y - M
  have k0 : av W U k x = 0 := by
    have : av W U k x = av W U g x - av W U (fun _ => M) x := av_sub W U g (fun _ => M) x
    rw [this, av_one hW U hx]; exact sub_self _
  have shift : ∀ F ⊆ U, av W U (fun y => (av W F g y)^2) x =
      av W U (fun y => (av W F k y)^2) x + M^2 := by
    intro F hF
    have e : ∀ y, 0 < W y → agreeOff U x y →
        (av W F g y)^2 = ((av W F k y)^2 + (2*M) * av W F k y) + M^2 := by
      intro y hy _
      have : av W F k y = av W F g y - M := by
        have : av W F k y = av W F g y - av W F (fun _ => M) y := av_sub W F g (fun _ => M) y
        rw [this, av_one hW F hy]
      rw [this]; ring
    rw [av_congr_fun hW e]
    simp only [av_add, av_smul, av_one hW U hx]
    have : av W U (fun y => av W F k y) x = 0 := (av_av hW hF k x).trans k0
    rw [this]; ring
  have shift0 : av W U (fun y => g y^2) x = av W U (fun y => k y^2) x + M^2 := by
    have := shift ∅ (empty_subset _)
    rw [av_congr_fun hW (g := fun y => g y^2) (fun y hy _ => by rw [av_empty g hy]),
      av_congr_fun hW (f := fun y => (av W ∅ k y)^2) (g := fun y => k y^2)
        (fun y hy _ => by rw [av_empty k hy])] at this
    exact this
  rw [shift _ hrU, shift _ hiU, shift0]
  set γ := av W U (fun y => k y^2) x
  set α := av W U (fun y => (av W (U.erase i) k y)^2) x
  set β := av W U (fun y => (av W {i} k y)^2) x
  have hγ : 0 ≤ γ := av_nn hW U (fun y => sq_nonneg _) x
  have hα : 0 ≤ α := av_nn hW U (fun y => sq_nonneg _) x
  have hβ : 0 ≤ β := av_nn hW U (fun y => sq_nonneg _) x
  let δ := av W U (fun y => av W (U.erase i) k y * av W {i} k y) x
  -- The contraction, for the function of the color at i given by the mean over the rest.
  have hcon : av W U (fun y => (av W {i} (av W (U.erase i) k) y)^2) x ≤ (1-b) * α := by
    let r : Fin q → ℝ := fun c => av W (U.erase i) k (update x i c)
    have hr : ∀ y, agreeOff U x y → av W (U.erase i) k y = r (y i) := by
      intro y hy
      refine av_congr W (fun l hl => ?_) k
      by_cases hli : l = i
      · subst hli; rw [update_self]
      · rw [update_of_ne hli]
        exact (hy l fun hc => hl (mem_erase.mpr ⟨hli, hc⟩)).symm
    have h0 : av W U (fun y => r (y i)) x = 0 := by
      rw [← av_congr_fun hW fun y _ hy => hr y hy, av_av hW hrU, k0]
    have := contract h hi hx r h0
    have e5 : av W U (fun y => r (y i)^2) x = α :=
      (av_congr_fun hW fun y _ hy => by rw [hr y hy]).symm
    rw [e5] at this
    refine le_trans (le_of_eq (av_congr_fun hW fun y _ hy => ?_)) this
    congr 1
    exact av_congr_fun hW fun z _ hz => hr z (agree_trans hy (agree_mono hiU hz))
  have hδ : δ^2 ≤ (1-b) * α * β := by
    have e : δ = av W U (fun y => av W {i} (av W (U.erase i) k) y * av W {i} k y) x :=
      av_self_adj hW hiU _ _ x
    rw [e]
    exact (av_cs hW U _ _ x).trans (mul_le_mul_of_nonneg_right hcon hβ)
  have hδ' : 2*δ ≤ (1 - b/2) * (α + β) := by
    have h1 : (2*δ)^2 ≤ ((1 - b/2) * (α + β))^2 := by
      have : 4 * (α * β) ≤ (α+β)^2 := by nlinarith [sq_nonneg (α - β)]
      have h2 : 0 ≤ α * β := mul_nonneg hα hβ
      have h3 : 1 - b ≤ (1-b/2)^2 := by nlinarith [sq_nonneg b]
      calc (2*δ)^2 = 4*δ^2 := by ring
        _ ≤ 4 * ((1-b) * α * β) := by linarith
        _ = (1-b) * (4*(α*β)) := by ring
        _ ≤ (1-b) * (α+β)^2 := mul_le_mul_of_nonneg_left this (by linarith)
        _ ≤ (1-b/2)^2 * (α+β)^2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
        _ = _ := by ring
    exact le_of_sq_le_sq h1 (mul_nonneg (by linarith) (add_nonneg hα hβ))
  have hH : (α + β)^2 ≤ γ * (α + β + 2*δ) := by
    have e1 : α = av W U (fun y => k y * av W (U.erase i) k y) x := by
      rw [av_self_adj hW hrU]; simp only [← sq]; rfl
    have e2 : β = av W U (fun y => k y * av W {i} k y) x := by
      rw [av_self_adj hW hiU]; simp only [← sq]; rfl
    have e3 : α + β = av W U (fun y => k y * (av W (U.erase i) k y + av W {i} k y)) x := by
      rw [e1, e2, ← av_add]; congr 1; funext y; ring
    have e4 : av W U (fun y => (av W (U.erase i) k y + av W {i} k y)^2) x = α + β + 2*δ := by
      have : (fun y => (av W (U.erase i) k y + av W {i} k y)^2) = fun y =>
          ((av W (U.erase i) k y)^2 + (av W {i} k y)^2) +
            2 * (av W (U.erase i) k y * av W {i} k y) := by funext y; ring
      rw [this]; simp only [av_add, av_smul]; rfl
    calc (α+β)^2 = (av W U (fun y => k y * (av W (U.erase i) k y + av W {i} k y)) x)^2 := by
          rw [← e3]
      _ ≤ γ * av W U (fun y => (av W (U.erase i) k y + av W {i} k y)^2) x := av_cs hW U _ _ x
      _ = _ := by rw [e4]
  have hH' : α + β ≤ (2 - b/2) * γ := by
    rcases (add_nonneg hα hβ).eq_or_lt with h0 | h0
    · rw [← h0]; exact mul_nonneg (by linarith) hγ
    · refine le_of_mul_le_mul_left ?_ h0
      calc (α+β)*(α+β) = (α+β)^2 := by ring
        _ ≤ γ * (α + β + 2*δ) := hH
        _ ≤ γ * (α + β + (1-b/2)*(α+β)) := mul_le_mul_of_nonneg_left (by linarith) hγ
        _ = _ := by ring
  linarith

/-- One site against the rest, for entropy. -/
theorem small_step (h : Local W J T K b L) (hb : 0 < b) (hb1 : b ≤ 1)
    {U : Finset (Fin n)} {i : Fin n} (hi : i ∈ U) {f : Weight n q} (hf : ∀ x, 0 ≤ f x) :
    En W U f ≤ (3 + 8*K^2/b) * (En W {i} f + En W (U.erase i) f) := by
  have hW := h.nn
  have hiU : {i} ⊆ U := singleton_subset_iff.mpr hi
  have hrU : U.erase i ⊆ U := erase_subset _ _
  let u := av W (U.erase i) f
  let v := av W {i} f
  let w := av W (U.erase i) v
  have hu : ∀ y, 0 ≤ u y := av_nn hW _ hf
  have hv : ∀ y, 0 ≤ v y := av_nn hW _ hf
  have hw : ∀ y, 0 ≤ w y := av_nn hW _ hv
  -- Pointwise bound at a fixed exterior.
  have key : ∀ x, 0 < W x →
      av W U (fun y => xlog (u y)) x - xlog (av W U f x) ≤
        2 * (av W U (fun y => xlog (f y)) x - av W U (fun y => xlog (v y)) x) +
          8*K^2/b * ((av W U (fun y => xlog (f y)) x - av W U (fun y => xlog (u y)) x) +
            (av W U (fun y => xlog (f y)) x - av W U (fun y => xlog (v y)) x)) := by
    intro x hx
    set m := av W U f x with hm
    have hm0 : 0 ≤ m := av_nn hW U hf x
    have eu : av W U u x = m := av_av hW hrU f x
    have ev : av W U v x = m := av_av hW hiU f x
    have ew : av W U w x = m := (av_av hW hrU v x).trans ev
    have ent1 : ∀ F ⊆ U, 0 ≤ av W U (fun y => xlog (f y)) x -
        av W U (fun y => xlog (av W F f y)) x := by
      intro F hF
      rw [sub_nonneg, ← av_av hW hF (fun y => xlog (f y))]
      exact av_mono hW fun y hy _ => jensen hW F hf hy
    have hE1 := ent1 _ hrU
    have hE2 := ent1 _ hiU
    rcases hm0.eq_or_lt with h0 | hmp
    · have : av W U (fun y => xlog (u y)) x = 0 := by
        rw [av_congr_fun hW (g := fun _ => 0) fun y hy hxy => by
          rw [av_eq_zero hW hu (eu.trans h0.symm) hy hxy]; simp [xlog], av_one hW U hx]
      rw [this, ← h0]
      have e : xlog 0 = 0 := by simp [xlog]
      rw [e, sub_zero]
      have : av W U (fun y => xlog (u y)) x = 0 := this
      have hc : 0 ≤ 8*K^2/b := by positivity
      have h3 := mul_nonneg hc (add_nonneg hE1 hE2)
      have hE2' : 0 ≤ av W U (fun y => xlog (f y)) x - av W U (fun y => xlog (v y)) x := hE2
      have h3' : 0 ≤ 8*K^2/b * ((av W U (fun y => xlog (f y)) x - av W U (fun y => xlog (u y)) x) +
            (av W U (fun y => xlog (f y)) x - av W U (fun y => xlog (v y)) x)) := h3
      rw [this] at h3'
      linarith
    -- Variance of the square root.
    let g : Weight n q := fun y => √(f y)
    have hg2 : (fun y => g y^2) = f := by funext y; exact Real.sq_sqrt (hf y)
    have hV : b/2 * (m - (av W U g x)^2) ≤
        (av W U (fun y => xlog (f y)) x - av W U (fun y => xlog (u y)) x) +
          (av W U (fun y => xlog (f y)) x - av W U (fun y => xlog (v y)) x) := by
      have hp := pair_variance h hb hb1 hi hx g
      rw [hg2] at hp
      refine hp.trans ?_
      have hF : ∀ F ⊆ U, av W U f x - av W U (fun y => (av W F g y)^2) x ≤
          av W U (fun y => xlog (f y)) x - av W U (fun y => xlog (av W F f y)) x := by
        intro F hF
        rw [← av_av hW hF f x, ← av_av hW hF (fun y => xlog (f y)) x, ← av_sub, ← av_sub]
        exact av_mono hW fun y hy _ => sqrt_var_le hW F hf hy
      exact add_le_add (hF _ hrU) (hF _ hiU)
    -- The marginal after updating i is close to the reference one.
    let D := av W U (fun y => |f y - m|) x
    have hD0 : 0 ≤ D := av_nn hW U (fun y => abs_nonneg _) x
    have hwm : ∀ y, 0 < W y → agreeOff U x y → |w y - m| ≤ K * D := by
      intro y hy hxy
      have hpos : 0 < mg W U x i (y i) := by
        unfold mg
        refine sum_pos' (fun z _ => ?_) ⟨y, mem_univ y, ?_⟩
        · split_ifs; exacts [redraw_nn hW U x z, le_rfl]
        · rw [if_pos rfl]; exact redraw_pos hW hy hxy
      let k : Weight n q := fun z => f z - m
      have e1 : w y - m = av W (U.erase i) (av W {i} k) y := by
        have : av W (U.erase i) (av W {i} k) y = av W (U.erase i) (fun z => v z - m) y := by
          refine av_congr_fun hW fun z hz _ => ?_
          have : av W {i} k z = av W {i} f z - av W {i} (fun _ => m) z :=
            av_sub W {i} f (fun _ => m) z
          rw [this, av_one hW {i} hz]
        rw [this, av_sub, av_one hW _ hy]
      have e2 : mg W U x i (y i) * (w y - m) = av W U (fun z => cnd W i z (y i) * k z) x := by
        rw [e1, cond_fiber hW hi hxy, av_self_adj hW hiU]
        simp only [cnd_eq]
        have : (fun z => cnd W i z (y i) * av W {i} k z) = fun z =>
            cnd W i z (y i) * av W {i} k z := rfl
        have e3 : ∀ z, cnd W i z (y i) =
            av W {i} (fun z => if z i = y i then (1:ℝ) else 0) z := fun z => (cnd_eq W i z _).symm
        have e4 := av_self_adj hW hiU k (fun z => if z i = y i then (1:ℝ) else 0) x
        simp only [← e3] at e4
        calc av W U (fun z => cnd W i z (y i) * av W {i} k z) x
            = av W U (fun z => av W {i} k z * cnd W i z (y i)) x := by
              congr 1; funext z; ring
          _ = av W U (fun z => k z * cnd W i z (y i)) x := e4.symm
          _ = _ := by congr 1; funext z; ring
      have e3 : |mg W U x i (y i) * (w y - m)| ≤ mg W U x i (y i) * (K * D) := by
        rw [e2]
        have h1 : |av W U (fun z => cnd W i z (y i) * k z) x| ≤
            av W U (fun z => |cnd W i z (y i) * k z|) x := by
          unfold av op
          refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun z _ => ?_))
          rw [abs_mul, abs_of_nonneg (redraw_nn hW U x z)]
        refine h1.trans ((av_mono hW (g := fun z => (K * mg W U x i (y i)) * |f z - m|)
          fun z hz hxz => ?_).trans (le_of_eq ?_))
        · have hc0 : 0 ≤ cnd W i z (y i) := redraw_nn hW _ _ _
          rw [abs_mul, abs_of_nonneg hc0]
          exact mul_le_mul_of_nonneg_right (h.dom U x z hx hz hxz i hi _) (abs_nonneg _)
        · rw [av_smul]; simp only [D]; ring
      rw [abs_mul, abs_of_pos hpos] at e3
      exact le_of_mul_le_mul_left e3 hpos
    -- Entropy of the marginal.
    have lu : av W U (fun y => xlog (u y)) x = av W U (fun y => Real.log (u y) * f y) x := by
      rw [← av_av hW hrU (fun y => Real.log (u y) * f y) x]
      refine av_congr_fun hW fun y _ _ => ?_
      rw [av_mul_const (g := fun y => Real.log (u y)) (U.erase i)
        (fun z hz => by rw [show u z = u y from (av_congr W hz f).symm]) f]
      exact mul_comm _ _
    have lv : av W U (fun y => xlog (v y)) x = av W U (fun y => Real.log (v y) * f y) x := by
      rw [← av_av hW hiU (fun y => Real.log (v y) * f y) x]
      refine av_congr_fun hW fun y _ _ => ?_
      rw [av_mul_const (g := fun y => Real.log (v y)) {i}
        (fun z hz => by rw [show v z = v y from (av_congr W hz f).symm]) f]
      exact mul_comm _ _
    have hp : ∀ y, 0 < W y → agreeOff U x y →
        Real.log (u y) * f y - Real.log m * f y ≤
          2 * (((xlog (f y) - Real.log (v y) * f y) + (u y / w y) * v y) - f y) +
            ((w y^2 / (u y * m)) * f y - f y) := by
      intro y hy _
      rcases (hf y).eq_or_lt with h | h
      · rw [← h]
        have : 0 ≤ u y / w y * v y := mul_nonneg (div_nonneg (hu y) (hw y)) (hv y)
        simp only [mul_zero, xlog, zero_mul, sub_zero]
        linarith
      · have hu0 : 0 < u y := av_pos hW hf hy h
        have hv0 : 0 < v y := av_pos hW hf hy h
        have hw0 : 0 < w y := av_pos hW hv hy hv0
        have h1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
          (show 0 < u y * v y / (w y * f y) by positivity)) h.le
        have h2 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
          (show 0 < w y^2 / (u y * m) by positivity)) h.le
        rw [Real.log_div (by positivity) (by positivity), Real.log_mul hu0.ne' hv0.ne',
          Real.log_mul hw0.ne' h.ne'] at h1
        rw [Real.log_div (by positivity) (by positivity), Real.log_pow,
          Real.log_mul hu0.ne' hmp.ne'] at h2
        have e1 : f y * (u y * v y / (w y * f y) - 1) = u y / w y * v y - f y := by field_simp
        rw [e1] at h1
        push_cast at h2
        unfold xlog
        nlinarith
    have hav := av_mono hW (U := U) (x := x) hp
    simp only [av_sub, av_add, av_smul] at hav
    rw [← lu, ← lv] at hav
    have em : av W U (fun y => f y) x = m := rfl
    -- The two correction terms.
    have c1 : av W U (fun y => (u y / w y) * v y) x ≤ m := by
      rw [← av_av hW hrU, ← eu]
      refine av_mono hW fun y hy _ => ?_
      rw [av_mul_const (g := fun y => u y / w y) (U.erase i) (fun z hz => by
        rw [show u z = u y from (av_congr W hz f).symm,
          show w z = w y from (av_congr W hz v).symm]) v]
      change u y / w y * w y ≤ u y
      rcases (hw y).eq_or_lt with h | h
      · rw [← h, mul_zero]; exact hu y
      · rw [div_mul_cancel₀ _ h.ne']
    have c2 : av W U (fun y => (w y^2 / (u y * m)) * f y) x ≤ m + (K*D)^2/m := by
      rw [← av_av hW hrU]
      have s1 : av W U (av W (U.erase i) fun y => (w y^2 / (u y * m)) * f y) x ≤
          av W U (fun y => (((2*m) * w y - m^2) + (K*D)^2) * m⁻¹) x := by
        refine av_mono hW fun y hy hxy => ?_
        rw [av_mul_const (g := fun y => w y^2 / (u y * m)) (U.erase i) (fun z hz => by
          rw [show u z = u y from (av_congr W hz f).symm,
            show w z = w y from (av_congr W hz v).symm]) f]
        have hsq : w y^2 ≤ ((2*m) * w y - m^2) + (K*D)^2 := by
          have := pow_le_pow_left₀ (abs_nonneg _) (hwm y hy hxy) 2
          rw [sq_abs] at this
          nlinarith
        change w y^2 / (u y * m) * u y ≤ _
        rcases (hu y).eq_or_lt with h | h
        · rw [← h, mul_zero]
          exact mul_nonneg ((sq_nonneg _).trans hsq) (inv_nonneg.mpr hm0)
        · have : w y^2 / (u y * m) * u y = w y^2 * m⁻¹ := by field_simp
          rw [this]
          exact mul_le_mul_of_nonneg_right hsq (inv_nonneg.mpr hm0)
      refine s1.trans (le_of_eq ?_)
      have : (fun y => (((2*m) * w y - m^2) + (K*D)^2) * m⁻¹) =
          fun y => m⁻¹ * (((2*m) * w y - m^2) + (K*D)^2) := by funext y; ring
      rw [this, av_smul, av_add, av_sub, av_smul, av_one hW U hx, av_one hW U hx]
      have : av W U (fun y => w y) x = m := ew
      rw [this]; field_simp; ring
    have hDV : D^2 ≤ 4 * m * (m - (av W U g x)^2) := hellinger hW U hf hx
    have hD2 : (K*D)^2/m ≤ 4*K^2 * (m - (av W U g x)^2) := by
      rw [div_le_iff₀ hmp]
      nlinarith [mul_le_mul_of_nonneg_left hDV (sq_nonneg K)]
    have hV' : 4*K^2 * (m - (av W U g x)^2) ≤ 8*K^2/b *
        ((av W U (fun y => xlog (f y)) x - av W U (fun y => xlog (u y)) x) +
          (av W U (fun y => xlog (f y)) x - av W U (fun y => xlog (v y)) x)) := by
      have := mul_le_mul_of_nonneg_left hV (show 0 ≤ 8*K^2/b by positivity)
      refine le_trans (le_of_eq ?_) this
      field_simp; ring
    have efin : xlog m = Real.log m * m := by unfold xlog; ring
    rw [em] at hav
    rw [efin]
    linarith
  -- Average over the exterior.
  have hE := expect_mono hW key
  simp only [expect_sub, expect_add, expect_smul] at hE
  have e : ∀ g : Weight n q, expect W (fun x => av W U g x) = expect W g :=
    fun g => expect_av hW U g
  simp only [e] at hE
  have h1 := En_nonneg hW {i} hf
  have h2 := En_nonneg hW (U.erase i) hf
  have hc : 0 ≤ 8*K^2/b := by positivity
  have e1 : En W U f = (expect W (fun y => xlog (u y)) - expect W (fun x => xlog (av W U f x))) +
      En W (U.erase i) f := by unfold En; ring
  have e2 : expect W (fun y => xlog (f y)) - expect W (fun y => xlog (v y)) = En W {i} f := rfl
  have e3 : expect W (fun y => xlog (f y)) - expect W (fun y => xlog (u y)) =
      En W (U.erase i) f := rfl
  rw [e2, e3] at hE
  rw [e1]
  nlinarith

/-- Sets of bounded size. -/
theorem small_block (h : Local W J T K b L) (hb : 0 < b) (hb1 : b ≤ 1) (U : Finset (Fin n))
    {f : Weight n q} (hf : ∀ x, 0 ≤ f x) :
    En W U f ≤ (3 + 8*K^2/b)^U.card * ∑ i ∈ U, En W {i} f := by
  have hB : 1 ≤ 3 + 8*K^2/b := by
    have : 0 ≤ 8*K^2/b := by positivity
    linarith
  induction U using Finset.induction_on with
  | empty => rw [En_empty h.nn]; simp
  | insert i s hi ih =>
    have h1 := small_step h hb hb1 (mem_insert_self i s) hf
    rw [erase_insert hi] at h1
    have h0 := En_nonneg h.nn {i} hf
    have hs : 0 ≤ ∑ j ∈ s, En W {j} f := sum_nonneg fun j _ => En_nonneg h.nn {j} hf
    have hp := one_le_pow₀ (n := s.card) hB
    rw [card_insert_of_notMem hi, sum_insert hi, pow_succ']
    calc En W (insert i s) f ≤ _ := h1
      _ ≤ (3 + 8*K^2/b) * (En W {i} f + (3 + 8*K^2/b)^s.card * ∑ j ∈ s, En W {j} f) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl ih) (by linarith)
      _ ≤ (3 + 8*K^2/b) * ((3 + 8*K^2/b)^s.card * En W {i} f +
            (3 + 8*K^2/b)^s.card * ∑ j ∈ s, En W {j} f) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by linarith)
          exact le_mul_of_one_le_left h0 hp
      _ = _ := by ring

end Forest.RR
