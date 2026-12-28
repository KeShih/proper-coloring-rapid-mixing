import Proofs.RRCrit
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Exponential moments of sums of one-site functions under the conditional laws.
The proof reveals one free site at a time. The site is chosen so that its cost is
at most a budget fixed in advance. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset Function
namespace Forest.RR.EI

open Forest.Low (op redraw_nn redraw_row redraw_bal)

variable {n q : ℕ} {W : Weight n q}

/-! ### Conditional means -/

theorem av_sub (W : Weight n q) (U : Finset (Fin n)) (f g : Weight n q) (x : Coloring n q) :
    av W U (fun y => f y - g y) x = av W U f x - av W U g x := by
  simp only [av, op, mul_sub, sum_sub_distrib]

theorem av_sum {ι : Type} (W : Weight n q) (U : Finset (Fin n)) (s : Finset ι)
    (f : ι → Weight n q) (x : Coloring n q) :
    av W U (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, av W U (f i) x := by
  simp only [av, op, mul_sum]
  exact sum_comm

theorem av_mono (hW : ∀ x, 0 ≤ W x) {U : Finset (Fin n)} {f g : Weight n q}
    {x : Coloring n q} (h : ∀ y, 0 < W y → agreeOff U x y → f y ≤ g y) :
    av W U f x ≤ av W U g x := by
  refine sum_le_sum fun y _ => ?_
  by_cases hy : redraw W U x y = 0
  · rw [hy, zero_mul, zero_mul]
  · obtain ⟨h1, h2⟩ := redraw_supp hy
    exact mul_le_mul_of_nonneg_left (h y (lt_of_le_of_ne (hW y) (Ne.symm h2)) h1)
      (redraw_nn hW U x y)

theorem redraw_pos (hW : ∀ x, 0 ≤ W x) {U : Finset (Fin n)} {x y : Coloring n q}
    (hy : 0 < W y) (h : agreeOff U x y) : 0 < redraw W U x y := by
  unfold redraw
  rw [if_pos h]
  refine div_pos hy (sum_pos' (fun z _ => ?_) ⟨y, mem_univ y, by rwa [if_pos h]⟩)
  split_ifs; exacts [hW z, le_rfl]

theorem av_pos (hW : ∀ x, 0 ≤ W x) {U : Finset (Fin n)} {f : Weight n q}
    {x y : Coloring n q} (hf : ∀ z, 0 ≤ f z) (hy : 0 < W y) (h : agreeOff U x y)
    (hfy : 0 < f y) : 0 < av W U f x :=
  sum_pos' (fun z _ => mul_nonneg (redraw_nn hW U x z) (hf z))
    ⟨y, mem_univ y, mul_pos (redraw_pos hW hy h) hfy⟩

/-- An exterior factor allows an inner conditional mean. -/
theorem av_pull (hW : ∀ x, 0 ≤ W x) {F U : Finset (Fin n)} (hFU : F ⊆ U) {g : Weight n q}
    (hg : ∀ y z, agreeOff F y z → g z = g y) (f : Weight n q) (x : Coloring n q) :
    av W U (fun y => g y * av W F f y) x = av W U (fun y => g y * f y) x := by
  rw [← av_av hW hFU (fun y => g y * f y) x]
  congr 1
  funext y
  exact (av_mul_const F (hg y) f).symm

theorem expect_red (hW : ∀ x, 0 ≤ W x) (U : Finset (Fin n)) {x : Coloring n q}
    (hx : 0 < W x) (g : Weight n q) : expect (redraw W U x) g = av W U g x := by
  rw [expect_eq, mass, redraw_row hW U hx, div_one]; rfl

/-- One free site less: the conditional mean is a function of its color. -/
theorem av_site (W : Weight n q) {U : Finset (Fin n)} (i : Fin n) (f : Weight n q)
    {x z : Coloring n q} (h : agreeOff U x z) :
    av W (U.erase i) f z = av W (U.erase i) f (update x i (z i)) := by
  refine av_congr W (fun j hj => ?_) f
  by_cases hji : j = i
  · subst hji; rw [update_self]
  · rw [update_of_ne hji]
    exact (h j fun hjU => hj (mem_erase.mpr ⟨hji, hjU⟩)).symm

theorem site_ext {U : Finset (Fin n)} {i : Fin n} (φ : Fin q → ℝ) {y z : Coloring n q}
    (h : agreeOff (U.erase i) y z) : φ (z i) = φ (y i) := by
  rw [h i (notMem_erase i U)]

theorem av_mg (W : Weight n q) (U : Finset (Fin n)) (x : Coloring n q) (i : Fin n)
    (φ : Fin q → ℝ) : av W U (fun z => φ (z i)) x = ∑ a, mg W U x i a * φ a := by
  simp only [av, op, mg, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true]

theorem av_cnd (W : Weight n q) (z : Coloring n q) (i : Fin n)
    (φ : Fin q → ℝ) : av W {i} (fun w => φ (w i)) z = ∑ a, cnd W i z a * φ a := by
  rw [av_mg]
  refine sum_congr rfl fun a _ => ?_
  congr 1
  unfold mg cnd
  rw [sum_eq_single (update z i a)]
  · rw [update_self, if_pos rfl]
  · intro w _ hw
    split_ifs with hwa
    · by_contra hc
      refine hw (funext fun j => ?_)
      by_cases hj : j = i
      · subst hj; rw [update_self, hwa]
      · rw [update_of_ne hj]
        exact ((redraw_supp hc).1 j (by simpa using hj)).symm
    · rfl
  · intro hc; exact absurd (mem_univ _) hc

section
variable {J : Fin n → Fin n → ℝ} {T K b L : ℝ} (h : Local W J T K b L)
include h

theorem dom_site {U : Finset (Fin n)} {x z : Coloring n q} (hx : 0 < W x) (hz : 0 < W z)
    (hxz : agreeOff U x z) {i : Fin n} (hi : i ∈ U) {φ : Fin q → ℝ} (hφ : ∀ a, 0 ≤ φ a) :
    av W {i} (fun w => φ (w i)) z ≤ K * av W U (fun w => φ (w i)) x := by
  rw [av_cnd, av_mg, mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.dom U x z hx hz hxz i hi a) (hφ a)

theorem dom_av {U V : Finset (Fin n)} (hVU : V ⊆ U) {x y : Coloring n q} (hx : 0 < W x)
    (hy : 0 < W y) (hxy : agreeOff U x y) {i : Fin n} (hi : i ∈ V) {φ : Fin q → ℝ}
    (hφ : ∀ a, 0 ≤ φ a) :
    av W V (fun w => φ (w i)) y ≤ K * av W U (fun w => φ (w i)) x := by
  rw [← av_av h.nn (singleton_subset_iff.mpr hi) (fun w => φ (w i)) y]
  refine (av_mono h.nn (g := fun _ => K * av W U (fun w => φ (w i)) x) fun z hz hyz => ?_).trans
    (av_one h.nn V hy _).le
  exact dom_site h hx hz (agree_trans hxy (agree_mono hVU hyz)) (hVU hi) hφ

/-- A tilt with bounded site dependence raises a conditional mean by at most e²K. -/
theorem tilt {V : Finset (Fin n)} {y z : Coloring n q} (hy : 0 < W y) (hz : 0 < W z)
    (hyz : agreeOff V y z) {i : Fin n} (hi : i ∈ V) {M : Weight n q} (hM0 : ∀ w, 0 ≤ M w)
    (hM : ∀ w w', agreeOff {i} w w' → M w' ≤ Real.exp 2 * M w) :
    av W (V.erase i) M z ≤ Real.exp 2 * K * av W V M y := by
  let φ : Fin q → ℝ := fun a => if a = z i then 1 else 0
  have hφ : ∀ a, 0 ≤ φ a := fun a => by simp only [φ]; split_ifs <;> norm_num
  have hiV : {i} ⊆ V := singleton_subset_iff.mpr hi
  set c := av W (V.erase i) M z with hc
  set p := av W V (fun w => φ (w i)) y with hp
  have hppos : 0 < p := av_pos h.nn (fun w => hφ _) hz hyz (by simp [φ])
  have e1 : av W V (fun w => φ (w i) * M w) y = p * c := by
    rw [← av_pull h.nn (erase_subset i V) (g := fun w => φ (w i))
      (fun a b hab => site_ext φ hab), mul_comm p c, hp, ← av_smul]
    refine av_congr_fun h.nn fun w _ hyw => ?_
    by_cases hw : w i = z i
    · rw [mul_comm]
      congr 1
      rw [av_site W i M hyw, hw, ← av_site W i M hyz]
    · simp [φ, hw]
  have e2 : av W V (fun w => φ (w i) * M w) y ≤ Real.exp 2 * K * p * av W V M y := by
    rw [← av_av h.nn hiV (fun w => φ (w i) * M w) y, ← av_av h.nn hiV M y, ← av_smul]
    refine av_mono h.nn fun w hw hyw => ?_
    have h1 : ∀ w', 0 < W w' → agreeOff {i} w w' →
        φ (w' i) * M w' ≤ Real.exp 2 * av W {i} M w * φ (w' i) := by
      intro w' _ hww'
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (hφ _)
      rw [← av_smul]
      refine (av_one h.nn {i} hw (M w')).symm.le.trans (av_mono h.nn fun w'' _ hw'' => ?_)
      exact hM w'' w' (agree_trans (agree_symm hw'') hww')
    refine (av_mono h.nn h1).trans ?_
    rw [av_smul]
    have h2 := dom_site h hy hw hyw hi hφ
    have h3 := av_nn h.nn {i} hM0 w
    calc Real.exp 2 * av W {i} M w * av W {i} (fun y => φ (y i)) w
        ≤ Real.exp 2 * av W {i} M w * (K * p) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg (Real.exp_pos 2).le h3)
      _ = _ := by ring
  rw [e1] at e2
  refine le_of_mul_le_mul_left (e2.trans_eq ?_) hppos
  ring

/-- The variance bound in terms of second moments. -/
theorem si_av (hT : 0 ≤ T) {V : Finset (Fin n)} {y : Coloring n q} (hy : 0 < W y)
    (u : Fin n → Fin q → ℝ) :
    av W V (fun z => (∑ i ∈ V, u i (z i) - av W V (fun z => ∑ i ∈ V, u i (z i)) y)^2) y ≤
      T * ∑ i ∈ V, av W V (fun z => (u i (z i))^2) y := by
  have h1 := h.si V y hy u
  simp only [var, expect_red h.nn V hy] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) hT)
  set m := av W V (fun z => u i (z i)) y with hm
  have : av W V (fun z => (u i (z i) - m)^2) y = av W V (fun z => (u i (z i))^2) y - m^2 := by
    have e : (fun z : Coloring n q => (u i (z i) - m)^2) =
        fun z => (u i (z i))^2 - (2*m * u i (z i) - m^2) := by funext z; ring
    rw [e, av_sub, av_sub, av_smul, av_one h.nn V hy, ← hm]
    ring
  rw [this]
  linarith [sq_nonneg m]

end

end Forest.RR.EI
