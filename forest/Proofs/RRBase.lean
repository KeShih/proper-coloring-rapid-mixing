import Proofs.LowerBlock
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Jensen

/-! Conditional entropies of a finite law with arbitrary support, for every set of
free sites. The functional `En W U f` is the mean conditional entropy of f given the
sites outside U. All pinnings of W are covered by the choice of U.

`Local` collects the hypotheses of the restriction criterion used for Theorem K. The
argument follows M. M. Halldórsson and C. Trehan, "Entropy tensorisation from random
restrictions", 2026, and is written independently of their formalization. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset Function
namespace Forest.RR

open Forest.Low (op redraw_nn redraw_row redraw_bal)

variable {n q : ℕ}

/-- Conditional mean given the sites outside U. -/
def av (W : Weight n q) (U : Finset (Fin n)) (f : Weight n q) : Weight n q := op (redraw W U) f

/-- Mean conditional entropy given the sites outside U. -/
def En (W : Weight n q) (U : Finset (Fin n)) (f : Weight n q) : ℝ :=
  expect W (fun x => xlog (f x)) - expect W (fun x => xlog (av W U f x))

/-- Conditional probability of color a at i, given all other colors. -/
def cnd (W : Weight n q) (i : Fin n) (y : Coloring n q) (a : Fin q) : ℝ :=
  redraw W {i} y (update y i a)

/-- Marginal probability of color a at i, given the colors of x outside U. -/
def mg (W : Weight n q) (U : Finset (Fin n)) (x : Coloring n q) (i : Fin n) (a : Fin q) : ℝ :=
  ∑ z, if z i = a then redraw W U x z else 0

/-- Hypotheses of the criterion. They concern the conditional laws given the colors
outside an arbitrary set U, i.e. every feasible pinning. -/
structure Local (W : Weight n q) (J : Fin n → Fin n → ℝ) (T K b L : ℝ) : Prop where
  nn : ∀ x, 0 ≤ W x
  pos : 0 < mass W
  /-- variance of sums of one-site functions -/
  si : ∀ (U : Finset (Fin n)) (x : Coloring n q), 0 < W x → ∀ u : Fin n → Fin q → ℝ,
    var (redraw W U x) (fun y => ∑ i ∈ U, u i (y i)) ≤
      T * ∑ i ∈ U, var (redraw W U x) (fun y => u i (y i))
  /-- bounded increase of a point probability -/
  dom : ∀ (U : Finset (Fin n)) (x y : Coloring n q), 0 < W x → 0 < W y → agreeOff U x y →
    ∀ i ∈ U, ∀ a, cnd W i y a ≤ K * mg W U x i a
  /-- one-sided comparison across a weak cut -/
  cmp : ∀ (F : Finset (Fin n)) (j : Fin n), j ∉ F → ∑ i ∈ F, J i j ≤ 1/16 →
    ∀ x y : Coloring n q, 0 < W x → 0 < W y → agreeOff (insert j F) x y →
      ∀ a, cnd W j y a ≤ (1 + 8 * ∑ i ∈ F, J i j) * mg W (insert j F) x j a
  /-- a common part of the update after a prescribed value -/
  low : ∀ (U : Finset (Fin n)) (x : Coloring n q), 0 < W x → ∀ i ∈ U, ∀ c a,
    b * mg W U x i c * mg W U x i a ≤
      ∑ y, if y i = c then redraw W U x y * cnd W i y a else 0
  jnn : ∀ i j, 0 ≤ J i j
  jsymm : ∀ i j, J i j = J j i
  jrow : ∀ i, ∑ j, J i j ≤ L

/-- Uniform tensorization at all sets of free sites. -/
def TensorAll (W : Weight n q) (C : ℝ) : Prop :=
  ∀ (U : Finset (Fin n)) (f : Weight n q), (∀ x, 0 ≤ f x) →
    En W U f ≤ C * ∑ i ∈ U, En W {i} f

/-! ### Elementary identities -/

theorem agree_refl (U : Finset (Fin n)) (x : Coloring n q) : agreeOff U x x := fun _ _ => rfl

theorem agree_symm {U : Finset (Fin n)} {x y : Coloring n q} (h : agreeOff U x y) :
    agreeOff U y x := fun i hi => (h i hi).symm

theorem agree_trans {U : Finset (Fin n)} {x y z : Coloring n q} (h : agreeOff U x y)
    (h' : agreeOff U y z) : agreeOff U x z := fun i hi => (h i hi).trans (h' i hi)

theorem agree_mono {F U : Finset (Fin n)} (hFU : F ⊆ U) {x y : Coloring n q}
    (h : agreeOff F x y) : agreeOff U x y := fun i hi => h i fun hc => hi (hFU hc)

theorem agree_update {U : Finset (Fin n)} {i : Fin n} (hi : i ∈ U) (x : Coloring n q)
    (a : Fin q) : agreeOff U x (update x i a) := fun j hj =>
  (update_of_ne (fun h => hj (by rw [h]; exact hi)) _ _).symm

theorem redraw_congr (W : Weight n q) {U : Finset (Fin n)} {x z : Coloring n q}
    (h : agreeOff U x z) : redraw W U x = redraw W U z := by
  have e : ∀ y, agreeOff U x y ↔ agreeOff U z y := fun y =>
    ⟨fun g => agree_trans (agree_symm h) g, fun g => agree_trans h g⟩
  funext y
  unfold redraw
  simp only [e]

theorem redraw_supp {W : Weight n q} {U : Finset (Fin n)} {x y : Coloring n q}
    (h : redraw W U x y ≠ 0) : agreeOff U x y ∧ W y ≠ 0 := by
  unfold redraw at h
  split_ifs at h with ha
  · exact ⟨ha, fun hw => h (by simp [hw])⟩
  · exact absurd rfl h

theorem av_congr (W : Weight n q) {U : Finset (Fin n)} {x z : Coloring n q}
    (h : agreeOff U x z) (f : Weight n q) : av W U f x = av W U f z := by
  unfold av op; rw [redraw_congr W h]

/-- Conditional means only read f on the support. -/
theorem av_congr_fun {W : Weight n q} (hW : ∀ x, 0 ≤ W x) {U : Finset (Fin n)}
    {f g : Weight n q} {x : Coloring n q}
    (h : ∀ y, 0 < W y → agreeOff U x y → f y = g y) : av W U f x = av W U g x := by
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : redraw W U x y = 0
  · rw [hy, zero_mul, zero_mul]
  · obtain ⟨h1, h2⟩ := redraw_supp hy
    rw [h y (lt_of_le_of_ne (hW y) (Ne.symm h2)) h1]

theorem av_nn {W : Weight n q} (hW : ∀ x, 0 ≤ W x) (U : Finset (Fin n)) {f : Weight n q}
    (hf : ∀ x, 0 ≤ f x) (x : Coloring n q) : 0 ≤ av W U f x :=
  sum_nonneg fun y _ => mul_nonneg (redraw_nn hW U x y) (hf y)

theorem av_add (W : Weight n q) (U : Finset (Fin n)) (f g : Weight n q) (x : Coloring n q) :
    av W U (fun y => f y + g y) x = av W U f x + av W U g x := by
  simp only [av, op, mul_add, sum_add_distrib]

theorem av_smul (W : Weight n q) (U : Finset (Fin n)) (c : ℝ) (f : Weight n q)
    (x : Coloring n q) : av W U (fun y => c * f y) x = c * av W U f x := by
  simp only [av, op, mul_sum]
  exact sum_congr rfl fun y _ => by ring

theorem av_one {W : Weight n q} (hW : ∀ x, 0 ≤ W x) (U : Finset (Fin n)) {x : Coloring n q}
    (hx : 0 < W x) (c : ℝ) : av W U (fun _ => c) x = c := by
  simp only [av, op, ← sum_mul, redraw_row hW U hx, one_mul]

/-- Functions of the exterior come out of a conditional mean. -/
theorem av_mul_const {W : Weight n q} (U : Finset (Fin n)) {g : Weight n q}
    {x : Coloring n q} (hg : ∀ y, agreeOff U x y → g y = g x) (f : Weight n q) :
    av W U (fun y => g y * f y) x = g x * av W U f x := by
  simp only [av, op, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : redraw W U x y = 0
  · rw [hy]; ring
  · rw [hg y (redraw_supp hy).1]; ring

theorem sum_av {W : Weight n q} (hW : ∀ x, 0 ≤ W x) (U : Finset (Fin n)) (f : Weight n q) :
    ∑ x, W x * av W U f x = ∑ x, W x * f x := by
  simp only [av, op, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rcases (hW y).eq_or_lt with hy | hy
  · rw [← hy, zero_mul]
    refine sum_eq_zero fun x _ => ?_
    rw [← mul_assoc, redraw_bal, ← hy]; ring
  · calc ∑ x, W x * (redraw W U x y * f y) = ∑ x, W y * f y * redraw W U y x :=
        sum_congr rfl fun x _ => by rw [← mul_assoc, redraw_bal]; ring
      _ = W y * f y := by rw [← mul_sum, redraw_row hW U hy, mul_one]

theorem expect_eq (W : Weight n q) (f : Weight n q) :
    expect W f = (∑ x, W x * f x) / mass W := by
  unfold expect prob
  rw [sum_div]
  exact sum_congr rfl fun x _ => by ring

theorem expect_av {W : Weight n q} (hW : ∀ x, 0 ≤ W x) (U : Finset (Fin n)) (f : Weight n q) :
    expect W (av W U f) = expect W f := by
  rw [expect_eq, expect_eq, sum_av hW]

theorem expect_mono {W : Weight n q} (hW : ∀ x, 0 ≤ W x) {f g : Weight n q}
    (h : ∀ x, 0 < W x → f x ≤ g x) : expect W f ≤ expect W g := by
  rw [expect_eq, expect_eq]
  refine div_le_div_of_nonneg_right (sum_le_sum fun x _ => ?_) (sum_nonneg fun x _ => hW x)
  rcases (hW x).eq_or_lt with hx | hx
  · rw [← hx, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (h x hx) hx.le

theorem expect_congr {W : Weight n q} (hW : ∀ x, 0 ≤ W x) {f g : Weight n q}
    (h : ∀ x, 0 < W x → f x = g x) : expect W f = expect W g :=
  le_antisymm (expect_mono hW fun x hx => (h x hx).le) (expect_mono hW fun x hx => (h x hx).ge)

/-- Tower property. -/
theorem av_av {W : Weight n q} (hW : ∀ x, 0 ≤ W x) {F U : Finset (Fin n)} (hFU : F ⊆ U)
    (f : Weight n q) (x : Coloring n q) : av W U (av W F f) x = av W U f x := by
  have key : ∑ y, (if agreeOff U x y then W y else 0) * av W F f y =
      ∑ y, (if agreeOff U x y then W y else 0) * f y := by
    let W' : Weight n q := fun y => if agreeOff U x y then W y else 0
    have hW' : ∀ y, 0 ≤ W' y := fun y => by
      simp only [W']; split_ifs; exacts [hW y, le_rfl]
    rw [← sum_av hW' F f]
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : agreeOff U x y
    · congr 1
      refine sum_congr rfl fun z _ => ?_
      congr 1
      have e : ∀ z, agreeOff F y z → W' z = W z := fun z hz =>
        if_pos (agree_trans hy (agree_mono hFU hz))
      unfold redraw
      by_cases hz : agreeOff F y z
      · rw [if_pos hz, if_pos hz, e z hz]
        congr 1
        refine sum_congr rfl fun w _ => ?_
        by_cases hw : agreeOff F y w
        · rw [if_pos hw, if_pos hw, e w hw]
        · rw [if_neg hw, if_neg hw]
      · rw [if_neg hz, if_neg hz]
    · simp only [W', if_neg hy, zero_mul]
  have hr : ∀ g : Weight n q, av W U g x =
      (∑ y, (if agreeOff U x y then W y else 0) * g y) /
        ∑ z, if agreeOff U x z then W z else 0 := by
    intro g
    simp only [av, op, redraw, sum_div]
    exact sum_congr rfl fun y _ => by split_ifs <;> ring
  rw [hr, hr, key]

theorem jensen {W : Weight n q} (hW : ∀ x, 0 ≤ W x) (U : Finset (Fin n)) {f : Weight n q}
    (hf : ∀ x, 0 ≤ f x) {x : Coloring n q} (hx : 0 < W x) :
    xlog (av W U f x) ≤ av W U (fun y => xlog (f y)) x := by
  have := Real.convexOn_mul_log.map_sum_le (t := univ) (w := fun y => redraw W U x y)
    (p := f) (fun y _ => redraw_nn hW U x y) (redraw_row hW U hx) (fun y _ => hf y)
  simpa only [smul_eq_mul, xlog, av, op] using this

theorem En_nonneg {W : Weight n q} (hW : ∀ x, 0 ≤ W x) (U : Finset (Fin n)) {f : Weight n q}
    (hf : ∀ x, 0 ≤ f x) : 0 ≤ En W U f := by
  unfold En
  rw [← expect_av hW U (fun x => xlog (f x)), sub_nonneg]
  exact expect_mono hW fun x hx => jensen hW U hf hx

/-- The chain rule. Redrawing F first uses up En W F f. -/
theorem En_chain {W : Weight n q} (hW : ∀ x, 0 ≤ W x) {F U : Finset (Fin n)} (hFU : F ⊆ U)
    (f : Weight n q) : En W U f = En W F f + En W U (av W F f) := by
  unfold En
  simp only [av_av hW hFU]
  ring

theorem En_mono {W : Weight n q} (hW : ∀ x, 0 ≤ W x) {F U : Finset (Fin n)} (hFU : F ⊆ U)
    {f : Weight n q} (hf : ∀ x, 0 ≤ f x) : En W F f ≤ En W U f := by
  rw [En_chain hW hFU]
  linarith [En_nonneg hW U (av_nn hW F hf)]

theorem av_empty {W : Weight n q} (f : Weight n q) {x : Coloring n q} (hx : 0 < W x) :
    av W ∅ f x = f x := by
  have e : ∀ y, agreeOff ∅ x y ↔ x = y := fun y =>
    ⟨fun h => funext fun i => h i (notMem_empty i), fun h => h ▸ agree_refl _ _⟩
  simp only [av, op, redraw, e, sum_ite_eq, mem_univ, if_true, ite_mul, zero_mul]
  rw [div_self hx.ne', one_mul]

theorem En_empty {W : Weight n q} (hW : ∀ x, 0 ≤ W x) (f : Weight n q) : En W ∅ f = 0 := by
  unfold En
  rw [sub_eq_zero]
  exact expect_congr hW fun x hx => by rw [av_empty f hx]

/-- En as a mean of the conditional entropies of the targets. -/
theorem En_eq {W : Weight n q} (hW : ∀ x, 0 ≤ W x) (U : Finset (Fin n)) (f : Weight n q) :
    En W U f = expect W (fun x => entropy (redraw W U x) f) := by
  have hrow : ∀ x, 0 < W x → ∀ g, expect (redraw W U x) g = av W U g x := by
    intro x hx g
    rw [expect_eq, mass, redraw_row hW U hx, div_one]; rfl
  have : expect W (fun x => entropy (redraw W U x) f) =
      expect W (fun x => av W U (fun y => xlog (f y)) x - xlog (av W U f x)) :=
    expect_congr hW fun x hx => by
      unfold entropy; rw [hrow x hx, hrow x hx]
  rw [this]
  unfold En
  rw [← expect_av hW U (fun x => xlog (f x))]
  simp only [expect, mul_sub, sum_sub_distrib]

theorem siteEntropy_eq {W : Weight n q} (hW : ∀ x, 0 ≤ W x) (f : Weight n q) (i : Fin n) :
    siteEntropy W f i = En W {i} f := (En_eq hW {i} f).symm

/-- One statement at all sets of free sites gives every feasible pinning. -/
theorem tensorizes_pin {W : Weight n q} (hW : ∀ x, 0 ≤ W x) {C : ℝ} (h : TensorAll W C)
    (S : Finset (Fin n)) (a : Coloring n q) (hp : 0 < mass (pin W S a)) :
    tensorizes (pin W S a) S C := by
  have hpn : ∀ x, 0 ≤ pin W S a x := fun x => by
    unfold pin; split_ifs; exacts [hW x, le_rfl]
  have hm : 0 < mass W := by
    refine hp.trans_le (sum_le_sum fun x _ => ?_)
    unfold pin; split_ifs; exacts [le_rfl, hW x]
  intro f hf
  let g : Weight n q := fun x => if agreeOff S x a then f x else 0
  have hg : ∀ x, 0 ≤ g x := fun x => by simp only [g]; split_ifs; exacts [hf x, le_rfl]
  -- On subsets of S the conditional laws of W and of the pinned law agree.
  have hred : ∀ F ⊆ S, ∀ x, agreeOff S x a → redraw (pin W S a) F x = redraw W F x := by
    intro F hF x hx
    have e : ∀ z, agreeOff F x z → pin W S a z = W z := fun z hz =>
      if_pos (agree_trans (agree_symm (agree_mono hF hz)) hx)
    funext y
    unfold redraw
    by_cases hy : agreeOff F x y
    · rw [if_pos hy, if_pos hy, e y hy]
      congr 1
      refine sum_congr rfl fun z _ => ?_
      by_cases hz : agreeOff F x z
      · rw [if_pos hz, if_pos hz, e z hz]
      · rw [if_neg hz, if_neg hz]
    · rw [if_neg hy, if_neg hy]
  have hav : ∀ F ⊆ S, ∀ x, av W F g x = if agreeOff S x a then av (pin W S a) F f x else 0 := by
    intro F hF x
    split_ifs with hx
    · simp only [av, op, hred F hF x hx]
      refine sum_congr rfl fun y _ => ?_
      by_cases hy : redraw W F x y = 0
      · rw [hy, zero_mul, zero_mul]
      · congr 1
        exact if_pos (agree_trans (agree_symm (agree_mono hF (redraw_supp hy).1)) hx)
    · refine sum_eq_zero fun y _ => ?_
      by_cases hy : redraw W F x y = 0
      · rw [hy, zero_mul]
      · rw [show g y = 0 from if_neg fun h' =>
          hx (agree_trans (agree_mono hF (redraw_supp hy).1) h'), mul_zero]
  have hEn : ∀ F ⊆ S, En W F g = mass (pin W S a) / mass W * En (pin W S a) F f := by
    intro F hF
    have h1 : ∀ φ ψ : Weight n q, (∀ x, φ x = if agreeOff S x a then ψ x else 0) →
        expect W φ = mass (pin W S a) / mass W * expect (pin W S a) ψ := by
      intro φ ψ hφ
      rw [expect_eq, expect_eq, div_mul_div_comm, mul_comm (mass (pin W S a)),
        mul_div_mul_right _ _ hp.ne']
      congr 1
      refine sum_congr rfl fun x _ => ?_
      rw [hφ]; unfold pin; split_ifs <;> simp
    unfold En
    rw [h1 (fun x => xlog (g x)) (fun x => xlog (f x)) (fun x => by
        simp only [g]; split_ifs <;> simp [xlog]),
      h1 (fun x => xlog (av W F g x)) (fun x => xlog (av (pin W S a) F f x)) (fun x => by
        simp only [hav F hF]; split_ifs <;> simp [xlog])]
    ring
  have key := h S g hg
  rw [hEn S subset_rfl, sum_congr rfl fun i hi => hEn {i} (singleton_subset_iff.mpr hi),
    ← mul_sum, mul_left_comm] at key
  have key' := le_of_mul_le_mul_left key (div_pos hp hm)
  have hmean : ∀ x, 0 < pin W S a x → av (pin W S a) S f x = expect (pin W S a) f := by
    intro x hx
    have hxa : agreeOff S x a := by
      by_contra hc
      rw [pin, if_neg hc] at hx
      exact lt_irrefl _ hx
    have e : ∀ z, agreeOff S x z ↔ agreeOff S z a := fun z =>
      ⟨fun g => agree_trans (agree_symm g) hxa, fun g => agree_trans hxa (agree_symm g)⟩
    have e' : ∀ z, (if agreeOff S x z then pin W S a z else 0) = pin W S a z := by
      intro z
      by_cases hz : agreeOff S z a
      · rw [if_pos ((e z).mpr hz)]
      · rw [if_neg (fun g => hz ((e z).mp g)), pin, if_neg hz]
    rw [expect_eq, sum_div]
    refine sum_congr rfl fun y _ => ?_
    unfold redraw
    simp only [e']
    rw [← mass, mul_div_right_comm]
    by_cases hy : agreeOff S x y
    · rw [if_pos hy]
    · rw [if_neg hy, pin, if_neg (fun g => hy ((e y).mpr g))]; ring
  have htop : entropy (pin W S a) f = En (pin W S a) S f := by
    have h2 : expect (pin W S a) (fun x => xlog (av (pin W S a) S f x)) =
        xlog (expect (pin W S a) f) := by
      refine (expect_congr hpn (g := fun _ => xlog (expect (pin W S a) f))
        fun x hx => by rw [hmean x hx]).trans ?_
      rw [expect_eq (pin W S a) (fun _ => _), ← sum_mul]
      exact mul_div_cancel_left₀ _ hp.ne'
    unfold En entropy
    rw [h2]
  rw [htop]
  simpa only [siteEntropy_eq hpn] using key'

end Forest.RR
