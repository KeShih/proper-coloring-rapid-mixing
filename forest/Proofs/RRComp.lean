import Proofs.RRBase
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Two observations whose joint law is almost dominated by the product of its marginals.
Redrawing a set F raises the cost at an outside site j by a multiple of the interaction
between F and j only. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset Function
namespace Forest.RR

open Forest.Low (op redraw_nn redraw_row redraw_bal)

variable {n q : ℕ} {W : Weight n q}

theorem av_mono (hW : ∀ x, 0 ≤ W x) {U : Finset (Fin n)} {f g : Weight n q} {x : Coloring n q}
    (h : ∀ y, 0 < W y → agreeOff U x y → f y ≤ g y) : av W U f x ≤ av W U g x := by
  refine sum_le_sum fun y _ => ?_
  by_cases hy : redraw W U x y = 0
  · rw [hy, zero_mul, zero_mul]
  · obtain ⟨h1, h2⟩ := redraw_supp hy
    exact mul_le_mul_of_nonneg_left (h y (lt_of_le_of_ne (hW y) (Ne.symm h2)) h1)
      (redraw_nn hW U x y)

theorem av_sub (W : Weight n q) (U : Finset (Fin n)) (f g : Weight n q) (x : Coloring n q) :
    av W U (fun y => f y - g y) x = av W U f x - av W U g x := by
  simp only [av, op, mul_sub, sum_sub_distrib]

theorem redraw_pos (hW : ∀ x, 0 ≤ W x) {U : Finset (Fin n)} {x y : Coloring n q}
    (hy : 0 < W y) (h : agreeOff U x y) : 0 < redraw W U x y := by
  unfold redraw
  rw [if_pos h]
  refine div_pos hy (sum_pos' (fun z _ => ?_) ⟨y, mem_univ y, ?_⟩)
  · split_ifs; exacts [hW z, le_rfl]
  · rw [if_pos h]; exact hy

/-- A nonnegative function vanishes on the support when its conditional mean does. -/
theorem av_eq_zero (hW : ∀ x, 0 ≤ W x) {U : Finset (Fin n)} {f : Weight n q}
    (hf : ∀ x, 0 ≤ f x) {x : Coloring n q} (h : av W U f x = 0) {y : Coloring n q}
    (hy : 0 < W y) (hxy : agreeOff U x y) : f y = 0 := by
  have := (sum_eq_zero_iff_of_nonneg
    (fun y _ => mul_nonneg (redraw_nn hW U x y) (hf y))).mp h y (mem_univ y)
  exact (mul_eq_zero.mp this).resolve_left (redraw_pos hW hy hxy).ne'

theorem av_pos (hW : ∀ x, 0 ≤ W x) {U : Finset (Fin n)} {f : Weight n q} (hf : ∀ x, 0 ≤ f x)
    {x : Coloring n q} (hx : 0 < W x) (hfx : 0 < f x) : 0 < av W U f x :=
  lt_of_le_of_ne (av_nn hW U hf x) fun h =>
    hfx.ne' (av_eq_zero hW hf h.symm hx (agree_refl U x))

/-- Conditional mean over a single site. -/
theorem av_single (W : Weight n q) (i : Fin n) (g : Weight n q) (y : Coloring n q) :
    av W {i} g y = ∑ c, cnd W i y c * g (update y i c) := by
  unfold av op cnd
  symm
  refine (sum_image (s := (univ : Finset (Fin q))) (g := fun c => update y i c)
    (f := fun z => redraw W {i} y z * g z) ?_).symm.trans ?_
  · intro c _ c' _ h
    simpa using congrFun h i
  · refine sum_subset (subset_univ _) fun z _ hz => ?_
    have : redraw W {i} y z = 0 := by
      by_contra hc
      refine hz (mem_image.mpr ⟨z i, mem_univ _, ?_⟩)
      funext j
      by_cases hj : j = i
      · subst hj; rw [update_self]
      · rw [update_of_ne hj]
        exact (redraw_supp hc).1 j (by simpa using hj)
    rw [this, zero_mul]

/-- Means of one-site functions in terms of the marginal. -/
theorem av_mg (W : Weight n q) (U : Finset (Fin n)) (x : Coloring n q) (i : Fin n)
    (g : Fin q → ℝ) : av W U (fun y => g (y i)) x = ∑ c, mg W U x i c * g c := by
  unfold av op mg
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true]

theorem mg_nn (hW : ∀ x, 0 ≤ W x) (U : Finset (Fin n)) (x : Coloring n q) (i : Fin n)
    (c : Fin q) : 0 ≤ mg W U x i c :=
  sum_nonneg fun z _ => by split_ifs; exacts [redraw_nn hW U x z, le_rfl]

theorem mg_sum (hW : ∀ x, 0 ≤ W x) (U : Finset (Fin n)) {x : Coloring n q} (hx : 0 < W x)
    (i : Fin n) : ∑ c, mg W U x i c = 1 := by
  have := av_mg W U x i (fun _ => 1)
  rw [av_one hW U hx] at this
  simpa using this.symm

theorem sqrt_dist_le {a : ℝ} (ha : 0 ≤ a) : (√a - 1)^2 ≤ xlog a - a + 1 := by
  rcases ha.eq_or_lt with rfl | h
  · simp [xlog]
  · have hs := Real.sqrt_pos.mpr h
    have h1 := Real.one_sub_inv_le_log_of_pos hs
    have h2 : Real.log (√a) = Real.log a / 2 := Real.log_sqrt ha
    have h3 := Real.sq_sqrt ha
    rw [h2] at h1
    have h4 : a * (1 - (√a)⁻¹) = a - √a := by
      rw [mul_sub, mul_one]; congr 1
      nth_rewrite 1 [← h3]; field_simp
    have h5 := mul_le_mul_of_nonneg_left h1 ha
    unfold xlog
    rw [h4] at h5
    nlinarith

/-- Two-observation inequality at a fixed exterior. -/
theorem two_obs_point (hW : ∀ x, 0 ≤ W x) {F : Finset (Fin n)} {j : Fin n} {t : ℝ}
    (ht : 0 ≤ t) {x : Coloring n q} (hx : 0 < W x)
    (hc : ∀ y, 0 < W y → agreeOff (insert j F) x y → ∀ a,
      cnd W j y a ≤ (1 + t) * mg W (insert j F) x j a)
    {f : Weight n q} (hf : ∀ x, 0 ≤ f x) :
    let U := insert j F
    let u := av W F f
    let v := av W {j} f
    let m := av W U f x
    av W U (fun y => xlog (u y)) x + av W U (fun y => xlog (v y)) x
        - av W U (fun y => xlog (f y)) x - xlog m ≤
      2 * t * (av W U (fun y => xlog (u y)) x + av W U (fun y => xlog (v y)) x - 2 * xlog m) := by
  intro U u v m
  have hFU : F ⊆ U := subset_insert _ _
  have hjU : {j} ⊆ U := singleton_subset_iff.mpr (mem_insert_self _ _)
  have hu : ∀ y, 0 ≤ u y := av_nn hW F hf
  have hv : ∀ y, 0 ≤ v y := av_nn hW {j} hf
  have hm : 0 ≤ m := av_nn hW U hf x
  have eu : av W U u x = m := av_av hW hFU f x
  have ev : av W U v x = m := av_av hW hjU f x
  rcases hm.eq_or_lt with h0 | hm0
  · -- the mean vanishes
    have z : ∀ g : Weight n q, (∀ y, 0 ≤ g y) → av W U g x = 0 →
        av W U (fun y => xlog (g y)) x = 0 := by
      intro g hg h
      rw [av_congr_fun hW (g := fun _ => 0) fun y hy hxy => by
        rw [av_eq_zero hW hg h hy hxy]; simp [xlog], av_one hW U hx]
    rw [z u hu (eu.trans h0.symm), z v hv (ev.trans h0.symm), z f hf h0.symm, ← h0]
    simp [xlog]
  -- The entropies of the two observations, read through f.
  have lu : av W U (fun y => xlog (u y)) x = av W U (fun y => Real.log (u y) * f y) x := by
    rw [← av_av hW hFU (fun y => Real.log (u y) * f y) x]
    refine av_congr_fun hW fun y _ _ => ?_
    rw [av_mul_const F (fun z hz => by rw [show u z = u y from (av_congr W hz f).symm]) f]
    exact mul_comm _ _
  have lv : av W U (fun y => xlog (v y)) x = av W U (fun y => Real.log (v y) * f y) x := by
    rw [← av_av hW hjU (fun y => Real.log (v y) * f y) x]
    refine av_congr_fun hW fun y _ _ => ?_
    rw [av_mul_const {j} (fun z hz => by rw [show v z = v y from (av_congr W hz f).symm]) f]
    exact mul_comm _ _
  let a : Weight n q := fun y => u y / m
  let b : Weight n q := fun y => v y / m
  have ha : ∀ y, 0 ≤ a y := fun y => div_nonneg (hu y) hm
  have hb : ∀ y, 0 ≤ b y := fun y => div_nonneg (hv y) hm
  have ea : av W U a x = 1 := by
    have : a = fun y => m⁻¹ * u y := by funext y; simp only [a]; ring
    rw [this, av_smul, eu, inv_mul_cancel₀ hm0.ne']
  have eb : av W U b x = 1 := by
    have : b = fun y => m⁻¹ * v y := by funext y; simp only [b]; ring
    rw [this, av_smul, ev, inv_mul_cancel₀ hm0.ne']
  let A := av W U (fun y => (√(a y) - 1)^2) x
  let B := av W U (fun y => (√(b y) - 1)^2) x
  -- First bound: log z ≤ z - 1.
  have h1 : av W U (fun y => xlog (u y)) x + av W U (fun y => xlog (v y)) x
        - av W U (fun y => xlog (f y)) x - xlog m ≤ m * (av W U (fun y => a y * b y) x - 1) := by
    have hp : ∀ y, 0 < W y → agreeOff U x y →
        Real.log (u y) * f y + Real.log (v y) * f y - xlog (f y) - Real.log m * f y ≤
          m * (a y * b y) - f y := by
      intro y hy _
      have hab : m * (a y * b y) = u y * v y / m := by simp only [a, b]; field_simp
      rw [hab]
      rcases (hf y).eq_or_lt with h | h
      · rw [← h]; simp only [mul_zero, xlog, zero_mul, sub_zero, add_zero]
        exact div_nonneg (mul_nonneg (hu y) (hv y)) hm
      · have hu0 : 0 < u y := av_pos hW hf hy h
        have hv0 : 0 < v y := av_pos hW hf hy h
        have hz : 0 < u y * v y / (f y * m) := by positivity
        have := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hz) h.le
        rw [Real.log_div (by positivity) (by positivity), Real.log_mul hu0.ne' hv0.ne',
          Real.log_mul h.ne' hm0.ne'] at this
        have e : f y * (u y * v y / (f y * m) - 1) = u y * v y / m - f y := by field_simp
        rw [e] at this
        unfold xlog
        linarith
    have := av_mono hW (U := U) (x := x) hp
    simp only [av_sub, av_add, av_smul] at this
    rw [lu, lv]
    have e : av W U f x = m := rfl
    rw [e] at this
    unfold xlog at this ⊢
    linarith
  -- Second bound: comparison with the product of the marginals.
  let R : ℝ → ℝ → ℝ := fun s r => s*r - s - r + 1 + 2*(√s - 1)^2 + 2*(√r - 1)^2
  have hR : ∀ s r, 0 ≤ s → 0 ≤ r → 0 ≤ R s r := by
    intro s r hs hr
    have : R s r = (√s*√r - 1)^2 + (√s + √r - 2)^2 := by
      simp only [R]
      nlinarith [Real.sq_sqrt hs, Real.sq_sqrt hr, Real.sq_sqrt (mul_nonneg hs hr),
        congrArg (fun z => z^2) (Real.sqrt_mul hs r), mul_pow (√s) (√r) 2]
    rw [this]; positivity
  let α : Fin q → ℝ := fun c => a (update x j c)
  have hα : ∀ y, agreeOff U x y → ∀ c, a (update y j c) = α c := by
    intro y hy c
    simp only [a, α]
    congr 1
    refine av_congr W (fun i hi => ?_) f
    by_cases hij : i = j
    · subst hij; rw [update_self, update_self]
    · rw [update_of_ne hij, update_of_ne hij]
      exact (hy i (by simp only [U, mem_insert, not_or]; exact ⟨hij, hi⟩)).symm
  have hα' : ∀ y, agreeOff U x y → a y = α (y j) := by
    intro y hy
    rw [← hα y hy (y j), update_eq_self]
  have hbu : ∀ y c, b (update y j c) = b y := by
    intro y c
    simp only [b]
    congr 1
    exact (av_congr W (agree_update (mem_singleton_self j) y c) f).symm
  have hmar : ∀ g : ℝ → ℝ, ∑ c, mg W U x j c * g (α c) = av W U (fun y => g (a y)) x := by
    intro g
    rw [← av_mg W U x j (fun c => g (α c))]
    exact av_congr_fun hW fun y _ hy => by rw [hα' y hy]
  have hER : av W U (fun y => R (a y) (b y)) x =
      av W U (fun y => a y * b y) x - 1 + 2*A + 2*B := by
    have : (fun y => R (a y) (b y)) = fun y => (((a y * b y - a y) - b y) + 1
        + 2*(√(a y) - 1)^2) + 2*(√(b y) - 1)^2 := by funext y; simp only [R]
    rw [this]
    simp only [av_add, av_sub, av_smul, av_one hW U hx]
    have ea' : av W U (fun y => a y) x = 1 := ea
    have eb' : av W U (fun y => b y) x = 1 := eb
    rw [ea', eb']
    ring
  have hcomp : av W U (fun y => R (a y) (b y)) x ≤ (1+t) * (2*A + 2*B) := by
    rw [← av_av hW hjU]
    have hpt : ∀ y, 0 < W y → agreeOff U x y →
        av W {j} (fun y => R (a y) (b y)) y ≤ (1+t) * (2*A + 2*(√(b y) - 1)^2) := by
      intro y hy hxy
      rw [av_single]
      calc ∑ c, cnd W j y c * R (a (update y j c)) (b (update y j c))
          = ∑ c, cnd W j y c * R (α c) (b y) :=
            sum_congr rfl fun c _ => by rw [hα y hxy, hbu]
        _ ≤ ∑ c, ((1+t) * mg W U x j c) * R (α c) (b y) :=
            sum_le_sum fun c _ => mul_le_mul_of_nonneg_right (hc y hy hxy c)
              (hR _ _ (ha _) (hb _))
        _ = (1+t) * (2*A + 2*(√(b y) - 1)^2) := by
            have e1 : ∑ c, mg W U x j c * α c = 1 := (hmar fun s => s).trans ea
            have e2 : ∑ c, mg W U x j c * (√(α c) - 1)^2 = A := hmar fun s => (√s - 1)^2
            have e3 := mg_sum hW U hx j
            have : ∀ c, ((1+t) * mg W U x j c) * R (α c) (b y) =
                (1+t) * ((b y - 1) * (mg W U x j c * α c)
                  + (1 - b y + 2*(√(b y) - 1)^2) * mg W U x j c
                  + 2 * (mg W U x j c * (√(α c) - 1)^2)) := fun c => by
              simp only [R]; ring
            simp only [this, ← mul_sum, sum_add_distrib, e1, e2, e3]
            ring
    refine (av_mono hW hpt).trans (le_of_eq ?_)
    rw [av_smul, av_add, av_one hW U hx, av_smul]
  -- Third bound: Hellinger is at most entropy.
  have hent : ∀ (w : Weight n q), (∀ y, 0 ≤ w y) → av W U w x = m →
      m * av W U (fun y => (√(w y / m) - 1)^2) x ≤ av W U (fun y => xlog (w y)) x - xlog m := by
    intro w hw hwm
    have hp : ∀ y, 0 < W y → agreeOff U x y →
        m * (√(w y / m) - 1)^2 ≤ xlog (w y) - Real.log m * w y - w y + m := by
      intro y _ _
      have := mul_le_mul_of_nonneg_left (sqrt_dist_le (div_nonneg (hw y) hm)) hm
      refine this.trans (le_of_eq ?_)
      rcases (hw y).eq_or_lt with h | h
      · rw [← h]; simp [xlog]
      · unfold xlog
        rw [Real.log_div h.ne' hm0.ne']
        field_simp
    have := av_mono hW (U := U) (x := x) hp
    simp only [av_sub, av_add, av_smul, av_one hW U hx] at this
    have e : av W U (fun y => w y) x = m := hwm
    rw [e] at this
    unfold xlog at this ⊢
    linarith
  have hA := hent u hu eu
  have hB := hent v hv ev
  have hab : av W U (fun y => a y * b y) x - 1 ≤ t * (2*A + 2*B) := by linarith
  calc _ ≤ m * (av W U (fun y => a y * b y) x - 1) := h1
    _ ≤ m * (t * (2*A + 2*B)) := mul_le_mul_of_nonneg_left hab hm
    _ = 2 * t * (m*A + m*B) := by ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hA' : m * A ≤ av W U (fun y => xlog (u y)) x - xlog m := hA
        have hB' : m * B ≤ av W U (fun y => xlog (v y)) x - xlog m := hB
        linarith

theorem expect_add (W : Weight n q) (f g : Weight n q) :
    expect W (fun x => f x + g x) = expect W f + expect W g := by
  simp only [expect, mul_add, sum_add_distrib]

theorem expect_sub (W : Weight n q) (f g : Weight n q) :
    expect W (fun x => f x - g x) = expect W f - expect W g := by
  simp only [expect, mul_sub, sum_sub_distrib]

theorem expect_smul (W : Weight n q) (c : ℝ) (f : Weight n q) :
    expect W (fun x => c * f x) = c * expect W f := by
  simp only [expect, mul_sum]
  exact sum_congr rfl fun x _ => by ring

/-- The cost at j after redrawing a set F with small interaction d with j. -/
theorem cross {J : Fin n → Fin n → ℝ} {T K b L : ℝ} (h : Local W J T K b L)
    {F : Finset (Fin n)} {j : Fin n} (hj : j ∉ F) {d : ℝ} (hd : ∑ i ∈ F, J i j ≤ d)
    (hd1 : d ≤ 1/64) {f : Weight n q} (hf : ∀ x, 0 ≤ f x) :
    En W {j} (av W F f) ≤ En W {j} f + 64 * d * (En W F f + En W {j} f) := by
  have hW := h.nn
  have hd0 : 0 ≤ d := (sum_nonneg fun i _ => h.jnn i j).trans hd
  set U := insert j F with hU
  have hFU : F ⊆ U := subset_insert _ _
  have hjU : {j} ⊆ U := singleton_subset_iff.mpr (mem_insert_self _ _)
  have hEF := En_nonneg hW F hf
  have hEj := En_nonneg hW {j} hf
  have hEU := En_nonneg hW U hf
  have key : 2 * En W U f - En W F f - En W {j} f ≤ (1 + 32*d) * En W U f := by
    have hp : ∀ x, 0 < W x → _ := fun x hx =>
      two_obs_point hW (F := F) (j := j) (t := 8*d) (by positivity) hx
        (fun y hy hxy a => (h.cmp F j hj (hd.trans (by linarith)) x y hx hy hxy a).trans
          (mul_le_mul_of_nonneg_right (by linarith) (mg_nn hW _ _ _ _))) hf
    have hE := expect_mono hW hp
    simp only [expect_sub, expect_add, expect_smul] at hE
    rw [← hU] at hE
    have e : ∀ g : Weight n q, expect W (fun x => av W U g x) = expect W g :=
      fun g => expect_av hW U g
    simp only [e] at hE
    have h1 := mul_nonneg hd0 hEF
    have h2 := mul_nonneg hd0 hEj
    unfold En at h1 h2 ⊢
    linarith
  have h1 : En W {j} (av W F f) ≤ En W U f - En W F f := by
    have := En_chain hW hFU f
    have h2 := En_mono hW hjU (av_nn hW F hf)
    linarith
  have h2 : En W U f ≤ (1 + 64*d) * (En W F f + En W {j} f) := by
    have h3 : (1 - 32*d) * En W U f ≤ En W F f + En W {j} f := by linarith
    have h4 : 1 ≤ (1 + 64*d) * (1 - 32*d) := by nlinarith
    calc En W U f ≤ ((1 + 64*d) * (1 - 32*d)) * En W U f := le_mul_of_one_le_left hEU h4
      _ = (1 + 64*d) * ((1 - 32*d) * En W U f) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
  linarith

end Forest.RR
