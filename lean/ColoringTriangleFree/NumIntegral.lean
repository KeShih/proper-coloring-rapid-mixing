import ColoringTriangleFree.NumWitness
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Proposition N in Lean: the mean of the piecewise affine function `Ĵ`

For nondecreasing knot values `f`, with `Ĵ = pwAff f`:

* `integral_pwAff`: `∫₀^y Ĵ = primR f y` (closed form);
* `mean_le`: `∫₀¹ Ĵ(1 - c - u t) du ≤ Ĵ(y_m) + K(c)/t`, where `K` is the chord of
  `Φ(1 - ·)`, `Φ(y) = ∫_{y_m}^y (Ĵ - Ĵ(y_m))`, between `c0` and `c1` (convexity of the primitive
  of a nondecreasing function);
* `mean_le_const`: `∫₀¹ Ĵ(1 - c - u t) du ≤ Ĵ(1 - c0)`.

The auxiliary facts about `pwAff` used here (its affine form on a segment, its monotonicity) and
the description of `scanTab` are proved locally (names `ni_*`), so that this module does not
depend on the other soundness modules.
-/

open ColoringTriangleFree

namespace ColoringTriangleFree.Num

/-! ### Auxiliary facts about `pwAff` -/

theorem ni_idx_lower {x : ℝ} (hx : 0 ≤ x) : ((min 719 ⌊720 * x⌋₊ : ℕ) : ℝ) ≤ 720 * x :=
  (Nat.cast_le.2 (min_le_right _ _)).trans (Nat.floor_le (by positivity))

theorem ni_idx_upper {x : ℝ} (hx : x ≤ 1) : 720 * x ≤ ((min 719 ⌊720 * x⌋₊ : ℕ) : ℝ) + 1 := by
  rcases le_total ⌊720 * x⌋₊ 719 with h | h
  · rw [min_eq_right h]; exact (Nat.lt_floor_add_one _).le
  · rw [min_eq_left h]; push_cast; linarith

theorem ni_pwAff_eq (f : ℕ → ℝ) (x : ℝ) :
    pwAff f x = f (min 719 ⌊720 * x⌋₊) + (f (min 719 ⌊720 * x⌋₊ + 1) - f (min 719 ⌊720 * x⌋₊)) *
      (720 * x - ((min 719 ⌊720 * x⌋₊ : ℕ) : ℝ)) := by
  unfold pwAff; ring

/-- On the segment `[l/720, (l+1)/720]`, `pwAff f` is the affine interpolant of `f l`, `f (l+1)`
(same statement as `pwAff_seg`). -/
theorem ni_pwAff_seg (f : ℕ → ℝ) {l : ℕ} (hl : l < 720) {x : ℝ} (h0 : (l : ℝ) / 720 ≤ x)
    (h1 : x ≤ ((l : ℝ) + 1) / 720) :
    pwAff f x = (1 - (720 * x - (l : ℝ))) * f l + (720 * x - (l : ℝ)) * f (l + 1) := by
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hlx : (l : ℝ) ≤ 720 * x := by linarith
  have hxl : 720 * x ≤ (l : ℝ) + 1 := by linarith
  have hx0 : 0 ≤ 720 * x := by linarith
  rcases lt_or_eq_of_le hxl with hlt | heq
  · have hfl : ⌊720 * x⌋₊ = l := (Nat.floor_eq_iff hx0).2 ⟨hlx, hlt⟩
    have hm : min 719 ⌊720 * x⌋₊ = l := by rw [hfl]; omega
    unfold pwAff; rw [hm]
  · have hfl : ⌊720 * x⌋₊ = l + 1 :=
      (Nat.floor_eq_iff hx0).2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    rcases Nat.lt_or_ge l 719 with hl' | hl'
    · have hm : min 719 ⌊720 * x⌋₊ = l + 1 := by rw [hfl]; omega
      unfold pwAff; rw [hm, heq]; push_cast; ring
    · have hm : min 719 ⌊720 * x⌋₊ = l := by rw [hfl]; omega
      unfold pwAff; rw [hm]

theorem ni_knot_mono (f : ℕ → ℝ) (hf : ∀ k < 720, f k ≤ f (k + 1)) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ 720) : f i ≤ f j := by
  induction j with
  | zero => rw [Nat.le_zero.1 hij]
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hij with h | h
    · rw [h]
    · exact (ih (by omega) (by omega)).trans (hf j (by omega))

/-- For nondecreasing knot values, `pwAff f` is nondecreasing on `[0,1]` (same statement as
`pwAff_monotoneOn`). -/
theorem ni_pwAff_mono (f : ℕ → ℝ) (hf : ∀ k < 720, f k ≤ f (k + 1)) :
    MonotoneOn (pwAff f) (Set.Icc 0 1) := by
  intro x hx y hy hxy
  rw [ni_pwAff_eq f x, ni_pwAff_eq f y]
  have hnm : min 719 ⌊720 * x⌋₊ ≤ min 719 ⌊720 * y⌋₊ :=
    min_le_min_left _ (Nat.floor_le_floor (by linarith))
  have hn : min 719 ⌊720 * x⌋₊ ≤ 719 := min_le_left _ _
  have hm : min 719 ⌊720 * y⌋₊ ≤ 719 := min_le_left _ _
  have hxl := ni_idx_lower hx.1
  have hxu := ni_idx_upper hx.2
  have hyl := ni_idx_lower hy.1
  have hyu := ni_idx_upper hy.2
  generalize min 719 ⌊720 * x⌋₊ = n at *
  generalize min 719 ⌊720 * y⌋₊ = m at *
  have hfn := hf n (by omega)
  have hfm := hf m (by omega)
  rcases Nat.eq_or_lt_of_le hnm with h | h
  · subst h
    nlinarith [mul_le_mul_of_nonneg_left (show 720 * x ≤ 720 * y by linarith) (sub_nonneg.2 hfn)]
  · have h' : f (n + 1) ≤ f m := ni_knot_mono f hf (by omega) (by omega)
    nlinarith [mul_nonneg (sub_nonneg.2 hfn) (show (0 : ℝ) ≤ n + 1 - 720 * x by linarith),
      mul_nonneg (sub_nonneg.2 hfm) (show (0 : ℝ) ≤ 720 * y - m by linarith)]

/-! ### Integrals over the segments -/

/-- The primitive of the affine piece number `k`, vanishing at `k/720`. -/
noncomputable def ni_segPrim (f : ℕ → ℝ) (k : ℕ) (u : ℝ) : ℝ :=
  f k * (u - (k : ℝ) / 720) +
    (f (k + 1) - f k) * 360 * ((u - (k : ℝ) / 720) * (u - (k : ℝ) / 720))

theorem ni_hasDerivAt_segPrim (f : ℕ → ℝ) (k : ℕ) (u : ℝ) :
    HasDerivAt (ni_segPrim f k)
      ((1 - (720 * u - (k : ℝ))) * f k + (720 * u - (k : ℝ)) * f (k + 1)) u := by
  have h1 : HasDerivAt (fun u : ℝ => u - (k : ℝ) / 720) 1 u := (hasDerivAt_id u).sub_const _
  have h2 := (h1.const_mul (f k)).add ((h1.mul h1).const_mul ((f (k + 1) - f k) * 360))
  refine h2.congr_deriv ?_
  ring

theorem ni_eqOn_seg (f : ℕ → ℝ) {k : ℕ} (hk : k < 720) {a b : ℝ}
    (ha0 : (k : ℝ) / 720 ≤ a) (ha1 : a ≤ ((k : ℝ) + 1) / 720)
    (hb0 : (k : ℝ) / 720 ≤ b) (hb1 : b ≤ ((k : ℝ) + 1) / 720) :
    Set.EqOn (pwAff f)
      (fun u => (1 - (720 * u - (k : ℝ))) * f k + (720 * u - (k : ℝ)) * f (k + 1))
      (Set.uIcc a b) := by
  intro u hu
  rcases Set.mem_uIcc.1 hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ni_pwAff_seg f hk (by linarith) (by linarith)
  · exact ni_pwAff_seg f hk (by linarith) (by linarith)

theorem ni_intervalIntegrable_seg (f : ℕ → ℝ) {k : ℕ} (hk : k < 720) {a b : ℝ}
    (ha0 : (k : ℝ) / 720 ≤ a) (ha1 : a ≤ ((k : ℝ) + 1) / 720)
    (hb0 : (k : ℝ) / 720 ≤ b) (hb1 : b ≤ ((k : ℝ) + 1) / 720) :
    IntervalIntegrable (pwAff f) MeasureTheory.volume a b :=
  ((by fun_prop : Continuous fun u : ℝ =>
      (1 - (720 * u - (k : ℝ))) * f k + (720 * u - (k : ℝ)) * f (k + 1)).continuousOn.congr
    (ni_eqOn_seg f hk ha0 ha1 hb0 hb1)).intervalIntegrable

theorem ni_integral_seg (f : ℕ → ℝ) {k : ℕ} (hk : k < 720) {a b : ℝ}
    (ha0 : (k : ℝ) / 720 ≤ a) (ha1 : a ≤ ((k : ℝ) + 1) / 720)
    (hb0 : (k : ℝ) / 720 ≤ b) (hb1 : b ≤ ((k : ℝ) + 1) / 720) :
    ∫ u in a..b, pwAff f u = ni_segPrim f k b - ni_segPrim f k a := by
  rw [intervalIntegral.integral_congr (ni_eqOn_seg f hk ha0 ha1 hb0 hb1)]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => ni_hasDerivAt_segPrim f k u)
    ((by fun_prop : Continuous fun u : ℝ =>
      (1 - (720 * u - (k : ℝ))) * f k + (720 * u - (k : ℝ)) * f (k + 1)).intervalIntegrable _ _)

/-- `∫₀^{k/720} pwAff f = preR f k` (and integrability up to the knot). -/
theorem ni_integral_knot (f : ℕ → ℝ) (k : ℕ) (hk : k ≤ 720) :
    IntervalIntegrable (pwAff f) MeasureTheory.volume 0 ((k : ℝ) / 720) ∧
      ∫ u in (0 : ℝ)..((k : ℝ) / 720), pwAff f u = preR f k := by
  induction k with
  | zero => simp [preR]
  | succ k ih =>
    obtain ⟨hI, hE⟩ := ih (by omega)
    have hk' : k < 720 := by omega
    have e1 : ((k + 1 : ℕ) : ℝ) / 720 = ((k : ℝ) + 1) / 720 := by push_cast; ring
    have hlo : (k : ℝ) / 720 ≤ ((k : ℝ) + 1) / 720 := by linarith
    have hseg := ni_intervalIntegrable_seg f hk' le_rfl hlo hlo le_rfl
    rw [e1]
    refine ⟨hI.trans hseg, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hI hseg, hE,
      ni_integral_seg f hk' le_rfl hlo hlo le_rfl]
    simp only [preR, ni_segPrim]
    ring

theorem ni_integral_zero (f : ℕ → ℝ) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    IntervalIntegrable (pwAff f) MeasureTheory.volume 0 y ∧
      ∫ u in (0 : ℝ)..y, pwAff f u = primR f y := by
  have hn : min 719 ⌊720 * y⌋₊ ≤ 719 := min_le_left _ _
  have hl := ni_idx_lower hy0
  have hu := ni_idx_upper hy1
  have h1 : ((min 719 ⌊720 * y⌋₊ : ℕ) : ℝ) / 720 ≤ y := by linarith
  have h2 : y ≤ (((min 719 ⌊720 * y⌋₊ : ℕ) : ℝ) + 1) / 720 := by linarith
  unfold primR
  generalize min 719 ⌊720 * y⌋₊ = n at *
  obtain ⟨hI, hE⟩ := ni_integral_knot f n (by omega)
  have hlo : (n : ℝ) / 720 ≤ ((n : ℝ) + 1) / 720 := by linarith
  have hseg := ni_intervalIntegrable_seg f (k := n) (by omega) le_rfl hlo h1 h2
  refine ⟨hI.trans hseg, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hI hseg, hE,
    ni_integral_seg f (k := n) (by omega) le_rfl hlo h1 h2]
  simp only [ni_segPrim]
  ring

/-! ### The main theorems -/

theorem integral_pwAff (f : ℕ → ℝ) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ∫ u in (0 : ℝ)..y, pwAff f u = primR f y := (ni_integral_zero f hy0 hy1).2

/-- `pwAff f` is integrable on every interval with ends in `[0,1]`. -/
theorem ni_pwAff_intervalIntegrable (f : ℕ → ℝ) {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) : IntervalIntegrable (pwAff f) MeasureTheory.volume a b :=
  (ni_integral_zero f ha.1 ha.2).1.symm.trans (ni_integral_zero f hb.1 hb.2).1

theorem ni_primR_sub (f : ℕ → ℝ) {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) : primR f b - primR f a = ∫ u in a..b, pwAff f u := by
  rw [← integral_pwAff f hb.1 hb.2, ← integral_pwAff f ha.1 ha.2]
  exact intervalIntegral.integral_interval_sub_left (ni_integral_zero f hb.1 hb.2).1
    (ni_integral_zero f ha.1 ha.2).1

theorem PhiR_nonneg (f : ℕ → ℝ) (hf : ∀ k < 720, f k ≤ f (k + 1)) {ym y : ℝ}
    (hym : ym ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ PhiR f ym y := by
  have hmono := ni_pwAff_mono f hf
  unfold PhiR
  rw [ni_primR_sub f hym hy]
  rcases le_total ym y with h | h
  · have hI : ∫ _ in ym..y, pwAff f ym ≤ ∫ u in ym..y, pwAff f u :=
      intervalIntegral.integral_mono_on h intervalIntegrable_const
        (ni_pwAff_intervalIntegrable f hym hy)
        (fun u hu => hmono hym ⟨by linarith [hu.1, hym.1], by linarith [hu.2, hy.2]⟩ hu.1)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hI
    linarith
  · have hI : ∫ u in y..ym, pwAff f u ≤ ∫ _ in y..ym, pwAff f ym :=
      intervalIntegral.integral_mono_on h (ni_pwAff_intervalIntegrable f hy hym)
        intervalIntegrable_const
        (fun u hu => hmono ⟨by linarith [hu.1, hy.1], by linarith [hu.2, hym.2]⟩ hym hu.2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hI
    rw [intervalIntegral.integral_symm]
    linarith

/-- `u ↦ pwAff f (1 - c - u t)` is integrable on `[0,1]` (it is antitone there). -/
theorem ni_comp_intervalIntegrable (f : ℕ → ℝ) (hf : ∀ k < 720, f k ≤ f (k + 1)) {c t : ℝ}
    (hc : 0 ≤ c) (ht : 0 ≤ t) (hct : c + t ≤ 1) :
    IntervalIntegrable (fun u => pwAff f (1 - c - u * t)) MeasureTheory.volume 0 1 := by
  apply AntitoneOn.intervalIntegrable
  rw [Set.uIcc_of_le zero_le_one]
  intro u hu v hv huv
  have h1 : u * t ≤ v * t := mul_le_mul_of_nonneg_right huv ht
  have h2 : v * t ≤ t := mul_le_of_le_one_left ht hv.2
  have h3 : 0 ≤ u * t := mul_nonneg hu.1 ht
  show pwAff f (1 - c - v * t) ≤ pwAff f (1 - c - u * t)
  exact ni_pwAff_mono f hf ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)

theorem mean_le (f : ℕ → ℝ) (hf : ∀ k < 720, f k ≤ f (k + 1)) {ym c0 c1 c t : ℝ}
    (hym : ym ∈ Set.Icc (0 : ℝ) 1) (hc0 : 0 ≤ c0) (hc : c0 ≤ c) (hc1 : c ≤ c1) (hc1' : c1 ≤ 1)
    (ht : 0 < t) (hct : c + t ≤ 1) :
    ∫ u in (0 : ℝ)..1, pwAff f (1 - c - u * t) ≤
      pwAff f ym +
        (PhiR f ym (1 - c0) + (PhiR f ym (1 - c1) - PhiR f ym (1 - c0)) * ((c - c0) / (c1 - c0))) /
          t := by
  have hmono := ni_pwAff_mono f hf
  have ha : (1 - c0) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hb : (1 - c1) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hy : (1 - c) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hyt : (1 - c - t) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  -- the mean as a difference of values of the primitive
  have hcv : ∫ u in (0 : ℝ)..1, pwAff f (1 - c - u * t) =
      t⁻¹ * (primR f (1 - c) - primR f (1 - c - t)) := by
    have e : (fun u => pwAff f (1 - c - u * t)) = fun u => pwAff f ((1 - c) - t * u) := by
      funext u; rw [mul_comm]
    rw [e, intervalIntegral.integral_comp_sub_mul (pwAff f) ht.ne', smul_eq_mul, mul_one,
      mul_zero, sub_zero, ni_primR_sub f hyt hy]
  rw [hcv]
  -- `Φ(1 - c - t) ≥ 0`
  have h1 := PhiR_nonneg f hf hym hyt
  unfold PhiR at h1 ⊢
  -- the chord parameter (`0/0 = 0` if `c1 = c0`)
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = (c - c0) / (c1 - c0) := ⟨_, rfl⟩
  rw [← hlam]
  have hlam' : 0 ≤ lam ∧ lam ≤ 1 ∧ lam * (c1 - c0) = c - c0 := by
    rcases eq_or_lt_of_le (hc.trans hc1) with h | h
    · have e1 : c1 - c0 = 0 := by linarith
      have e2 : c - c0 = 0 := by linarith
      have e3 : lam = 0 := by rw [hlam, e1, div_zero]
      refine ⟨by rw [e3], by rw [e3]; norm_num, by rw [e3, e2]; ring⟩
    · have hpos : 0 < c1 - c0 := sub_pos.2 h
      refine ⟨by rw [hlam]; exact div_nonneg (by linarith) hpos.le,
        by rw [hlam]; exact (div_le_one hpos).2 (by linarith), ?_⟩
      rw [hlam]; exact div_mul_cancel₀ _ hpos.ne'
  obtain ⟨hl0, hl1, hid⟩ := hlam'
  -- convexity of the primitive (integral of a nondecreasing function) along the chord
  have hA : pwAff f (1 - c) * (c - c0) ≤ primR f (1 - c0) - primR f (1 - c) := by
    rw [ni_primR_sub f hy ha]
    have hI : ∫ _ in (1 - c)..(1 - c0), pwAff f (1 - c) ≤ ∫ u in (1 - c)..(1 - c0), pwAff f u :=
      intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        (ni_pwAff_intervalIntegrable f hy ha)
        (fun u hu => hmono hy ⟨by linarith [hu.1, hy.1], by linarith [hu.2, ha.2]⟩ hu.1)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hI
    linarith
  have hB : primR f (1 - c) - primR f (1 - c1) ≤ pwAff f (1 - c) * (c1 - c) := by
    rw [ni_primR_sub f hb hy]
    have hI : ∫ u in (1 - c1)..(1 - c), pwAff f u ≤ ∫ _ in (1 - c1)..(1 - c), pwAff f (1 - c) :=
      intervalIntegral.integral_mono_on (by linarith) (ni_pwAff_intervalIntegrable f hb hy)
        intervalIntegrable_const
        (fun u hu => hmono ⟨by linarith [hu.1, hb.1], by linarith [hu.2, hy.2]⟩ hy hu.2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hI
    linarith
  have hkey : pwAff f (1 - c) * ((1 - lam) * (c - c0)) = pwAff f (1 - c) * (lam * (c1 - c)) := by
    congr 1; linear_combination -hid
  have hconv : primR f (1 - c) ≤ (1 - lam) * primR f (1 - c0) + lam * primR f (1 - c1) := by
    nlinarith [mul_le_mul_of_nonneg_left hA (by linarith : (0 : ℝ) ≤ 1 - lam),
      mul_le_mul_of_nonneg_left hB hl0, hkey]
  have hid' : pwAff f ym * (lam * (c1 - c0)) = pwAff f ym * (c - c0) := by rw [hid]
  rw [inv_mul_eq_div, div_le_iff₀ ht, add_mul, div_mul_cancel₀ _ ht.ne']
  linarith [h1, hconv, hid']

theorem mean_le_const (f : ℕ → ℝ) (hf : ∀ k < 720, f k ≤ f (k + 1)) {c0 c t : ℝ}
    (hc0 : 0 ≤ c0) (hc : c0 ≤ c) (ht : 0 ≤ t) (hct : c + t ≤ 1) :
    ∫ u in (0 : ℝ)..1, pwAff f (1 - c - u * t) ≤ pwAff f (1 - c0) := by
  calc ∫ u in (0 : ℝ)..1, pwAff f (1 - c - u * t) ≤ ∫ _ in (0 : ℝ)..1, pwAff f (1 - c0) :=
        intervalIntegral.integral_mono_on zero_le_one
          (ni_comp_intervalIntegrable f hf (hc0.trans hc) ht hct) intervalIntegrable_const
          (fun u hu => by
            have h1 : u * t ≤ t := mul_le_of_le_one_left ht hu.2
            have h3 : 0 ≤ u * t := mul_nonneg hu.1 ht
            exact ni_pwAff_mono f hf ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
              (by linarith))
    _ = pwAff f (1 - c0) := by simp

/-- Comparison of the integrals of a function below `pwAff f` on `[0,1]`, under the monotonicity
that `J_{l,z,j}` has (`OC.Jfun_mono`). -/
theorem integral_le_of_le (J : ℝ → ℝ) (hJ : ∀ a b : ℝ, a ≤ b → b ≤ 1 → J a ≤ J b) (f : ℕ → ℝ)
    (hf : ∀ k < 720, f k ≤ f (k + 1)) (hle : ∀ ξ : ℝ, 0 ≤ ξ → ξ ≤ 1 → J ξ ≤ pwAff f ξ)
    {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) (hct : c + t ≤ 1) :
    ∫ u in (0 : ℝ)..1, J (1 - c - u * t) ≤ ∫ u in (0 : ℝ)..1, pwAff f (1 - c - u * t) := by
  have hJi : IntervalIntegrable (fun u => J (1 - c - u * t)) MeasureTheory.volume 0 1 := by
    apply AntitoneOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    intro u hu v hv huv
    have h1 : u * t ≤ v * t := mul_le_mul_of_nonneg_right huv ht
    have h3 : 0 ≤ u * t := mul_nonneg hu.1 ht
    show J (1 - c - v * t) ≤ J (1 - c - u * t)
    exact hJ _ _ (by linarith) (by linarith)
  refine intervalIntegral.integral_mono_on zero_le_one hJi
    (ni_comp_intervalIntegrable f hf hc ht hct) (fun u hu => ?_)
  have h1 : u * t ≤ t := mul_le_of_le_one_left ht hu.2
  have h3 : 0 ≤ u * t := mul_nonneg hu.1 ht
  exact hle _ (by linarith) (by linarith)

/-! ### The rational counterparts -/

/-- The checker's segment index is the one used by `pwAff`. -/
theorem ni_segIdx_cast (y : ℚ) : segIdx y = min 719 ⌊720 * (y : ℝ)⌋₊ := by
  unfold segIdx
  congr 1
  rw [← Int.floor_toNat, show (720 : ℝ) * (y : ℝ) = ((y * 720 : ℚ) : ℝ) by push_cast; ring,
    Rat.floor_cast]
  rfl

-- (the hypothesis `hy` is not needed: both sides clamp negative arguments in the same way)
set_option linter.unusedVariables false in
theorem pwAffQ_cast (J : ℕ → ℚ) (y : ℚ) (hy : 0 ≤ y) :
    ((pwAffQ J y : ℚ) : ℝ) = pwAff (fun k => ((J k : ℚ) : ℝ)) (y : ℝ) := by
  simp only [pwAffQ, pwAff]
  rw [← ni_segIdx_cast y]
  push_cast
  ring

-- (the hypothesis `hy` is not needed: both sides clamp negative arguments in the same way)
set_option linter.unusedVariables false in
theorem primQ_cast (J pre : ℕ → ℚ)
    (hpre : ∀ k ≤ 719, ((pre k : ℚ) : ℝ) = preR (fun k => ((J k : ℚ) : ℝ)) k) (y : ℚ)
    (hy : 0 ≤ y) :
    ((primQ J pre y : ℚ) : ℝ) = primR (fun k => ((J k : ℚ) : ℝ)) (y : ℝ) := by
  have hk : segIdx y ≤ 719 := min_le_left _ _
  simp only [primQ, primR]
  rw [← ni_segIdx_cast y]
  push_cast [Rat.mkRat_eq_div]
  rw [hpre _ hk]

/-- The entries of `scanAux` are the iterates. -/
theorem ni_scanAux_getElem? {α : Type} (g : α → ℕ → α) (a : α) :
    ∀ (n i : ℕ) (cur : α) (acc : Array α), cur = iter g a i → acc.size = i + 1 →
      (∀ j ≤ i, acc[j]? = some (iter g a j)) →
      ∀ j ≤ i + n, (scanAux g n i cur acc)[j]? = some (iter g a j) := by
  intro n
  induction n with
  | zero =>
    intro i cur acc _ _ hacc j hj
    simpa [scanAux] using hacc j (by omega)
  | succ n ih =>
    intro i cur acc hcur hs hacc j hj
    simp only [scanAux]
    refine ih (i + 1) _ _ (by rw [hcur]; rfl) (by simp [hs]) ?_ j (by omega)
    intro j' hj'
    rw [Array.getElem?_push]
    split_ifs with h
    · rw [h, hs, hcur]; rfl
    · exact hacc j' (by omega)

/-- Same statement as `scanTab_getD`. -/
theorem ni_scanTab_getD {α : Type} (g : α → ℕ → α) (a : α) (n k : ℕ) (d : α) (h : k ≤ n) :
    (scanTab g a n).getD k d = iter g a k := by
  unfold scanTab
  rw [Array.getD_eq_getD_getElem?,
    ni_scanAux_getElem? g a n 0 a #[a] rfl rfl
      (by intro j hj; rw [Nat.le_zero.1 hj]; rfl) k (by omega)]
  rfl

/-- The prefix sums computed by the checker are the integrals `preR` of the interpolant. -/
theorem preArr_getD (J : ℕ → ℚ) {k : ℕ} (hk : k ≤ 720) :
    (((preArr J).getD k 0 : ℚ) : ℝ) = preR (fun i => ((J i : ℚ) : ℝ)) k := by
  unfold preArr
  rw [ni_scanTab_getD _ _ _ _ _ hk]
  clear hk
  induction k with
  | zero => simp [iter, preR]
  | succ k ih =>
    simp only [iter, preR] at ih ⊢
    push_cast
    rw [ih]

end ColoringTriangleFree.Num
