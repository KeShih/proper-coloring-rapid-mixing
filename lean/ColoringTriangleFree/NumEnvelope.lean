import ColoringTriangleFree.NumConst

/-!
# Proposition N in Lean: the bound `J ≤ Ĵ` (Subsection 7.2 of the paper)

* `envCert_sound`: the certificate bound for the envelope
  `w e^{1-t} (1 + K t - A w)₊` on a rectangle of `(w, t)`.
* `Jfun_le`: `J_{l,z,j}(ξ) ≤ Ĵ_{l,z,j}(ξ)` on `[0,1]`, where `Ĵ_{l,z,j}` is the piecewise affine
  interpolant of the knot values `JR l z j k` computed by the checker (`JArr`).

Proof outline.
* `expUp_sound`: `e^{1-t} = e^{1-i/1024} e^{-r}` with `i = ⌊1024 t⌋`, `0 ≤ r`, and
  `e^{-r} ≤ 1 - r + r²/2` (from `1 + r + r²/2 ≤ e^r`).
* `envCert_sound` (main branch, `envCert_core`): with `D = 1 + K t - A w`, the inequalities
  `w ≤ w₀ e^{(w-w₀)/w₀}` and `D ≤ D₀ e^{(D-D₀)/D₀}` (both from `1 + y ≤ e^y`) give
  `w e^{1-t} D ≤ w₀ e^{1-t₀} D₀ e^{g_w (w-w₀) + g_t (t-t₀)}`; the exponent is at most `sl` on the
  rectangle, and `e^σ ≤ fac`.  The other branches: the positive part vanishes, or the bound `5`
  (`OC.occEfun_le_five`).
* `eKnot_bound`: `eKnot l j Rm Rp k` bounds `h_j(k/720) E` for all parameters with
  `ξ' ∈ [(k-1)/720, (k+1)/720] ∩ [0,1]` (monotonicity of the integrand in `A` and `K`, the bounds
  of the slopes, of `ξ'/(s-δ)`, and of the ratio `w`).
* `Jfun_le`: on the segment `[k/720, (k+1)/720]` containing `ξ'`, `h_j(ξ')` is the affine
  combination of its knot values, so `h_j(ξ') E ≤ (1-σ) JR_k + σ JR_{k+1} = Ĵ(ξ') ≤ Ĵ(ξ)`.
-/

open ColoringTriangleFree

namespace ColoringTriangleFree.Num

/-! ### The upper bound of `e^{1-t}` -/

/-- `e^{-r} ≤ 1 - r + r²/2` for `r ≥ 0`. -/
private theorem exp_neg_le_quad {r : ℝ} (hr : 0 ≤ r) : Real.exp (-r) ≤ 1 - r + r * r / 2 := by
  have h1 := Real.quadratic_le_exp_of_nonneg hr
  have hpos : 0 < 1 + r + r ^ 2 / 2 := by positivity
  rw [Real.exp_neg]
  have h2 : (Real.exp r)⁻¹ ≤ (1 + r + r ^ 2 / 2)⁻¹ := inv_anti₀ hpos h1
  have h3 : (1 + r + r ^ 2 / 2)⁻¹ ≤ 1 - r + r * r / 2 := by
    rw [inv_eq_one_div, div_le_iff₀ hpos]
    nlinarith [sq_nonneg (r * r)]
  linarith

theorem expUp_sound (t : ℚ) (h0 : 0 ≤ t) (h7 : t ≤ 7) :
    Real.exp (1 - (t : ℝ)) ≤ ((expUp t : ℚ) : ℝ) := by
  unfold expUp
  dsimp only
  have hfl : (t * 1024).floor = ⌊t * 1024⌋ := rfl
  have hfl0 : 0 ≤ (t * 1024).floor := by rw [hfl]; exact Int.floor_nonneg.mpr (by linarith)
  have hiZ : (((t * 1024).floor.toNat : ℕ) : ℤ) = (t * 1024).floor := Int.toNat_of_nonneg hfl0
  have hiQ : (((t * 1024).floor.toNat : ℕ) : ℚ) ≤ t * 1024 := by
    have := Int.floor_le (t * 1024)
    rw [← hfl, ← hiZ] at this; exact_mod_cast this
  generalize (t * 1024).floor.toNat = i at hiQ ⊢
  have hi7 : i ≤ 7168 := by
    have : ((i : ℕ) : ℚ) ≤ 7168 := by linarith
    exact_mod_cast this
  have htab : expTab.getD i 3 = rdUp 50 (expHi (1 - mkRat i 1024)) := by
    unfold expTab
    exact tab_getD _ _ _ _ (by omega)
  rw [htab]
  have hmk : mkRat (i : ℤ) 1024 = (i : ℚ) / 1024 := by rw [Rat.mkRat_eq_div]; push_cast; ring
  have hr0 : (0 : ℚ) ≤ t - mkRat (↑i) 1024 := by rw [hmk]; linarith
  have hE : Real.exp (1 - (i : ℝ) / 1024) ≤ ((rdUp 50 (expHi (1 - mkRat ↑i 1024)) : ℚ) : ℝ) := by
    have h1 := le_expHi (1 - mkRat (↑i) 1024)
      (by
        rw [hmk]
        have : (0 : ℚ) ≤ (i : ℚ) / 1024 := div_nonneg (Nat.cast_nonneg _) (by norm_num)
        linarith)
    have h2 := le_rdUp_cast 50 (expHi (1 - mkRat (↑i) 1024))
    have h3 : (((1 - mkRat (↑i) 1024 : ℚ)) : ℝ) = 1 - (i : ℝ) / 1024 := by
      rw [hmk]; push_cast; ring
    rw [h3] at h1
    exact h1.trans h2
  generalize hr : t - mkRat (↑i) 1024 = r at hr0 ⊢
  have hrR : ((r : ℚ) : ℝ) = (t : ℝ) - (i : ℝ) / 1024 := by
    rw [← hr, hmk]; push_cast; ring
  have hsplit : Real.exp (1 - (t : ℝ)) =
      Real.exp (1 - (i : ℝ) / 1024) * Real.exp (-(r : ℝ)) := by
    rw [← Real.exp_add, hrR]; ring_nf
  have hq := exp_neg_le_quad (r := (r : ℝ)) (by exact_mod_cast hr0)
  refine le_trans ?_ (le_rdUp_cast PL _)
  push_cast
  rw [hsplit]
  exact mul_le_mul hE hq (Real.exp_pos _).le ((Real.exp_pos _).le.trans hE)

/-! ### The certificate of the envelope -/

/-- `e^x ≤ 1 + x + x²` for `0 ≤ x ≤ 1`. -/
private theorem exp_le_quad {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.exp x ≤ 1 + x + x * x := by
  have h := Real.exp_bound' h0 h1 (n := 2) (by norm_num)
  simp [Finset.sum_range_succ, Nat.factorial] at h
  nlinarith

/-- A linear function on an interval is at most the larger of its values at the ends. -/
private theorem mul_sub_le_max {g a b x c : ℝ} (ha : a ≤ x) (hb : x ≤ b) :
    g * (x - c) ≤ max (g * (b - c)) (g * (a - c)) := by
  rcases le_total 0 g with hg | hg
  · exact le_max_of_le_left (mul_le_mul_of_nonneg_left (by linarith) hg)
  · exact le_max_of_le_right (mul_le_mul_of_nonpos_left (by linarith) hg)

/-- `w ≤ w₀ exp((w - w₀)/w₀)` for `w₀ > 0` (from `1 + y ≤ e^y`). -/
private theorem le_mul_exp_div {w w0 : ℝ} (hw0 : 0 < w0) :
    w ≤ w0 * Real.exp ((w - w0) / w0) := by
  have h := Real.add_one_le_exp ((w - w0) / w0)
  have e : w0 * ((w - w0) / w0 + 1) = w := by field_simp; ring
  calc w = w0 * ((w - w0) / w0 + 1) := e.symm
    _ ≤ w0 * Real.exp ((w - w0) / w0) := mul_le_mul_of_nonneg_left h hw0.le

/-- The factor `fac` of `envCert` bounds `e^σ` for `σ ≤ sl ≤ 1`. -/
private theorem exp_le_fac {σ : ℝ} {sl : ℚ} (hσ : σ ≤ (sl : ℝ)) (hsl : ¬ 1 < sl) :
    Real.exp σ ≤ (((if sl ≤ 0 then 1 else 1 + sl + sl * sl : ℚ)) : ℝ) := by
  have hsl1 : (sl : ℝ) ≤ 1 := by exact_mod_cast not_lt.mp hsl
  split_ifs with h0
  · have h0R : (sl : ℝ) ≤ 0 := by exact_mod_cast h0
    push_cast
    calc Real.exp σ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  · have h0R : (0 : ℝ) ≤ (sl : ℝ) := by exact_mod_cast (le_of_lt (not_le.mp h0))
    push_cast
    exact (Real.exp_le_exp.mpr hσ).trans (exp_le_quad h0R hsl1)

/-- The main branch of `envCert`: for a certificate point `(w₀, t₀)` with `w₀ > 0`,
`D₀ = 1 + K t₀ - A w₀ > 0`, `0 ≤ t₀ ≤ 7`, and a factor `fac ≥ e^σ` for all `σ ≤ sl`, the
rounded product `w₀ e^{1-t₀} D₀ fac` bounds the integrand on the rectangle. -/
theorem envCert_core {A K T wlo whi w0 t0 D0 gw gt sl fac : ℚ}
    (hD0d : 1 + K * t0 - A * w0 = D0) (hgw : 1 / w0 - A / D0 = gw) (hgt : K / D0 - 1 = gt)
    (hsld : rdUp 30 (max (gw * (whi - w0)) (gw * (wlo - w0)) +
      max (gt * (T - t0)) (gt * (0 - t0))) = sl)
    (hw0 : 0 < w0) (hD0 : 0 < D0) (ht00 : 0 ≤ t0) (ht07 : t0 ≤ 7)
    (hfac : ∀ σ : ℝ, σ ≤ (sl : ℝ) → Real.exp σ ≤ (fac : ℝ))
    {w t : ℝ} (hw : 0 ≤ w) (hwl : (wlo : ℝ) ≤ w) (hwh : w ≤ (whi : ℝ))
    (ht0 : 0 ≤ t) (htT : t ≤ (T : ℝ)) :
    occEfun (A : ℝ) (K : ℝ) w t ≤
      ((rdUp PL (rdUp PL (w0 * expUp t0) * rdUp PL (D0 * fac)) : ℚ) : ℝ) := by
  have hw0R : (0 : ℝ) < (w0 : ℝ) := by exact_mod_cast hw0
  have hD0R : (0 : ℝ) < (D0 : ℝ) := by exact_mod_cast hD0
  have hexp0 := expUp_sound t0 ht00 ht07
  have hfac0 : (0 : ℝ) ≤ (fac : ℝ) := (Real.exp_pos _).le.trans (hfac (sl : ℝ) le_rfl)
  have hexpUp0 : (0 : ℝ) ≤ ((expUp t0 : ℚ) : ℝ) := (Real.exp_pos _).le.trans hexp0
  -- the rounded product dominates the exact product of the factors
  have hP1 : (w0 : ℝ) * ((expUp t0 : ℚ) : ℝ) ≤ ((rdUp PL (w0 * expUp t0) : ℚ) : ℝ) := by
    have := le_rdUp_cast PL (w0 * expUp t0); push_cast at this; exact this
  have hP2 : (D0 : ℝ) * (fac : ℝ) ≤ ((rdUp PL (D0 * fac) : ℚ) : ℝ) := by
    have := le_rdUp_cast PL (D0 * fac); push_cast at this; exact this
  have hP1n : 0 ≤ (w0 : ℝ) * ((expUp t0 : ℚ) : ℝ) := mul_nonneg hw0R.le hexpUp0
  have hP2n : 0 ≤ (D0 : ℝ) * (fac : ℝ) := mul_nonneg hD0R.le hfac0
  have hP : (w0 : ℝ) * ((expUp t0 : ℚ) : ℝ) * ((D0 : ℝ) * (fac : ℝ)) ≤
      ((rdUp PL (rdUp PL (w0 * expUp t0) * rdUp PL (D0 * fac)) : ℚ) : ℝ) := by
    have h1 : (w0 : ℝ) * ((expUp t0 : ℚ) : ℝ) * ((D0 : ℝ) * (fac : ℝ)) ≤
        ((rdUp PL (w0 * expUp t0) : ℚ) : ℝ) * ((rdUp PL (D0 * fac) : ℚ) : ℝ) :=
      mul_le_mul hP1 hP2 hP2n (hP1n.trans hP1)
    have h2 := le_rdUp_cast PL (rdUp PL (w0 * expUp t0) * rdUp PL (D0 * fac))
    push_cast at h2
    exact h1.trans h2
  refine le_trans ?_ hP
  -- the integrand at `(w, t)`
  set D : ℝ := 1 + (K : ℝ) * t - (A : ℝ) * w with hD
  unfold occEfun
  rcases le_or_gt D 0 with hDn | hDp
  · rw [max_eq_right hDn, mul_zero]
    exact mul_nonneg hP1n hP2n
  rw [max_eq_left hDp.le]
  -- `w ≤ w₀ e^{(w-w₀)/w₀}`, `D ≤ D₀ e^{(D-D₀)/D₀}`
  have hwle := le_mul_exp_div (w := w) hw0R
  have hDle := le_mul_exp_div (w := D) hD0R
  have hwD : w * D ≤
      (w0 : ℝ) * Real.exp ((w - w0) / w0) * ((D0 : ℝ) * Real.exp ((D - D0) / D0)) :=
    mul_le_mul hwle hDle hDp.le (hw.trans hwle)
  -- the exponent
  have hD0dR : 1 + (K : ℝ) * (t0 : ℝ) - (A : ℝ) * (w0 : ℝ) = (D0 : ℝ) := by
    have := congrArg (fun q : ℚ => (q : ℝ)) hD0d; push_cast at this; exact this
  have hgwR : 1 / (w0 : ℝ) - (A : ℝ) / (D0 : ℝ) = (gw : ℝ) := by
    have := congrArg (fun q : ℚ => (q : ℝ)) hgw; push_cast at this; exact this
  have hgtR : (K : ℝ) / (D0 : ℝ) - 1 = (gt : ℝ) := by
    have := congrArg (fun q : ℚ => (q : ℝ)) hgt; push_cast at this; exact this
  have hexpo : (w - w0) / w0 + (D - D0) / D0 + (-(t - t0)) =
      (gw : ℝ) * (w - w0) + (gt : ℝ) * (t - t0) := by
    rw [← hgwR, ← hgtR, hD, ← hD0dR]
    field_simp
    ring
  have hσ : (gw : ℝ) * (w - w0) + (gt : ℝ) * (t - t0) ≤ (sl : ℝ) := by
    have h1 : (gw : ℝ) * (w - w0) ≤ max ((gw : ℝ) * (whi - w0)) ((gw : ℝ) * (wlo - w0)) :=
      mul_sub_le_max hwl hwh
    have h2 : (gt : ℝ) * (t - t0) ≤ max ((gt : ℝ) * (T - t0)) ((gt : ℝ) * (0 - t0)) :=
      mul_sub_le_max (a := 0) ht0 htT
    have h3 := le_rdUp_cast 30 (max (gw * (whi - w0)) (gw * (wlo - w0)) +
      max (gt * (T - t0)) (gt * (0 - t0)))
    rw [hsld] at h3
    push_cast at h3
    linarith
  have hfacσ := hfac _ hσ
  have hsplit : Real.exp (1 - t) = Real.exp (1 - (t0 : ℝ)) * Real.exp (-(t - t0)) := by
    rw [← Real.exp_add]; ring_nf
  calc w * Real.exp (1 - t) * D
        = Real.exp (1 - (t0 : ℝ)) * Real.exp (-(t - t0)) * (w * D) := by
        rw [hsplit]; ring
    _ ≤ Real.exp (1 - (t0 : ℝ)) * Real.exp (-(t - t0)) *
        ((w0 : ℝ) * Real.exp ((w - w0) / w0) * ((D0 : ℝ) * Real.exp ((D - D0) / D0))) :=
        mul_le_mul_of_nonneg_left hwD (by positivity)
    _ = (w0 : ℝ) * Real.exp (1 - (t0 : ℝ)) * ((D0 : ℝ) *
        Real.exp ((w - w0) / w0 + (D - D0) / D0 + (-(t - t0)))) := by
        rw [Real.exp_add, Real.exp_add]; ring
    _ = (w0 : ℝ) * Real.exp (1 - (t0 : ℝ)) * ((D0 : ℝ) *
        Real.exp ((gw : ℝ) * (w - w0) + (gt : ℝ) * (t - t0))) := by rw [hexpo]
    _ ≤ (w0 : ℝ) * ((expUp t0 : ℚ) : ℝ) * ((D0 : ℝ) * (fac : ℝ)) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hexp0 hw0R.le)
          (mul_le_mul_of_nonneg_left hfacσ hD0R.le) (by positivity) hP1n

theorem envCert_sound (A K T wlo whi : ℚ) (hA : 1 / 2 ≤ A) (hK0 : 0 ≤ K) (hK2 : K ≤ 2)
    (hT : 0 ≤ T) {w t : ℝ} (hw0 : 0 ≤ w) (hwl : (wlo : ℝ) ≤ w) (hwh : w ≤ (whi : ℝ))
    (ht0 : 0 ≤ t) (htT : t ≤ (T : ℝ)) :
    occEfun (A : ℝ) (K : ℝ) w t ≤ ((envCert A K T wlo whi : ℚ) : ℝ) := by
  have hAR : (1 / 2 : ℝ) ≤ (A : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr hA
    push_cast at h
    exact h
  have hK0R : (0 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK0
  have hK2R : (K : ℝ) ≤ 2 := by exact_mod_cast hK2
  have h5 : occEfun (A : ℝ) (K : ℝ) w t ≤ 5 := OC.occEfun_le_five hAR hK0R hK2R hw0 ht0
  unfold envCert
  split_ifs with hfirst
  · -- the positive part vanishes on the whole rectangle
    have hfR : 1 + (K : ℝ) * (T : ℝ) - (A : ℝ) * (wlo : ℝ) ≤ 0 := by exact_mod_cast hfirst
    have hD : 1 + (K : ℝ) * t - (A : ℝ) * w ≤ 0 := by
      have h1 : (K : ℝ) * t ≤ (K : ℝ) * (T : ℝ) := mul_le_mul_of_nonneg_left htT hK0R
      have h2 : (A : ℝ) * (wlo : ℝ) ≤ (A : ℝ) * w := mul_le_mul_of_nonneg_left hwl (by linarith)
      linarith
    unfold occEfun
    rw [max_eq_right hD, mul_zero]
    simp
  · lift_lets
    intro t0c w0 t0 D0 gw gt sl fac
    by_cases hfb : w0 ≤ 0 ∨ D0 ≤ 0 ∨ t0 < 0 ∨ 7 < t0
    · -- fallback: the bound `5`
      rw [if_pos hfb]; push_cast; exact h5
    rw [if_neg hfb]
    by_cases hsl : 1 < sl
    · -- fallback: the bound `5`
      rw [if_pos hsl]; push_cast; exact h5
    rw [if_neg hsl]
    simp only [not_or, not_le, not_lt] at hfb
    exact envCert_core rfl rfl rfl rfl hfb.1 hfb.2.1 hfb.2.2.1 hfb.2.2.2
      (fun σ hσ => exp_le_fac hσ hsl) hw0 hwl hwh ht0 htT

/-! ### The knot values -/

/-- One step of a running maximum. -/
private theorem scan_max_mono (g : ℕ → ℚ) (a : ℚ) (k : ℕ) (hk : k < 720) :
    (scanTab (fun acc k => max acc (g (k + 1))) a 720).getD k 0 ≤
      (scanTab (fun acc k => max acc (g (k + 1))) a 720).getD (k + 1) 0 := by
  rw [scanTab_getD _ _ _ _ _ hk.le, scanTab_getD _ _ _ _ _ hk]
  show _ ≤ max _ _
  exact le_max_left _ _

/-- A running maximum dominates its terms. -/
private theorem le_scan_max (g : ℕ → ℚ) (k : ℕ) (hk : k ≤ 720) :
    g k ≤ (scanTab (fun acc k => max acc (g (k + 1))) (g 0) 720).getD k 0 := by
  rw [scanTab_getD _ _ _ _ _ hk]
  rcases k with _ | k
  · exact le_rfl
  · show _ ≤ max _ _
    exact le_max_right _ _

theorem JR_mono (l z j k : ℕ) (hk : k < 720) : JR l z j k ≤ JR l z j (k + 1) := by
  unfold JR JArr
  exact Rat.cast_le.mpr (scan_max_mono _ _ k hk)

/-- The knot values are running maxima of the knot bounds `eKnot`. -/
theorem eKnot_le_JR (l z j k : ℕ) (hk : k ≤ 720) :
    ((eKnot l j (sqrtLo (ratioLo z j * hQ z l)) (sqrtHi (ratioHi z j * hQ z (l + 1))) k : ℚ) :
      ℝ) ≤ JR l z j k := by
  unfold JR JArr
  exact Rat.cast_le.mpr
    (le_scan_max (fun k => eKnot l j (sqrtLo (ratioLo z j * hQ z l))
      (sqrtHi (ratioHi z j * hQ z (l + 1))) k) k hk)

/-! ### The envelope near a knot -/

/-- The integrand is nonincreasing in `A` and nondecreasing in `K` (for `w, t ≥ 0`). -/
private theorem occEfun_mono {A A' K K' w t : ℝ} (hA : A' ≤ A) (hK : K ≤ K') (hw : 0 ≤ w)
    (ht : 0 ≤ t) : occEfun A K w t ≤ occEfun A' K' w t := by
  unfold occEfun
  refine mul_le_mul_of_nonneg_left (max_le_max ?_ le_rfl) (mul_nonneg hw (Real.exp_pos _).le)
  have h1 : K * t ≤ K' * t := mul_le_mul_of_nonneg_right hK ht
  have h2 : A' * w ≤ A * w := mul_le_mul_of_nonneg_right hA hw
  linarith

/-- The entry of a table of `112 × 721` values. -/
private theorem tab_getD_jk {f : ℕ → ℕ → ℚ} {j k : ℕ} (hj : j < 112) (hk : k ≤ 720) (d : ℚ) :
    (tab (112 * 721) fun i => f (i / 721) (i % 721)).getD (j * 721 + k) d = f j k := by
  rw [tab_getD _ _ _ _ (by omega)]
  have h1 : (j * 721 + k) / 721 = j := by omega
  have h2 : (j * 721 + k) % 721 = k := by omega
  simp only [h1, h2]

/-- **The knot bound.**  `eKnot l j Rm Rp k` (with the numbers `Rm`, `Rp` of `JArr`) bounds
`h_j(k/720) E_{k(x), k(ξ'), ξ'/(s-δ)}(ρ √(h_z(x) β/(h_j(ξ') β')))` for all the parameters with
`ξ' ∈ [(k-1)/720, (k+1)/720] ∩ [0,1]`, `x ∈ I_l`, `β ∈ [B_{z+1} - δ, B_z - δ]`,
`β' ∈ [B_{j+1} - δ, B_j - δ]`. -/
theorem eKnot_bound (l : Fin 720) (z j : Fin 112) (k : ℕ) (hk : k ≤ 720)
    {ξ' x β β' : ℝ} (hξ0 : 0 ≤ ξ') (hξ1 : ξ' ≤ 1)
    (hξm : ((k - 1 : ℕ) : ℝ) / 720 ≤ ξ') (hξp : ξ' ≤ ((k : ℝ) + 1) / 720)
    (hx0 : (l : ℝ) / 720 ≤ x) (hx1 : x ≤ ((l : ℝ) + 1) / 720)
    (hβ0 : paperWitness.B z.succ - deltaG ≤ β) (hβ1 : β ≤ paperWitness.B z.castSucc - deltaG)
    (hβ'0 : paperWitness.B j.succ - deltaG ≤ β')
    (hβ'1 : β' ≤ paperWitness.B j.castSucc - deltaG) :
    hR j k * occE (slopeK x) (slopeK ξ') (ENNReal.ofReal (ξ' / (sG - deltaG)))
      (rhoG * Real.sqrt (paperWitness.h z x * β / (paperWitness.h j ξ' * β'))) ≤
    ((eKnot l j (sqrtLo (ratioLo z j * hQ z l)) (sqrtHi (ratioHi z j * hQ z (l + 1))) k : ℚ) :
      ℝ) := by
  -- basic facts
  have hlt : (l : ℕ) < 720 := l.isLt
  have hzt : (z : ℕ) < 112 := z.isLt
  have hjt : (j : ℕ) < 112 := j.isLt
  have hl0 : (0 : ℝ) ≤ (l : ℝ) / 720 := by positivity
  have hx : 0 ≤ x := hl0.trans hx0
  have hl1 : ((l : ℝ) + 1) / 720 ≤ 1 := by
    have : (l : ℝ) + 1 ≤ 720 := by exact_mod_cast hlt
    linarith
  have hx1' : x ≤ 1 := hx1.trans hl1
  have hkx := OC.slopeK_ge hx
  have hKξ0 := (OC.slopeK_pos hξ0).le
  have hKξ1 := OC.slopeK_le hξ1
  have hsd := OC.sG_sub_delta_pos
  set X0 := paperWitness.h z x * β / (paperWitness.h j ξ' * β') with hX0
  set w := rhoG * Real.sqrt X0 with hw
  have hw0 : 0 ≤ w := mul_nonneg OC.rhoG_pos.le (Real.sqrt_nonneg _)
  set E := occE (slopeK x) (slopeK ξ') (ENNReal.ofReal (ξ' / (sG - deltaG))) w with hE
  have hE5 : E ≤ 5 := OC.occE_le_five (by linarith) hKξ0 (by linarith) hw0 _
  have hRk : 1 / 500 ≤ hR j k := hR_lower j k hjt hk
  have hRk0 : 0 ≤ hR j k := le_trans (by norm_num) hRk
  have hQk : ((hQ j k : ℚ) : ℝ) = hR j k := hQ_cast j k hjt hk
  unfold eKnot
  lift_lets
  intro kp km sl A K wlo whi
  have hkp : kp = min (k + 1) 720 := rfl
  have hkm : km = k - 1 := rfl
  have hsl : sl = sHLo j km := rfl
  have hA : A = mkRat (72000 + 149 * (l : ℤ)) 144000 := rfl
  have hK : K = mkRat (72000 + 149 * (kp : ℤ)) 144000 := rfl
  have hwlo : wlo = rdDn PL (sqrtLo (ratioLo z j * hQ z l) / sHHi j kp) := rfl
  have hwhi : whi = rdUp PL (sqrtHi (ratioHi z j * hQ z (l + 1)) / sl) := rfl
  clear_value kp km sl A K wlo whi
  split_ifs with hsl0
  · -- fallback branch: `E ≤ 5`
    calc hR j k * E ≤ hR j k * 5 := mul_le_mul_of_nonneg_left hE5 hRk0
      _ = ((5 * hQ j k : ℚ) : ℝ) := by push_cast; rw [hQk]; ring
      _ ≤ _ := le_rdUp_cast PL _
  -- main branch
  have hsl_pos : 0 < sl := lt_of_not_ge hsl0
  have hkp720 : kp ≤ 720 := by omega
  have hkm720 : km ≤ 720 := by omega
  -- `ξ' ≤ kp/720`
  have hξkp : 720 * ξ' ≤ (kp : ℝ) := by
    rw [hkp]
    push_cast
    exact le_min (by linarith) (by linarith)
  have hξkp' : ξ' ≤ (kp : ℝ) / 720 := by linarith
  -- the table entries
  have hslv : sl = sqrtLo (hQ j km) := by
    rw [hsl]; unfold sHLo sHLoTab
    exact tab_getD_jk (f := fun a b => sqrtLo (hQ a b)) hjt hkm720 0
  have hshv : sHHi j kp = sqrtHi (hQ j kp) := by
    unfold sHHi sHHiTab
    exact tab_getD_jk (f := fun a b => sqrtHi (hQ a b)) hjt hkp720 1
  -- the knot heights
  have hRkm : 1 / 500 ≤ hR j km := hR_lower j km hjt hkm720
  have hQkm : ((hQ j km : ℚ) : ℝ) = hR j km := hQ_cast j km hjt hkm720
  have hRkp : 1 / 500 ≤ hR j kp := hR_lower j kp hjt hkp720
  have hQkp : ((hQ j kp : ℚ) : ℝ) = hR j kp := hQ_cast j kp hjt hkp720
  have hRl : 1 / 500 ≤ hR z l := hR_lower z l hzt hlt.le
  have hQl : ((hQ z l : ℚ) : ℝ) = hR z l := hQ_cast z l hzt hlt.le
  have hRl1 : 1 / 500 ≤ hR z (l + 1) := hR_lower z (l + 1) hzt hlt
  have hQl1 : ((hQ z (l + 1) : ℚ) : ℝ) = hR z (l + 1) := hQ_cast z (l + 1) hzt hlt
  -- `sl² ≤ h_j(km/720)`, `h_j(kp/720) ≤ sHHi²`
  have hslR : (0 : ℝ) < (sl : ℝ) := by exact_mod_cast hsl_pos
  have hsl_sq : (sl : ℝ) ^ 2 ≤ hR j km := by
    have h1 : (sl : ℝ) ≤ Real.sqrt (hR j km) := by rw [hslv, ← hQkm]; exact sqrtLo_le _
    have h2 := pow_le_pow_left₀ hslR.le h1 2
    rwa [Real.sq_sqrt (by linarith)] at h2
  have hsh_ge : Real.sqrt (hR j kp) ≤ (sHHi j kp : ℝ) := by
    rw [hshv, ← hQkp]; exact le_sqrtHi _
  have hsh_pos : (0 : ℝ) < (sHHi j kp : ℝ) :=
    lt_of_lt_of_le (Real.sqrt_pos.mpr (by linarith)) hsh_ge
  have hsh_sq : hR j kp ≤ (sHHi j kp : ℝ) ^ 2 := by
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsh_ge 2
    rwa [Real.sq_sqrt (by linarith)] at h2
  -- `Rm² ≤ ratioLo h_z(l/720)`, `ratioHi h_z((l+1)/720) ≤ Rp²`
  set Rm := sqrtLo (ratioLo z j * hQ z l) with hRm
  set Rp := sqrtHi (ratioHi z j * hQ z (l + 1)) with hRp
  have hrlo0 : (0 : ℝ) ≤ ((ratioLo z j : ℚ) : ℝ) := by exact_mod_cast ratioLo_nonneg z j
  have hBz1 := OC.B_ge paperWitness z.succ
  have hBj1 := OC.B_ge paperWitness j.succ
  have hβpos : 0 < β := by linarith
  have hβ'pos : 0 < β' := by linarith
  have hrhi0 : (0 : ℝ) ≤ ((ratioHi z j : ℚ) : ℝ) := by
    refine le_trans ?_ (le_ratioHi z j)
    have := OC.B_succ_le_castSucc paperWitness z
    exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by linarith)
  have hRm0 : (0 : ℝ) ≤ (Rm : ℝ) := by exact_mod_cast sqrtLo_nonneg _
  have hRm_sq : (Rm : ℝ) ^ 2 ≤ ((ratioLo z j : ℚ) : ℝ) * hR z l := by
    have h1 := sqrtLo_le (ratioLo z j * hQ z l)
    push_cast at h1
    rw [hQl] at h1
    have h2 := pow_le_pow_left₀ hRm0 h1 2
    rwa [Real.sq_sqrt (mul_nonneg hrlo0 (by linarith))] at h2
  have hRp0 : (0 : ℝ) ≤ (Rp : ℝ) := by exact_mod_cast sqrtHi_nonneg _
  have hRp_sq : ((ratioHi z j : ℚ) : ℝ) * hR z (l + 1) ≤ (Rp : ℝ) ^ 2 := by
    have h1 := le_sqrtHi (ratioHi z j * hQ z (l + 1))
    push_cast at h1
    rw [hQl1] at h1
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rwa [Real.sq_sqrt (mul_nonneg hrhi0 (by linarith))] at h2
  -- the heights at `x` and `ξ'` (the heights are nondecreasing)
  have hzl : hR z l ≤ paperWitness.h z x := by
    rw [← paperWitness_h_knot z (k := l) hlt.le]
    exact paperWitness.h_mono z ⟨hl0, by linarith⟩ ⟨hx, hx1'⟩ hx0
  have hzl1 : paperWitness.h z x ≤ hR z (l + 1) := by
    rw [← paperWitness_h_knot z (k := l + 1) hlt]
    refine paperWitness.h_mono z ⟨hx, hx1'⟩
      ⟨div_nonneg (Nat.cast_nonneg _) (by norm_num), ?_⟩ ?_
    · push_cast; exact hl1
    · push_cast; exact hx1
  have hjm : hR j km ≤ paperWitness.h j ξ' := by
    rw [← paperWitness_h_knot j (k := km) hkm720]
    refine paperWitness.h_mono j ⟨div_nonneg (Nat.cast_nonneg _) (by norm_num), ?_⟩ ⟨hξ0, hξ1⟩
      (hkm ▸ hξm)
    have : (km : ℝ) ≤ 720 := by exact_mod_cast hkm720
    linarith
  have hjp : paperWitness.h j ξ' ≤ hR j kp := by
    rw [← paperWitness_h_knot j (k := kp) hkp720]
    refine paperWitness.h_mono j ⟨hξ0, hξ1⟩
      ⟨div_nonneg (Nat.cast_nonneg _) (by norm_num), ?_⟩ hξkp'
    have : (kp : ℝ) ≤ 720 := by exact_mod_cast hkp720
    linarith
  have hhzx : 0 < paperWitness.h z x :=
    lt_of_lt_of_le (by norm_num) (paperWitness.h_lower z x ⟨hx, hx1'⟩)
  have hhjξ : 0 < paperWitness.h j ξ' :=
    lt_of_lt_of_le (by norm_num) (paperWitness.h_lower j ξ' ⟨hξ0, hξ1⟩)
  -- the square of the ratio `w`
  have hX0n : 0 ≤ X0 := by positivity
  have hw_sq : w ^ 2 = rhoG ^ 2 * X0 := by rw [hw, mul_pow, Real.sq_sqrt hX0n]
  have hY : w ^ 2 * paperWitness.h j ξ' = rhoG ^ 2 * (paperWitness.h z x * β / β') := by
    rw [hw_sq, hX0]; field_simp
  have hYlo : ((ratioLo z j : ℚ) : ℝ) * hR z l ≤
      rhoG ^ 2 * (paperWitness.h z x * β / β') := by
    have h1 := ratioLo_le z j
    have h2 : rhoG ^ 2 * (paperWitness.B z.succ - deltaG) /
        (paperWitness.B j.castSucc - deltaG) ≤ rhoG ^ 2 * β / β' := by
      rw [div_le_div_iff₀ (by linarith) hβ'pos]
      have h3 := mul_le_mul hβ0 hβ'1 hβ'pos.le hβpos.le
      have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg rhoG)
      linarith
    calc ((ratioLo z j : ℚ) : ℝ) * hR z l ≤ (rhoG ^ 2 * β / β') * paperWitness.h z x :=
          mul_le_mul (h1.trans h2) hzl (by linarith) (by positivity)
      _ = rhoG ^ 2 * (paperWitness.h z x * β / β') := by ring
  have hYhi : rhoG ^ 2 * (paperWitness.h z x * β / β') ≤
      ((ratioHi z j : ℚ) : ℝ) * hR z (l + 1) := by
    have h1 := le_ratioHi z j
    have h2 : rhoG ^ 2 * β / β' ≤
        rhoG ^ 2 * (paperWitness.B z.castSucc - deltaG) / (paperWitness.B j.succ - deltaG) := by
      rw [div_le_div_iff₀ hβ'pos (by linarith)]
      have h3 := mul_le_mul hβ1 hβ'0 (by linarith) (by linarith)
      have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg rhoG)
      linarith
    calc rhoG ^ 2 * (paperWitness.h z x * β / β') =
          (rhoG ^ 2 * β / β') * paperWitness.h z x := by ring
      _ ≤ ((ratioHi z j : ℚ) : ℝ) * hR z (l + 1) :=
          mul_le_mul (h2.trans h1) hzl1 hhzx.le hrhi0
  -- `wlo ≤ w ≤ whi`
  have hwlo_le : (wlo : ℝ) ≤ w := by
    have h1 : (wlo : ℝ) ≤ (Rm : ℝ) / (sHHi j kp : ℝ) := by
      rw [hwlo]; have := rdDn_le_cast PL (Rm / sHHi j kp); push_cast at this; exact this
    refine h1.trans ?_
    rw [div_le_iff₀ hsh_pos]
    have hrhs0 : 0 ≤ w * (sHHi j kp : ℝ) := mul_nonneg hw0 hsh_pos.le
    rw [← pow_le_pow_iff_left₀ hRm0 hrhs0 two_ne_zero]
    calc (Rm : ℝ) ^ 2 ≤ ((ratioLo z j : ℚ) : ℝ) * hR z l := hRm_sq
      _ ≤ rhoG ^ 2 * (paperWitness.h z x * β / β') := hYlo
      _ = w ^ 2 * paperWitness.h j ξ' := hY.symm
      _ ≤ w ^ 2 * hR j kp := mul_le_mul_of_nonneg_left hjp (sq_nonneg _)
      _ ≤ w ^ 2 * (sHHi j kp : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hsh_sq (sq_nonneg _)
      _ = (w * (sHHi j kp : ℝ)) ^ 2 := by ring
  have hwhi_ge : w ≤ (whi : ℝ) := by
    have h1 : (Rp : ℝ) / (sl : ℝ) ≤ (whi : ℝ) := by
      rw [hwhi]; have := le_rdUp_cast PL (Rp / sl); push_cast at this; exact this
    refine le_trans ?_ h1
    rw [le_div_iff₀ hslR]
    have hlhs0 : 0 ≤ w * (sl : ℝ) := mul_nonneg hw0 hslR.le
    rw [← pow_le_pow_iff_left₀ hlhs0 hRp0 two_ne_zero]
    calc (w * (sl : ℝ)) ^ 2 = w ^ 2 * (sl : ℝ) ^ 2 := by ring
      _ ≤ w ^ 2 * hR j km := mul_le_mul_of_nonneg_left hsl_sq (sq_nonneg _)
      _ ≤ w ^ 2 * paperWitness.h j ξ' := mul_le_mul_of_nonneg_left hjm (sq_nonneg _)
      _ = rhoG ^ 2 * (paperWitness.h z x * β / β') := hY
      _ ≤ ((ratioHi z j : ℚ) : ℝ) * hR z (l + 1) := hYhi
      _ ≤ (Rp : ℝ) ^ 2 := hRp_sq
  -- the parameters `A ≤ k(x)`, `k(ξ') ≤ K`, `ξ'/(s-δ) ≤ T`
  have hAR : (A : ℝ) = (72000 + 149 * (l : ℝ)) / 144000 := by
    rw [hA, Rat.mkRat_eq_div]; push_cast; ring
  have hKR : (K : ℝ) = (72000 + 149 * (kp : ℝ)) / 144000 := by
    rw [hK, Rat.mkRat_eq_div]; push_cast; ring
  have hAq : 1 / 2 ≤ A := by
    have h : ((1 / 2 : ℚ) : ℝ) ≤ (A : ℝ) := by
      rw [hAR]; push_cast
      have : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg _
      linarith
    exact_mod_cast h
  have hK0q : 0 ≤ K := by
    have h : ((0 : ℚ) : ℝ) ≤ (K : ℝ) := by
      rw [hKR]; push_cast
      have : (0 : ℝ) ≤ (kp : ℝ) := Nat.cast_nonneg _
      linarith
    exact_mod_cast h
  have hK2q : K ≤ 2 := by
    have h : (K : ℝ) ≤ ((2 : ℚ) : ℝ) := by
      rw [hKR]; push_cast
      have : (kp : ℝ) ≤ 720 := by exact_mod_cast hkp720
      linarith
    exact_mod_cast h
  have hTv : TkTab.getD kp 7 = rdUp PL (mkRat ((kp : ℤ) * 100000000) (720 * 15549999)) := by
    unfold TkTab; exact tab_getD _ _ _ _ (by omega)
  have hTR : ξ' / (sG - deltaG) ≤ ((TkTab.getD kp 7 : ℚ) : ℝ) := by
    rw [hTv]
    refine le_trans ?_ (le_rdUp_cast PL _)
    rw [Rat.mkRat_eq_div]
    push_cast
    unfold sG deltaG
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    linarith
  have hTq0 : 0 ≤ TkTab.getD kp 7 := by
    have h : ((0 : ℚ) : ℝ) ≤ ((TkTab.getD kp 7 : ℚ) : ℝ) := by
      push_cast
      exact le_trans (div_nonneg hξ0 hsd.le) hTR
    exact_mod_cast h
  -- the envelope
  have hEle : E ≤ ((envCert A K (TkTab.getD kp 7) wlo whi : ℚ) : ℝ) := by
    apply occE_le
    intro t ht0 htT
    have htT' : t ≤ ξ' / (sG - deltaG) :=
      (ENNReal.ofReal_le_ofReal_iff (div_nonneg hξ0 hsd.le)).mp htT
    calc occEfun (slopeK x) (slopeK ξ') w t ≤ occEfun (A : ℝ) (K : ℝ) w t := by
          refine occEfun_mono ?_ ?_ hw0 ht0
          · rw [hAR]; unfold slopeK; linarith
          · rw [hKR]; unfold slopeK; linarith
      _ ≤ _ := envCert_sound A K _ wlo whi hAq hK0q hK2q hTq0 hw0 hwlo_le hwhi_ge ht0
          (htT'.trans hTR)
  calc hR j k * E ≤ hR j k * ((envCert A K (TkTab.getD kp 7) wlo whi : ℚ) : ℝ) :=
        mul_le_mul_of_nonneg_left hEle hRk0
    _ = ((envCert A K (TkTab.getD kp 7) wlo whi * hQ j k : ℚ) : ℝ) := by
        push_cast; rw [hQk]; ring
    _ ≤ _ := le_rdUp_cast PL _

/-! ### `J ≤ Ĵ` -/

/-- The segment `[k/720, (k+1)/720]` of `pwAff` containing `y ∈ [0,1]`. -/
private theorem seg_mem {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    ((min 719 ⌊720 * y⌋₊ : ℕ) : ℝ) / 720 ≤ y ∧
      y ≤ (((min 719 ⌊720 * y⌋₊ : ℕ) : ℝ) + 1) / 720 := by
  have hfl := Nat.floor_le (show 0 ≤ 720 * y by linarith)
  have hlt := Nat.lt_floor_add_one (720 * y)
  constructor
  · have : ((min 719 ⌊720 * y⌋₊ : ℕ) : ℝ) ≤ (⌊720 * y⌋₊ : ℝ) :=
      Nat.cast_le.mpr (min_le_right _ _)
    rw [div_le_iff₀ (by norm_num)]
    linarith
  · rw [le_div_iff₀ (by norm_num)]
    rcases le_total ⌊720 * y⌋₊ 719 with h | h
    · rw [min_eq_right h]
      linarith
    · rw [min_eq_left h]
      push_cast
      linarith

/-- **`J ≤ Ĵ`** (display (7.1) of the paper, with the knot values computed by the checker). -/
theorem Jfun_le (l : Fin 720) (z j : Fin 112) {ξ : ℝ} (h0 : 0 ≤ ξ) (h1 : ξ ≤ 1) :
    paperWitness.Jfun l z j ξ ≤ pwAff (JR l z j) ξ := by
  rw [OC.Jfun_eq]
  have hmono := pwAff_monotoneOn (JR l z j) (fun k hk => JR_mono l z j k hk)
  apply csSup_le
  · -- the set is nonempty
    have hz := OC.B_succ_le_castSucc paperWitness z
    have hj := OC.B_succ_le_castSucc paperWitness j
    exact ⟨_, 0, (l : ℝ) / 720, paperWitness.B z.succ - deltaG, paperWitness.B j.succ - deltaG,
      le_rfl, h0, le_rfl, by linarith, le_rfl, by linarith, le_rfl, by linarith, rfl⟩
  rintro _ ⟨ξ', x, β, β', hξ0, hξξ, hx0, hx1, hβ0, hβ1, hβ'0, hβ'1, rfl⟩
  have hξ1 : ξ' ≤ 1 := hξξ.trans h1
  -- `Ĵ` is nondecreasing: it suffices to bound the element by `Ĵ(ξ')`
  refine le_trans ?_ (hmono ⟨hξ0, hξ1⟩ ⟨h0, h1⟩ hξξ)
  -- the segment `[k/720, (k+1)/720]` containing `ξ'`
  obtain ⟨hk0, hk1⟩ := seg_mem hξ0 hξ1
  set k := min 719 ⌊720 * ξ'⌋₊ with hkdef
  have hk719 : k < 720 := by rw [hkdef]; omega
  have hh : paperWitness.h j ξ' =
      (1 - (720 * ξ' - (k : ℝ))) * hR j k + (720 * ξ' - (k : ℝ)) * hR j (k + 1) := by
    rw [paperWitness_h]
    exact pwAff_seg (hR j) hk719 hk0 hk1
  rw [pwAff_seg (JR l z j) hk719 hk0 hk1]
  have hσ0 : 0 ≤ 720 * ξ' - (k : ℝ) := by
    rw [div_le_iff₀ (by norm_num)] at hk0
    linarith
  have hσ1 : 720 * ξ' - (k : ℝ) ≤ 1 := by
    rw [le_div_iff₀ (by norm_num)] at hk1
    linarith
  -- the bounds at the two knots of the segment
  have hm1 : ((k - 1 : ℕ) : ℝ) / 720 ≤ ξ' := by
    refine le_trans ?_ hk0
    have : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Nat.sub_le k 1)
    linarith
  have hm2 : ((k + 1 - 1 : ℕ) : ℝ) / 720 ≤ ξ' := by
    rw [Nat.add_sub_cancel]
    exact hk0
  have hp2 : ξ' ≤ (((k + 1 : ℕ) : ℝ) + 1) / 720 := by
    push_cast
    linarith
  have e1 := eKnot_bound l z j k (by omega) hξ0 hξ1 hm1 hk1 hx0 hx1 hβ0 hβ1 hβ'0 hβ'1
  have e2 := eKnot_bound l z j (k + 1) (by omega) hξ0 hξ1 hm2 hp2 hx0 hx1 hβ0 hβ1 hβ'0 hβ'1
  have j1 := eKnot_le_JR l z j k (by omega)
  have j2 := eKnot_le_JR l z j (k + 1) (by omega)
  set E := occE (slopeK x) (slopeK ξ') (ENNReal.ofReal (ξ' / (sG - deltaG)))
    (rhoG * Real.sqrt (paperWitness.h z x * β / (paperWitness.h j ξ' * β'))) with hE
  rw [hh]
  calc ((1 - (720 * ξ' - (k : ℝ))) * hR j k + (720 * ξ' - (k : ℝ)) * hR j (k + 1)) * E =
        (1 - (720 * ξ' - (k : ℝ))) * (hR j k * E) +
          (720 * ξ' - (k : ℝ)) * (hR j (k + 1) * E) := by ring
    _ ≤ (1 - (720 * ξ' - (k : ℝ))) * JR l z j k + (720 * ξ' - (k : ℝ)) * JR l z j (k + 1) :=
        add_le_add (mul_le_mul_of_nonneg_left (e1.trans j1) (by linarith))
          (mul_le_mul_of_nonneg_left (e2.trans j2) hσ0)

end ColoringTriangleFree.Num
