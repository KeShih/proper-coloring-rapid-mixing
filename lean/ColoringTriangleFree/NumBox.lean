import ColoringTriangleFree.NumDefs
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul

/-!
# Proposition N in Lean: reduction of a box to its corners

The relaxed function `relaxG` is concave in each of the variables `x`, `τ`, `c` separately.
Hence on a box `[x0,x1] × [t0,t1] × [c0,c1]` the combination
`(1 - ϑ) relaxG R0 + ϑ relaxG R1`, `ϑ = 720 x - l`, is bounded below by the minimum over the four
corners `(τ, c)` of the three Bernstein coefficients (in `x`) tested by the checker.

## Proof outline

* `box_cv_cornerVal`: at a corner `(ta, cb)` with `ta ≥ 0`, `x ↦ cornerVal R … x` is concave on
  `x ≥ 0` (`a2 ≤ 0`; `x ψ̂(cb + ta x)` is convex there since `x (α + β x)` is convex for `β ≥ 0`
  and `x max(u, v) = max(x u, x v)` for `x ≥ 0`; a plane is the minimum of a constant and a
  concave function).
* `box_bernstein`: the two chords (between `x0` and `x1`) of concave functions, mixed with the
  affine weight `ϑ`, form a quadratic in `s = (x - x0)/(x1 - x0)` whose Bernstein coefficients
  are the three quantities of `cornerOK` (the third one being twice the middle coefficient).
* `box_cv_relaxG_tau`, `box_cv_relaxG_c`: `relaxG` is concave in `τ` for fixed `x ≥ 0` and `c`
  (as soon as `τ ↦ K(c)/τ` is convex on `[t0, t1]`, see `box_cx_div`), and concave in `c` for
  fixed `x ≥ 0` and `τ` (`K(c)/τ` is affine in `c`).
* `box_corner`: the mixture is concave in `c`, hence `≥ 0` once it is `≥ 0` at `c0` and `c1`; at
  `c = cb` it is concave in `τ`, hence `≥ 0` once it is `≥ 0` at `(t0, cb)` and `(t1, cb)`, where
  `relaxG` coincides with `cornerVal` (`box_relaxG_c0`, `box_relaxG_c1`).  The degenerate boxes
  `x0 = x1`, `t0 = t1`, `c0 = c1` are covered.
-/

namespace ColoringTriangleFree.Num

open Set

/-! ### Concavity combinators on subsets of `ℝ` (stated for lambdas, for easy unification) -/

section BoxCombinators

variable {s : Set ℝ} {f g : ℝ → ℝ}

theorem box_cv_add (hf : ConcaveOn ℝ s f) (hg : ConcaveOn ℝ s g) :
    ConcaveOn ℝ s (fun x => f x + g x) := hf.add hg

theorem box_cx_add (hf : ConvexOn ℝ s f) (hg : ConvexOn ℝ s g) :
    ConvexOn ℝ s (fun x => f x + g x) := hf.add hg

theorem box_cv_sub (hf : ConcaveOn ℝ s f) (hg : ConvexOn ℝ s g) :
    ConcaveOn ℝ s (fun x => f x - g x) := hf.sub hg

theorem box_cv_min (hf : ConcaveOn ℝ s f) (hg : ConcaveOn ℝ s g) :
    ConcaveOn ℝ s (fun x => min (f x) (g x)) := hf.inf hg

theorem box_cx_max (hf : ConvexOn ℝ s f) (hg : ConvexOn ℝ s g) :
    ConvexOn ℝ s (fun x => max (f x) (g x)) := hf.sup hg

theorem box_cv_mul {c : ℝ} (hc : 0 ≤ c) (hf : ConcaveOn ℝ s f) :
    ConcaveOn ℝ s (fun x => c * f x) := hf.smul hc

theorem box_cv_mul_cx {c : ℝ} (hc : c ≤ 0) (hf : ConvexOn ℝ s f) :
    ConcaveOn ℝ s (fun x => c * f x) := by
  refine ⟨hf.1, fun x hx y hy a b ha hb hab => ?_⟩
  have h := mul_le_mul_of_nonpos_left (hf.2 hx hy ha hb hab) hc
  simp only [smul_eq_mul] at h ⊢
  linarith

/-- A mixture `(1 - θ) f + θ g` (`0 ≤ θ ≤ 1`) of concave functions is concave. -/
theorem box_cv_mix {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hf : ConcaveOn ℝ s f)
    (hg : ConcaveOn ℝ s g) : ConcaveOn ℝ s (fun x => (1 - θ) * f x + θ * g x) :=
  box_cv_add (box_cv_mul (sub_nonneg.2 h1) hf) (box_cv_mul h0 hg)

theorem box_cv_affine (hs : Convex ℝ s) (a b : ℝ) (hf : ∀ x, f x = a * x + b) :
    ConcaveOn ℝ s f := by
  refine ⟨hs, fun x _ y _ p q _ _ hpq => ?_⟩
  simp only [smul_eq_mul, hf]
  exact le_of_eq (by linear_combination b * hpq)

theorem box_cx_affine (hs : Convex ℝ s) (a b : ℝ) (hf : ∀ x, f x = a * x + b) :
    ConvexOn ℝ s f := by
  refine ⟨hs, fun x _ y _ p q _ _ hpq => ?_⟩
  simp only [smul_eq_mul, hf]
  exact le_of_eq (by linear_combination (-b) * hpq)

theorem box_cx_quad (hs : Convex ℝ s) (a b c : ℝ) (ha : 0 ≤ a)
    (hf : ∀ x, f x = a * x ^ 2 + b * x + c) : ConvexOn ℝ s f := by
  refine ⟨hs, fun x _ y _ p q hp hq hpq => ?_⟩
  simp only [smul_eq_mul, hf]
  have hq' : q = 1 - p := by linarith
  subst hq'
  nlinarith [mul_nonneg (mul_nonneg hp hq) (mul_nonneg ha (sq_nonneg (x - y)))]

/-- A concave function on `[a, b]` that is nonnegative at both endpoints is nonnegative on
`[a, b]`. -/
@[elab_without_expected_type]
theorem box_nonneg_of_concaveOn {a b z : ℝ} (hf : ConcaveOn ℝ (Icc a b) f) (ha : 0 ≤ f a)
    (hb : 0 ≤ f b) (hz : a ≤ z ∧ z ≤ b) : 0 ≤ f z := by
  have hab : a ≤ b := le_trans hz.1 hz.2
  exact le_trans (le_min ha hb)
    (hf.min_le_of_mem_Icc (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hz)

end BoxCombinators

/-! ### `ψ̂` -/

/-- `ψ̂` composed with an affine map is convex (`ψ̂` is a constant plus a maximum of two affine
functions; no sign condition on the slopes is needed). -/
theorem box_cx_psiHat (e : ℚ × ℚ × ℚ) (us α β : ℝ) {s : Set ℝ} (hs : Convex ℝ s) {u : ℝ → ℝ}
    (hu : ∀ x, u x = α + β * x) : ConvexOn ℝ s (fun x => psiHatR e us (u x)) := by
  have H : ConvexOn ℝ s (fun x =>
      (e.1 : ℝ) + max ((e.2.2 : ℝ) * (u x - us)) ((e.2.1 : ℝ) * (u x - us))) :=
    box_cx_add (convexOn_const _ hs)
      (box_cx_max
        (box_cx_affine hs ((e.2.2 : ℝ) * β) ((e.2.2 : ℝ) * (α - us)) (fun x => by rw [hu]; ring))
        (box_cx_affine hs ((e.2.1 : ℝ) * β) ((e.2.1 : ℝ) * (α - us)) (fun x => by rw [hu]; ring)))
  exact H

/-- `x ↦ x ψ̂(α + β x)` is convex on `x ≥ 0` when `β ≥ 0` and both slopes of `ψ̂` are `≥ 0`. -/
theorem box_cx_mul_psiHat (e : ℚ × ℚ × ℚ) (us α β : ℝ) (he : 0 ≤ e.2.1 ∧ 0 ≤ e.2.2)
    (hβ : 0 ≤ β) {u : ℝ → ℝ} (hu : ∀ x, u x = α + β * x) :
    ConvexOn ℝ (Ici 0) (fun x => x * psiHatR e us (u x)) := by
  have hl : (0 : ℝ) ≤ (e.2.1 : ℝ) := by exact_mod_cast he.1
  have hh : (0 : ℝ) ≤ (e.2.2 : ℝ) := by exact_mod_cast he.2
  have hs : Convex ℝ (Ici (0 : ℝ)) := convex_Ici 0
  have H : ConvexOn ℝ (Ici 0) (fun x => (e.1 : ℝ) * x +
      max (x * ((e.2.2 : ℝ) * (u x - us))) (x * ((e.2.1 : ℝ) * (u x - us)))) :=
    box_cx_add (box_cx_affine hs (e.1 : ℝ) 0 (fun x => by ring))
      (box_cx_max
        (box_cx_quad hs ((e.2.2 : ℝ) * β) ((e.2.2 : ℝ) * (α - us)) 0 (mul_nonneg hh hβ)
          (fun x => by rw [hu]; ring))
        (box_cx_quad hs ((e.2.1 : ℝ) * β) ((e.2.1 : ℝ) * (α - us)) 0 (mul_nonneg hl hβ)
          (fun x => by rw [hu]; ring)))
  refine H.congr (fun x hx => ?_)
  simp only [mem_Ici] at hx
  simp only [psiHatR, mul_add, mul_max_of_nonneg _ _ hx]
  ring

/-! ### Concavity in `x` at a corner -/

theorem box_cv_rowAR (R : RowC) (ha2 : (R.a2 : ℝ) ≤ 0) {s : Set ℝ} (hs : Convex ℝ s) :
    ConcaveOn ℝ s (rowAR R) := by
  refine ⟨hs, fun x _ y _ p q hp hq hpq => ?_⟩
  simp only [smul_eq_mul, rowAR]
  have hq' : q = 1 - p := by linarith
  subst hq'
  nlinarith [mul_nonneg (mul_nonneg hp hq) (mul_nonneg (neg_nonneg.2 ha2) (sq_nonneg (x - y)))]

theorem box_cv_rowX_x (R : RowC) (ed : ℚ × ℚ × ℚ) (ds ta cb : ℝ) (ha5 : (R.a5 : ℝ) ≤ 0)
    (hed : 0 ≤ ed.2.1 ∧ 0 ≤ ed.2.2) (hta : 0 ≤ ta) :
    ConcaveOn ℝ (Ici 0)
      (fun x => x * ((R.a3 : ℝ) * cb + (R.a5 : ℝ) * psiHatR ed ds (cb + ta * x))) := by
  have hs : Convex ℝ (Ici (0 : ℝ)) := convex_Ici 0
  have H1 : ConvexOn ℝ (Ici 0) (fun x => x * psiHatR ed ds (cb + ta * x)) :=
    box_cx_mul_psiHat ed ds cb ta hed hta (fun x => rfl)
  have H : ConcaveOn ℝ (Ici 0) (fun x => ((R.a3 : ℝ) * cb) * x +
      (R.a5 : ℝ) * (x * psiHatR ed ds (cb + ta * x))) :=
    box_cv_add (box_cv_affine hs ((R.a3 : ℝ) * cb) 0 (fun x => by ring)) (box_cv_mul_cx ha5 H1)
  exact H.congr (fun x _ => by ring)

theorem box_cv_plane_x (p : Plane) (et : ℚ × ℚ × ℚ) (ts ta : ℝ) (hp : 0 ≤ p.e)
    (het : 0 ≤ et.2.1 ∧ 0 ≤ et.2.2) (hta : 0 ≤ ta) :
    ConcaveOn ℝ (Ici 0) (fun x => planeValR p x (psiHatR et ts (ta * x))) := by
  have hpe : (0 : ℝ) ≤ (p.e : ℝ) := by exact_mod_cast hp
  have hs : Convex ℝ (Ici (0 : ℝ)) := convex_Ici 0
  have H1 : ConvexOn ℝ (Ici 0) (fun x => x * psiHatR et ts (ta * x)) :=
    box_cx_mul_psiHat et ts 0 ta het hta (fun x => by ring)
  have H : ConcaveOn ℝ (Ici 0) (fun x => min (p.C : ℝ)
      (((p.b : ℝ) * x + (p.n : ℝ)) + (-(p.e : ℝ)) * (x * psiHatR et ts (ta * x)))) :=
    box_cv_min (concaveOn_const _ hs)
      (box_cv_add (box_cv_affine hs _ _ (fun x => rfl)) (box_cv_mul_cx (by linarith) H1))
  refine H.congr (fun x _ => ?_)
  simp only [planeValR]
  congr 1
  ring

/-- At a corner `(ta, cb)` (with `ta ≥ 0`), `cornerVal` is concave in `x ≥ 0`. -/
theorem box_cv_cornerVal (R : RowC) (ed et : ℚ × ℚ × ℚ) (ds ts g ta cb Kb : ℝ)
    (hR : R.a2 ≤ 0 ∧ R.a5 ≤ 0 ∧ 0 ≤ R.p1.e ∧ 0 ≤ R.p2.e ∧ 0 ≤ R.p3.e)
    (hed : 0 ≤ ed.2.1 ∧ 0 ≤ ed.2.2) (het : 0 ≤ et.2.1 ∧ 0 ≤ et.2.2) (hta : 0 ≤ ta) :
    ConcaveOn ℝ (Ici 0) (cornerVal R ed et ds ts g ta cb Kb) := by
  obtain ⟨ha2, ha5, he1, he2, he3⟩ := hR
  have hs : Convex ℝ (Ici (0 : ℝ)) := convex_Ici 0
  have H : ConcaveOn ℝ (Ici 0) (fun x => rowAR R x +
      x * ((R.a3 : ℝ) * cb + (R.a5 : ℝ) * psiHatR ed ds (cb + ta * x)) +
      (planeValR R.p1 x (psiHatR et ts (ta * x)) + planeValR R.p2 x (psiHatR et ts (ta * x)) +
        planeValR R.p3 x (psiHatR et ts (ta * x))) - x * g - Kb / ta - 2 / 10000000) :=
    box_cv_sub (box_cv_sub (box_cv_sub (box_cv_add (box_cv_add
      (box_cv_rowAR R (by exact_mod_cast ha2) hs)
      (box_cv_rowX_x R ed ds ta cb (by exact_mod_cast ha5) hed hta))
      (box_cv_add (box_cv_add (box_cv_plane_x R.p1 et ts ta he1 het hta)
        (box_cv_plane_x R.p2 et ts ta he2 het hta)) (box_cv_plane_x R.p3 et ts ta he3 het hta)))
      (box_cx_affine hs g 0 (fun x => by ring))) (convexOn_const _ hs)) (convexOn_const _ hs)
  exact H

/-- The Bernstein step: if `A`, `B` are concave on `[x0, x1]` and `ϑ = 720 x - l ∈ [0, 1]` at
`x0` and `x1`, then `(1 - ϑ) A + ϑ B ≥ 0` on `[x0, x1]` as soon as the three Bernstein
coefficients are `≥ 0`. -/
theorem box_bernstein {A B : ℝ → ℝ} {x0 x1 lr x : ℝ} (hA : ConcaveOn ℝ (Icc x0 x1) A)
    (hB : ConcaveOn ℝ (Icc x0 x1) B) (hth0 : 0 ≤ x0 * 720 - lr) (hth1 : x1 * 720 - lr ≤ 1)
    (h : 0 ≤ (1 - (x0 * 720 - lr)) * A x0 + (x0 * 720 - lr) * B x0 ∧
      0 ≤ (1 - (x1 * 720 - lr)) * A x1 + (x1 * 720 - lr) * B x1 ∧
      0 ≤ (1 - (x0 * 720 - lr)) * A x1 + (x0 * 720 - lr) * B x1 +
        (1 - (x1 * 720 - lr)) * A x0 + (x1 * 720 - lr) * B x0)
    (hx : x0 ≤ x ∧ x ≤ x1) :
    0 ≤ (1 - (x * 720 - lr)) * A x + (x * 720 - lr) * B x := by
  obtain ⟨q0, q2, q1⟩ := h
  have hθ0 : 0 ≤ x * 720 - lr := by linarith [hx.1]
  have hθ1 : x * 720 - lr ≤ 1 := by linarith [hx.2]
  rcases eq_or_lt_of_le (le_trans hx.1 hx.2) with h01 | h01
  · have : x = x0 := le_antisymm (h01 ▸ hx.2) hx.1
    subst this
    exact q0
  · have hd : 0 < x1 - x0 := sub_pos.2 h01
    obtain ⟨s, hs0, hs1, hxs⟩ : ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ x = (1 - s) * x0 + s * x1 := by
      refine ⟨(x - x0) / (x1 - x0), div_nonneg (by linarith [hx.1]) hd.le,
        div_le_one_of_le₀ (by linarith [hx.2]) hd.le, ?_⟩
      field_simp
      ring
    have hA' := hA.2 (left_mem_Icc.2 h01.le) (right_mem_Icc.2 h01.le) (sub_nonneg.2 hs1) hs0
      (by ring)
    have hB' := hB.2 (left_mem_Icc.2 h01.le) (right_mem_Icc.2 h01.le) (sub_nonneg.2 hs1) hs0
      (by ring)
    simp only [smul_eq_mul, ← hxs] at hA' hB'
    have m1 := mul_le_mul_of_nonneg_left hA' (sub_nonneg.2 hθ1)
    have m2 := mul_le_mul_of_nonneg_left hB' hθ0
    have key : (1 - (x * 720 - lr)) * ((1 - s) * A x0 + s * A x1) +
        (x * 720 - lr) * ((1 - s) * B x0 + s * B x1) =
        (1 - s) ^ 2 * ((1 - (x0 * 720 - lr)) * A x0 + (x0 * 720 - lr) * B x0) +
        s ^ 2 * ((1 - (x1 * 720 - lr)) * A x1 + (x1 * 720 - lr) * B x1) +
        s * (1 - s) * ((1 - (x0 * 720 - lr)) * A x1 + (x0 * 720 - lr) * B x1 +
          (1 - (x1 * 720 - lr)) * A x0 + (x1 * 720 - lr) * B x0) := by
      rw [hxs]; ring
    have p0 := mul_nonneg (sq_nonneg (1 - s)) q0
    have p2 := mul_nonneg (sq_nonneg s) q2
    have p1 := mul_nonneg (mul_nonneg hs0 (sub_nonneg.2 hs1)) q1
    linarith

/-- At a corner `(ta, cb)` of the box (`ta ≥ 0`), the mixed corner values are `≥ 0` on
`[x0, x1]`. -/
theorem box_corner_x (R0 R1 : RowC) (ed et : ℚ × ℚ × ℚ) (ds ts g lr x0 x1 ta cb Kb : ℝ)
    (hR0 : R0.a2 ≤ 0 ∧ R0.a5 ≤ 0 ∧ 0 ≤ R0.p1.e ∧ 0 ≤ R0.p2.e ∧ 0 ≤ R0.p3.e)
    (hR1 : R1.a2 ≤ 0 ∧ R1.a5 ≤ 0 ∧ 0 ≤ R1.p1.e ∧ 0 ≤ R1.p2.e ∧ 0 ≤ R1.p3.e)
    (hed : 0 ≤ ed.2.1 ∧ 0 ≤ ed.2.2) (het : 0 ≤ et.2.1 ∧ 0 ≤ et.2.2) (hx0 : 0 ≤ x0)
    (hta : 0 ≤ ta) (hth0 : 0 ≤ x0 * 720 - lr) (hth1 : x1 * 720 - lr ≤ 1)
    (hok : cornerOK R0 R1 ed et ds ts g lr x0 x1 ta cb Kb) {x : ℝ} (hx : x0 ≤ x ∧ x ≤ x1) :
    0 ≤ (1 - (x * 720 - lr)) * cornerVal R0 ed et ds ts g ta cb Kb x +
      (x * 720 - lr) * cornerVal R1 ed et ds ts g ta cb Kb x := by
  have hsub : Icc x0 x1 ⊆ Ici 0 := fun y hy => le_trans hx0 hy.1
  exact box_bernstein
    ((box_cv_cornerVal R0 ed et ds ts g ta cb Kb hR0 hed het hta).subset hsub (convex_Icc _ _))
    ((box_cv_cornerVal R1 ed et ds ts g ta cb Kb hR1 hed het hta).subset hsub (convex_Icc _ _))
    hth0 hth1 hok hx

/-! ### Concavity in `τ` and in `c` -/

theorem box_cv_rowX_tau (R : RowC) (ed : ℚ × ℚ × ℚ) (ds x c : ℝ) (ha5 : (R.a5 : ℝ) ≤ 0)
    (hx : 0 ≤ x) {s : Set ℝ} (hs : Convex ℝ s) :
    ConcaveOn ℝ s (fun τ => x * ((R.a3 : ℝ) * c + (R.a5 : ℝ) * psiHatR ed ds (c + τ * x))) := by
  have H1 : ConvexOn ℝ s (fun τ => psiHatR ed ds (c + τ * x)) :=
    box_cx_psiHat ed ds c x hs (fun τ => by ring)
  have H : ConcaveOn ℝ s (fun τ => x * (R.a3 : ℝ) * c +
      (x * (R.a5 : ℝ)) * psiHatR ed ds (c + τ * x)) :=
    box_cv_add (concaveOn_const _ hs) (box_cv_mul_cx (mul_nonpos_of_nonneg_of_nonpos hx ha5) H1)
  exact H.congr (fun τ _ => by ring)

theorem box_cv_plane_tau (p : Plane) (et : ℚ × ℚ × ℚ) (ts x : ℝ) (hp : 0 ≤ p.e) (hx : 0 ≤ x)
    {s : Set ℝ} (hs : Convex ℝ s) :
    ConcaveOn ℝ s (fun τ => planeValR p x (psiHatR et ts (τ * x))) := by
  have hpe : (0 : ℝ) ≤ (p.e : ℝ) := by exact_mod_cast hp
  have H1 : ConvexOn ℝ s (fun τ => psiHatR et ts (τ * x)) :=
    box_cx_psiHat et ts 0 x hs (fun τ => by ring)
  have H : ConcaveOn ℝ s (fun τ => min (p.C : ℝ)
      (((p.n : ℝ) + x * (p.b : ℝ)) + (-(x * (p.e : ℝ))) * psiHatR et ts (τ * x))) :=
    box_cv_min (concaveOn_const _ hs)
      (box_cv_add (concaveOn_const _ hs) (box_cv_mul_cx (neg_nonpos.2 (mul_nonneg hx hpe)) H1))
  refine H.congr (fun τ _ => ?_)
  simp only [planeValR]
  congr 1
  ring

/-- For fixed `x ≥ 0` and `c`, `relaxG` is concave in `τ` on `[t0, t1]`, given that the term
`τ ↦ K(c)/τ` is convex there. -/
theorem box_cv_relaxG_tau (R : RowC) (ed et : ℚ × ℚ × ℚ) (ds ts g K0 K1 c0 c1 x c t0 t1 : ℝ)
    (hR : R.a2 ≤ 0 ∧ R.a5 ≤ 0 ∧ 0 ≤ R.p1.e ∧ 0 ≤ R.p2.e ∧ 0 ≤ R.p3.e) (hx : 0 ≤ x)
    (hK : ConvexOn ℝ (Icc t0 t1) (fun τ => (K0 + (K1 - K0) * ((c - c0) / (c1 - c0))) / τ)) :
    ConcaveOn ℝ (Icc t0 t1) (fun τ => relaxG R ed et ds ts g K0 K1 c0 c1 x τ c) := by
  obtain ⟨-, ha5, he1, he2, he3⟩ := hR
  have hs : Convex ℝ (Icc t0 t1) := convex_Icc t0 t1
  have H : ConcaveOn ℝ (Icc t0 t1) (fun τ => rowAR R x +
      x * ((R.a3 : ℝ) * c + (R.a5 : ℝ) * psiHatR ed ds (c + τ * x)) +
      (planeValR R.p1 x (psiHatR et ts (τ * x)) + planeValR R.p2 x (psiHatR et ts (τ * x)) +
        planeValR R.p3 x (psiHatR et ts (τ * x))) - x * g -
      (K0 + (K1 - K0) * ((c - c0) / (c1 - c0))) / τ - 2 / 10000000) :=
    box_cv_sub (box_cv_sub (box_cv_sub (box_cv_add (box_cv_add (concaveOn_const _ hs)
      (box_cv_rowX_tau R ed ds x c (by exact_mod_cast ha5) hx hs))
      (box_cv_add (box_cv_add (box_cv_plane_tau R.p1 et ts x he1 hx hs)
        (box_cv_plane_tau R.p2 et ts x he2 hx hs)) (box_cv_plane_tau R.p3 et ts x he3 hx hs)))
      (convexOn_const _ hs)) hK) (convexOn_const _ hs)
  exact H

theorem box_cv_rowX_c (R : RowC) (ed : ℚ × ℚ × ℚ) (ds x τ : ℝ) (ha5 : (R.a5 : ℝ) ≤ 0)
    (hx : 0 ≤ x) {s : Set ℝ} (hs : Convex ℝ s) :
    ConcaveOn ℝ s (fun c => x * ((R.a3 : ℝ) * c + (R.a5 : ℝ) * psiHatR ed ds (c + τ * x))) := by
  have H1 : ConvexOn ℝ s (fun c => psiHatR ed ds (c + τ * x)) :=
    box_cx_psiHat ed ds (τ * x) 1 hs (fun c => by ring)
  have H : ConcaveOn ℝ s (fun c => (x * (R.a3 : ℝ)) * c +
      (x * (R.a5 : ℝ)) * psiHatR ed ds (c + τ * x)) :=
    box_cv_add (box_cv_affine hs (x * (R.a3 : ℝ)) 0 (fun c => by ring))
      (box_cv_mul_cx (mul_nonpos_of_nonneg_of_nonpos hx ha5) H1)
  exact H.congr (fun c _ => by ring)

/-- For fixed `x ≥ 0` and `τ`, `relaxG` is concave in `c` (the term `K(c)/τ` is affine in `c`). -/
theorem box_cv_relaxG_c (R : RowC) (ed et : ℚ × ℚ × ℚ) (ds ts g K0 K1 c0 c1 x τ : ℝ)
    (ha5 : R.a5 ≤ 0) (hx : 0 ≤ x) {s : Set ℝ} (hs : Convex ℝ s) :
    ConcaveOn ℝ s (fun c => relaxG R ed et ds ts g K0 K1 c0 c1 x τ c) := by
  have H : ConcaveOn ℝ s (fun c => rowAR R x +
      x * ((R.a3 : ℝ) * c + (R.a5 : ℝ) * psiHatR ed ds (c + τ * x)) +
      (planeValR R.p1 x (psiHatR et ts (τ * x)) + planeValR R.p2 x (psiHatR et ts (τ * x)) +
        planeValR R.p3 x (psiHatR et ts (τ * x))) - x * g -
      (K0 + (K1 - K0) * ((c - c0) / (c1 - c0))) / τ - 2 / 10000000) :=
    box_cv_sub (box_cv_sub (box_cv_sub (box_cv_add (box_cv_add (concaveOn_const _ hs)
      (box_cv_rowX_c R ed ds x τ (by exact_mod_cast ha5) hx hs)) (concaveOn_const _ hs))
      (convexOn_const _ hs))
      (box_cx_affine hs ((K1 - K0) / (c1 - c0) / τ) ((K0 - (K1 - K0) * c0 / (c1 - c0)) / τ)
        (fun c => by ring))) (convexOn_const _ hs)
  exact H

/-! ### The term `K(c)/τ` -/

/-- `τ ↦ Kc/τ` is convex on `[t0, t1]` if `Kc ≥ 0` and either `t0 > 0` or `Kc = 0`. -/
theorem box_cx_div (Kc t0 t1 : ℝ) (hK : 0 ≤ Kc) (h : 0 < t0 ∨ Kc = 0) :
    ConvexOn ℝ (Icc t0 t1) (fun τ => Kc / τ) := by
  rcases h with h | h
  · have H : ConvexOn ℝ (Ioi 0) (fun τ : ℝ => Kc • τ ^ (-1 : ℤ)) :=
      (convexOn_zpow (-1)).smul hK
    refine (H.subset (fun τ hτ => lt_of_lt_of_le h hτ.1) (convex_Icc _ _)).congr
      (fun τ _ => ?_)
    simp only [smul_eq_mul, zpow_neg_one, div_eq_mul_inv]
  · subst h
    exact (convexOn_const 0 (convex_Icc t0 t1)).congr (fun τ _ => by simp only [zero_div])

theorem box_K_nonneg (K0 K1 c0 c1 c : ℝ) (hK0 : 0 ≤ K0) (hK1 : 0 ≤ K1)
    (hc : c0 ≤ c ∧ c ≤ c1) : 0 ≤ K0 + (K1 - K0) * ((c - c0) / (c1 - c0)) := by
  have h0 : 0 ≤ (c - c0) / (c1 - c0) :=
    div_nonneg (by linarith [hc.1]) (by linarith [hc.1, hc.2])
  have h1 : (c - c0) / (c1 - c0) ≤ 1 :=
    div_le_one_of_le₀ (by linarith [hc.2]) (by linarith [hc.1, hc.2])
  nlinarith [mul_nonneg (sub_nonneg.2 h1) hK0, mul_nonneg h0 hK1]

/-! ### Corners -/

theorem box_relaxG_c0 (R : RowC) (ed et : ℚ × ℚ × ℚ) (ds ts g K0 K1 c0 c1 x ta : ℝ) :
    relaxG R ed et ds ts g K0 K1 c0 c1 x ta c0 = cornerVal R ed et ds ts g ta c0 K0 x := by
  simp only [relaxG, cornerVal, sub_self, zero_div, mul_zero, add_zero]

theorem box_relaxG_c1 (R : RowC) (ed et : ℚ × ℚ × ℚ) (ds ts g K0 K1 c0 c1 x ta : ℝ)
    (h : c1 ≠ c0) :
    relaxG R ed et ds ts g K0 K1 c0 c1 x ta c1 = cornerVal R ed et ds ts g ta c1 K1 x := by
  have h' : (c1 - c0) / (c1 - c0) = 1 := div_self (sub_ne_zero.2 h)
  simp only [relaxG, cornerVal, h']
  ring

/-! ### The box -/

theorem box_corner (R0 R1 : RowC) (ed et : ℚ × ℚ × ℚ) (ds ts g K0 K1 lr x0 x1 t0 t1 c0 c1 : ℝ)
    (hR0 : R0.a2 ≤ 0 ∧ R0.a5 ≤ 0 ∧ 0 ≤ R0.p1.e ∧ 0 ≤ R0.p2.e ∧ 0 ≤ R0.p3.e)
    (hR1 : R1.a2 ≤ 0 ∧ R1.a5 ≤ 0 ∧ 0 ≤ R1.p1.e ∧ 0 ≤ R1.p2.e ∧ 0 ≤ R1.p3.e)
    (hed : 0 ≤ ed.2.1 ∧ 0 ≤ ed.2.2) (het : 0 ≤ et.2.1 ∧ 0 ≤ et.2.2)
    (hK0 : 0 ≤ K0) (hK1 : 0 ≤ K1)
    (hx0 : 0 ≤ x0) (hx01 : x0 ≤ x1) (ht0 : 0 ≤ t0) (ht01 : t0 ≤ t1) (hc01 : c0 ≤ c1)
    (hmode : 0 < t0 ∨ (K0 = 0 ∧ K1 = 0))
    (hth0 : 0 ≤ x0 * 720 - lr) (hth1 : x1 * 720 - lr ≤ 1)
    (h00 : cornerOK R0 R1 ed et ds ts g lr x0 x1 t0 c0 K0)
    (h01 : cornerOK R0 R1 ed et ds ts g lr x0 x1 t0 c1 K1)
    (h10 : cornerOK R0 R1 ed et ds ts g lr x0 x1 t1 c0 K0)
    (h11 : cornerOK R0 R1 ed et ds ts g lr x0 x1 t1 c1 K1)
    {x τ c : ℝ} (hx : x0 ≤ x ∧ x ≤ x1) (hτ : t0 ≤ τ ∧ τ ≤ t1) (hc : c0 ≤ c ∧ c ≤ c1) :
    0 ≤ (1 - (x * 720 - lr)) * relaxG R0 ed et ds ts g K0 K1 c0 c1 x τ c +
      (x * 720 - lr) * relaxG R1 ed et ds ts g K0 K1 c0 c1 x τ c := by
  have hxn : 0 ≤ x := le_trans hx0 hx.1
  have hθ0 : 0 ≤ x * 720 - lr := by linarith [hx.1]
  have hθ1 : x * 720 - lr ≤ 1 := by linarith [hx.2]
  have ht1 : 0 ≤ t1 := le_trans ht0 ht01
  -- the term `K(cb)/τ` is convex in `τ` on `[t0, t1]`
  have hKmode : ∀ cb, c0 ≤ cb ∧ cb ≤ c1 →
      ConvexOn ℝ (Icc t0 t1) (fun τ => (K0 + (K1 - K0) * ((cb - c0) / (c1 - c0))) / τ) := by
    intro cb hcb
    refine box_cx_div _ t0 t1 (box_K_nonneg K0 K1 c0 c1 cb hK0 hK1 hcb) ?_
    rcases hmode with h | ⟨h0, h1⟩
    · exact Or.inl h
    · right
      rw [h0, h1]
      ring
  -- concavity in `τ` of the mixture at `c = cb`
  have hτc : ∀ cb, c0 ≤ cb ∧ cb ≤ c1 → ConcaveOn ℝ (Icc t0 t1) (fun τ =>
      (1 - (x * 720 - lr)) * relaxG R0 ed et ds ts g K0 K1 c0 c1 x τ cb +
        (x * 720 - lr) * relaxG R1 ed et ds ts g K0 K1 c0 c1 x τ cb) := fun cb hcb =>
    box_cv_mix hθ0 hθ1
      (box_cv_relaxG_tau R0 ed et ds ts g K0 K1 c0 c1 x cb t0 t1 hR0 hxn (hKmode cb hcb))
      (box_cv_relaxG_tau R1 ed et ds ts g K0 K1 c0 c1 x cb t0 t1 hR1 hxn (hKmode cb hcb))
  -- the mixture at `(τ, c0)`
  have hF0 : 0 ≤ (1 - (x * 720 - lr)) * relaxG R0 ed et ds ts g K0 K1 c0 c1 x τ c0 +
      (x * 720 - lr) * relaxG R1 ed et ds ts g K0 K1 c0 c1 x τ c0 := by
    refine box_nonneg_of_concaveOn (hτc c0 ⟨le_rfl, hc01⟩) ?_ ?_ hτ
    · simp only [box_relaxG_c0]
      exact box_corner_x R0 R1 ed et ds ts g lr x0 x1 t0 c0 K0 hR0 hR1 hed het hx0 ht0 hth0 hth1
        h00 hx
    · simp only [box_relaxG_c0]
      exact box_corner_x R0 R1 ed et ds ts g lr x0 x1 t1 c0 K0 hR0 hR1 hed het hx0 ht1 hth0 hth1
        h10 hx
  rcases eq_or_ne c1 c0 with hc10 | hc10
  · -- degenerate case `c1 = c0`: then `c = c0`
    have hcc : c = c0 := le_antisymm (hc10 ▸ hc.2) hc.1
    rw [hcc]
    exact hF0
  · -- the mixture at `(τ, c1)`
    have hF1 : 0 ≤ (1 - (x * 720 - lr)) * relaxG R0 ed et ds ts g K0 K1 c0 c1 x τ c1 +
        (x * 720 - lr) * relaxG R1 ed et ds ts g K0 K1 c0 c1 x τ c1 := by
      refine box_nonneg_of_concaveOn (hτc c1 ⟨hc01, le_rfl⟩) ?_ ?_ hτ
      · simp only [box_relaxG_c1 _ _ _ _ _ _ _ _ _ _ _ _ hc10]
        exact box_corner_x R0 R1 ed et ds ts g lr x0 x1 t0 c1 K1 hR0 hR1 hed het hx0 ht0 hth0
          hth1 h01 hx
      · simp only [box_relaxG_c1 _ _ _ _ _ _ _ _ _ _ _ _ hc10]
        exact box_corner_x R0 R1 ed et ds ts g lr x0 x1 t1 c1 K1 hR0 hR1 hed het hx0 ht1 hth0
          hth1 h11 hx
    -- concavity in `c`
    exact box_nonneg_of_concaveOn
      (box_cv_mix hθ0 hθ1
        (box_cv_relaxG_c R0 ed et ds ts g K0 K1 c0 c1 x τ hR0.2.1 hxn (convex_Icc c0 c1))
        (box_cv_relaxG_c R1 ed et ds ts g K0 K1 c0 c1 x τ hR1.2.1 hxn (convex_Icc c0 c1)))
      hF0 hF1 hc

end ColoringTriangleFree.Num
