import ColoringTriangleFree.OrderedEnvelope
import ColoringTriangleFree.NumChecker

/-!
# Proposition N in Lean: real-valued counterparts of the checker's objects

Definitions only (shared by the soundness modules `Num*.lean`).

* `QI.Mem a x`: the real number `x` lies in the rational interval `a`.
* `pwAff f`: the piecewise affine interpolant of the knot values `f k` at `k/720`.
* `preR`, `primR`, `PhiR`: its integral up to a knot, up to `y`, and
  `Φ(y) = ∫_{y_m}^y (Ĵ - Ĵ(y_m))`.
* `psiHatR`, `planeValR`, `rowAR`, `rowPR`, `rowValR`: real versions of `psiHat`, `planeVal`,
  `rowA`, `rowP`, `rowVal`.
* `relaxG`, `cornerVal`, `cornerOK`: the relaxed lower bound of a row on a box and the test made
  at a corner.
* `hR`, `JR`: the knot heights `h_z(k/720)` and the knot values of `Ĵ_{l,z,j}`, as reals.
-/

open ColoringTriangleFree

namespace ColoringTriangleFree.Num

/-- The real number `x` lies in the interval `a`. -/
def QI.Mem (a : QI) (x : ℝ) : Prop := ((a.lo : ℚ) : ℝ) ≤ x ∧ x ≤ ((a.hi : ℚ) : ℝ)

/-- The piecewise affine function with value `f k` at `k/720` (`0 ≤ k ≤ 720`); on `[0,1]` it is
affine on each `[k/720, (k+1)/720]` (and it extends the first and the last segment affinely). -/
noncomputable def pwAff (f : ℕ → ℝ) (x : ℝ) : ℝ :=
  (1 - (720 * x - ((min 719 ⌊720 * x⌋₊ : ℕ) : ℝ))) * f (min 719 ⌊720 * x⌋₊) +
    (720 * x - ((min 719 ⌊720 * x⌋₊ : ℕ) : ℝ)) * f (min 719 ⌊720 * x⌋₊ + 1)

/-- `∫₀^{k/720} pwAff f`. -/
noncomputable def preR (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => preR f k + (f k + f (k + 1)) / 1440

/-- `∫₀^y pwAff f` for `0 ≤ y ≤ 1` (closed form). -/
noncomputable def primR (f : ℕ → ℝ) (y : ℝ) : ℝ :=
  preR f (min 719 ⌊720 * y⌋₊) +
    f (min 719 ⌊720 * y⌋₊) * (y - ((min 719 ⌊720 * y⌋₊ : ℕ) : ℝ) / 720) +
    (f (min 719 ⌊720 * y⌋₊ + 1) - f (min 719 ⌊720 * y⌋₊)) * 360 *
      ((y - ((min 719 ⌊720 * y⌋₊ : ℕ) : ℝ) / 720) * (y - ((min 719 ⌊720 * y⌋₊ : ℕ) : ℝ) / 720))

/-- `Φ(y) = ∫_{y_m}^y (pwAff f - pwAff f y_m)`. -/
noncomputable def PhiR (f : ℕ → ℝ) (ym y : ℝ) : ℝ :=
  primR f y - primR f ym - pwAff f ym * (y - ym)

/-- Real version of `psiHat`. -/
noncomputable def psiHatR (e : ℚ × ℚ × ℚ) (us u : ℝ) : ℝ :=
  (e.1 : ℝ) + max ((e.2.2 : ℝ) * (u - us)) ((e.2.1 : ℝ) * (u - us))

/-- Real version of `planeVal`. -/
noncomputable def planeValR (p : Plane) (x pht : ℝ) : ℝ :=
  min (p.C : ℝ) ((p.n : ℝ) + x * ((p.b : ℝ) - (p.e : ℝ) * pht))

/-- Real version of `rowA`. -/
noncomputable def rowAR (R : RowC) (x : ℝ) : ℝ :=
  (R.a0 : ℝ) + (R.a1 : ℝ) * (1 - x) + (R.a2 : ℝ) * ((1 - x) * (1 - x)) + x * (R.a4 : ℝ)

/-- Real version of `rowP`. -/
noncomputable def rowPR (R : RowC) (x pht : ℝ) : ℝ :=
  planeValR R.p1 x pht + planeValR R.p2 x pht + planeValR R.p3 x pht

/-- Real version of `rowVal`. -/
noncomputable def rowValR (R : RowC) (x c phd pht : ℝ) : ℝ :=
  rowAR R x + x * ((R.a3 : ℝ) * c + (R.a5 : ℝ) * phd) + rowPR R x pht

/-- The relaxed lower bound of (row `-` `x` times the mean of `Ĵ` `-` margin) at the point
`(x, τ, c)` of a box; `K0`, `K1` are the values of `Φ` at `1 - c0`, `1 - c1`. -/
noncomputable def relaxG (R : RowC) (ed et : ℚ × ℚ × ℚ) (ds ts g K0 K1 c0 c1 x τ c : ℝ) : ℝ :=
  rowValR R x c (psiHatR ed ds (c + τ * x)) (psiHatR et ts (τ * x)) - x * g -
    (K0 + (K1 - K0) * ((c - c0) / (c1 - c0))) / τ - 2 / 10000000

/-- The value of `relaxG` at a corner `(ta, cb)` of a box (`Kb` is the value of `K` at `cb`) and an
endpoint `x`. -/
noncomputable def cornerVal (R : RowC) (ed et : ℚ × ℚ × ℚ) (ds ts g ta cb Kb x : ℝ) : ℝ :=
  rowValR R x cb (psiHatR ed ds (cb + ta * x)) (psiHatR et ts (ta * x)) - x * g - Kb / ta -
    2 / 10000000

/-- The three Bernstein inequalities (in `x`, with the slab weight `ϑ = 720 x - l`) tested at a
corner `(ta, cb)`. -/
def cornerOK (R0 R1 : RowC) (ed et : ℚ × ℚ × ℚ) (ds ts g lr x0 x1 ta cb Kb : ℝ) : Prop :=
  0 ≤ (1 - (x0 * 720 - lr)) * cornerVal R0 ed et ds ts g ta cb Kb x0 +
      (x0 * 720 - lr) * cornerVal R1 ed et ds ts g ta cb Kb x0 ∧
  0 ≤ (1 - (x1 * 720 - lr)) * cornerVal R0 ed et ds ts g ta cb Kb x1 +
      (x1 * 720 - lr) * cornerVal R1 ed et ds ts g ta cb Kb x1 ∧
  0 ≤ (1 - (x0 * 720 - lr)) * cornerVal R0 ed et ds ts g ta cb Kb x1 +
      (x0 * 720 - lr) * cornerVal R1 ed et ds ts g ta cb Kb x1 +
      (1 - (x1 * 720 - lr)) * cornerVal R0 ed et ds ts g ta cb Kb x0 +
      (x1 * 720 - lr) * cornerVal R1 ed et ds ts g ta cb Kb x0

/-- The knot heights `h_z(k/720)` of the witness, as reals. -/
noncomputable def hR (z k : ℕ) : ℝ := (hNat z k : ℝ) / 100000000

/-- The knot values of `Ĵ_{l,z,j}` computed by the checker, as reals. -/
noncomputable def JR (l z j k : ℕ) : ℝ := (((JArr l z j).getD k 0 : ℚ) : ℝ)

end ColoringTriangleFree.Num
