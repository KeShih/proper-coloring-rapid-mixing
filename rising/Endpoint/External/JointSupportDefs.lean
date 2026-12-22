import Endpoint.External.FineGeometry
import Endpoint.External.JointSupportKernel

/-! # Section 9: joint supports of two colours — shared definitions

The state space `St G q` is the finite set of proper colourings of the
ordinary instance (lists `range q`), as a subtype. The original law is
`ν = f² μ` with `μ` uniform (`nu`), normalised by `E_μ f² = 1`.

`Data G q` extends the fine setting `Fine.Setting` (Section 8) by the
singleton floors of `eq:floors`:
* `b0` is the absolute palette constant of `eq:floor` (floor `b0 χ` on `H'`),
* `bL = b_L(η)` is the floor on `S \ H'`,
* `c, ζ` are the constant and the threshold of the low class `B_low`,
* `hprime` is the second line of `eq:partition`, `e(Y_i, H') ≤ 5 χ q²`
  (an output of Lemma `lem:geometry:partition`),
* `seed` is the choice of `t` after `η`: the boundary bound
  `(3 + 2/η) χ q²` of `eq:partition` is at most `b_L(η) q²`.

The floors are `a_s = b0 χ` on `H'` and `a_s = bL` elsewhere (`Data.floor`).

The constants of Section 9 are explicit: the weight constant `wC = 9784`
(the release constant of `Endpoint.Support.exact_release`), the moment
constants `momentB u` of `eq:moment`, the fiber constant `Bstar` of
`support:fiber`, `L₀ = 10/b0 + 2` of `eq:broad`, `β = e^{-16 L₀}/16`,
`D₀ = 8 β⁻³`, `k_*`, `σ`, `Z₀ = N (1 + σ (1 + 2q))` and the number of rounds
`T = ⌈8 β⁻¹ Z₀ n log(2q)⌉`. `Scale D` collects the smallness of `η` and the
largeness of `q` used in Section 9 (`η` small after `β`, `q` large).

The error of the comparison with `ν` is expressed through the concrete
quantities `siteEnergy` (`D_s(f) = E (Q_s f)²`), `islandEnergy`
(`Σ_i E Var(f | X_{-Y_i})`) and the floor failure masses `failMass`,
`lowFail` (`ν(A_s < a_s q)`, `ν(A_s < c γ_s q)` on `B_low`).
-/

open Finset ColoringFiveQuarters

namespace Endpoint.External.JointSupport

noncomputable section

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The state space: proper colourings of the ordinary instance. -/
abbrev St (G : SimpleGraph W) [DecidableRel G.Adj] (q : ℕ) := ↥(Ω G (unifList q))

/-- The labelled support of the pair `(a, b)` on `Y`: the users of `a` and of `b`. -/
def supp (Y : Finset W) (a b : ℕ) (x : W → ℕ) : Finset W × Finset W :=
  (Y.filter fun v => x v = a, Y.filter fun v => x v = b)

/-- `k(z) = |z|`, the number of users of a labelled support. -/
def ksize (z : Finset W × Finset W) : ℕ := z.1.card + z.2.card

/-- The Section 9 data on top of the fine partition. -/
structure Data (G : SimpleGraph W) [DecidableRel G.Adj] (q : ℕ) where
  F : Fine.Setting G q
  b0 : ℝ
  bL : ℝ
  c : ℝ
  ζ : ℝ
  b0_pos : 0 < b0
  bL_pos : 0 < bL
  c_pos : 0 < c
  hprime : ∀ i, (Fine.edgesTo G (F.Y i) F.Hprime : ℝ) ≤ 5 * F.χ * (q : ℝ) ^ 2
  seed : (3 + 2 / F.η) * F.χ ≤ bL

namespace Data

variable {G : SimpleGraph W} [DecidableRel G.Adj] {q : ℕ} (D : Data G q)

/-- The singleton floor coefficient `a_s` of `eq:floors`. -/
def floor (s : W) : ℝ := if s ∈ D.F.Hprime then D.b0 * D.F.χ else D.bL

/-- The smallest singleton floor coefficient. -/
def aMin : ℝ := min (D.b0 * D.F.χ) D.bL

/-- The low singletons `B_low`. -/
def low : Finset W := D.F.low D.ζ

theorem aMin_pos : 0 < D.aMin := by
  unfold aMin; exact lt_min (mul_pos D.b0_pos D.F.χpos) D.bL_pos

theorem aMin_le_floor (s : W) : D.aMin ≤ D.floor s := by
  unfold aMin floor; split_ifs
  · exact min_le_left _ _
  · exact min_le_right _ _

end Data

/-- The weight constant `C` of `eq:weight`: the release constant. -/
def wC : ℝ := 9784

/-- The moment constant `B_u` of `eq:moment`. -/
def momentB (u : ℝ) : ℝ :=
  (1 + 8 * Real.exp u * Real.exp (2 * Real.exp u * wC)) *
    (1 + 8 * Real.exp u * Real.exp (2 * Real.exp u * wC) * (1 + 2 * Real.exp u * wC))

/-- The fiber constant `B_*` of `support:fiber`. -/
def Bstar : ℝ := (128 + 4 * wC) * Real.exp (4 * wC)

/-- The cutoff `k_* ≥ 127` with `B_* 2^{-(k_* - 127)} ≤ 1/4`. -/
def kStar : ℕ := 127 + ⌈Real.log (4 * Bstar) / Real.log 2⌉₊

section Constants

variable {G : SimpleGraph W} [DecidableRel G.Adj] {q : ℕ} (D : Data G q)

/-- `L₀ = 10 / b₀ + 2` of `eq:broad`. -/
def L0 : ℝ := 10 / D.b0 + 2

/-- `β = e^{-16 L₀} / 16`. -/
def beta : ℝ := Real.exp (-16 * L0 D) / 16

/-- `D₀ = 8 β⁻³`. -/
def D0 : ℝ := 8 / beta D ^ 3

/-- The rate `σ` of the biased redraw: `σ (1 + k_*) (1 + B_*) = β / 16`. -/
def sigma : ℝ := beta D / (16 * (1 + kStar) * (1 + Bstar))

/-- The normaliser `Z₀ = N (1 + σ (1 + 2q))` of the island update. -/
def Z0 : ℝ := D.F.N * (1 + sigma D * (1 + 2 * (q : ℝ)))

/-- The number of rounds `T = ⌈8 β⁻¹ Z₀ n log(2q)⌉`. -/
def rounds : ℕ := ⌈8 / beta D * Z0 D * Fintype.card W * Real.log (2 * q)⌉₊

/-- The floor `a_s q` of the singleton sweeps. -/
def roundFloor (s : W) : ℝ := D.floor s * q

end Constants

/-- Smallness of `η` (after `β`, `σ`, `D₀`, `B₀`) and largeness of `q` used in
Section 9. These are conditions on the parameters only. -/
structure Scale {G : SimpleGraph W} [DecidableRel G.Adj] {q : ℕ} (D : Data G q) : Prop where
  q_large : 1000 ≤ q
  floor_q : 4 ≤ D.aMin * q
  beta_q : 8 ≤ beta D * q
  eta_entrance : (2 + (2 * wC + 2)) * D.F.η ≤ beta D / 4
  eta_sigma : D.F.η / beta D ≤ sigma D / 4
  eta_moment : 2 * momentB 0 * D0 D * D.F.η / beta D ≤ beta D / 8

section Law

variable (G : SimpleGraph W) [DecidableRel G.Adj] (q : ℕ)

/-- The original law `ν = f² μ` on proper colourings. -/
def nu (f : (W → ℕ) → ℝ) : St G q → ℝ :=
  fun x => f x.1 ^ 2 / ((Ω G (unifList q)).card : ℝ)

/-- The palette size `A_s`: colours of `[q]` absent from `N(s)`. -/
def palette (x : W → ℕ) (s : W) : ℕ := availCard G (unifList q) x s

/-- The `ν`-mass of `A_s < θ_s`. -/
def failMass (f : (W → ℕ) → ℝ) (θ : W → ℝ) (s : W) : ℝ :=
  ∑ x : St G q with (palette G q x.1 s : ℝ) < θ s, nu G q f x

/-- The single-site energy `D_s(f) = E_μ (Q_s f)²`. -/
def siteEnergy (f : (W → ℕ) → ℝ) (s : W) : ℝ :=
  finNormSq (Ω G (unifList q)) (Qv G (unifList q) s f)

variable {G q}

/-- The island part of `D_bl`: `Σ_i E_μ Var(f | X_{-Y_i})`. -/
def islandEnergy (D : Data G q) (f : (W → ℕ) → ℝ) : ℝ :=
  ∑ i, finE (Ω G (unifList q))
    (fun y => (f y - Order.project G (unifList q) (D.F.Y i) f y) ^ 2)

/-- The comparison error of one killed singleton sweep at `ν`. -/
def sweepErr (D : Data G q) (f : (W → ℕ) → ℝ) : ℝ :=
  ∑ s ∈ D.F.S, (2 * Real.sqrt (2 * siteEnergy G q f s) + failMass G q f (roundFloor D) s)

/-- The failure mass of the additional floors `c γ_s q` on `B_low`. -/
def lowFail (D : Data G q) (f : (W → ℕ) → ℝ) : ℝ :=
  ∑ s ∈ D.low, ∑ x : St G q with (palette G q x.1 s : ℝ) < D.c * D.F.gamma s * q, nu G q f x

/-- The total error of `support:joint`:
`(T+1) Σ_s (2√(2D_s) + ν(A_s < a_s q)) + T · 4√(D_isl) + Σ_{B_low} ν(A_s < cγ_s q)`. -/
def errBound (D : Data G q) (f : (W → ℕ) → ℝ) : ℝ :=
  (rounds D + 1) * sweepErr D f + rounds D * (4 * Real.sqrt (islandEnergy D f)) + lowFail D f

end Law

section Lemmas

variable {G : SimpleGraph W} [DecidableRel G.Adj] {q : ℕ}

theorem nu_nonneg (f : (W → ℕ) → ℝ) (x : St G q) : 0 ≤ nu G q f x := by
  unfold nu
  positivity

/-- Under `eq:tilt`, `ν` is a probability. -/
theorem nu_total {f : (W → ℕ) → ℝ} (hf : finNormSq (Ω G (unifList q)) f = 1) :
    ∑ x : St G q, nu G q f x = 1 := by
  rw [← hf]
  unfold nu finNormSq finInner finE
  rw [← Finset.sum_div]
  congr 1
  rw [Finset.sum_coe_sort (Ω G (unifList q)) (fun x => f x ^ 2)]
  exact Finset.sum_congr rfl fun x _ => sq (f x)

/-- `ν`-masses are the library's tilted expectations `E_μ f² 1_E`. -/
theorem nu_mass_eq (f : (W → ℕ) → ℝ) (P : (W → ℕ) → Prop) [DecidablePred P] :
    ∑ x : St G q with P x.1, nu G q f x =
      finE (Ω G (unifList q)) (fun x => f x ^ 2 * if P x then 1 else 0) := by
  unfold nu finE
  rw [← Finset.sum_div, Finset.sum_filter]
  congr 1
  rw [Finset.sum_coe_sort (Ω G (unifList q)) (fun x => if P x then f x ^ 2 else 0)]
  exact Finset.sum_congr rfl fun x _ => by by_cases h : P x <;> simp [h]

variable (D : Data G q)

theorem L0_pos : 0 < L0 D := by
  unfold L0; have := D.b0_pos; positivity

theorem beta_pos : 0 < beta D := by
  unfold beta
  positivity

theorem beta_le : beta D ≤ 1 / 16 := by
  unfold beta
  have h : Real.exp (-16 * L0 D) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [L0_pos D])
  linarith

/-- `β⁻² / D₀ = β / 8`, and `D₀ ≥ 1`. -/
theorem D0_spec : (beta D ^ 2)⁻¹ / D0 D = beta D / 8 ∧ 1 ≤ D0 D := by
  have hb := beta_pos D
  have hb1 := beta_le D
  refine ⟨?_, ?_⟩
  · unfold D0; field_simp
  · unfold D0
    rw [le_div_iff₀ (by positivity)]
    have : beta D ^ 3 ≤ 1 := pow_le_one₀ hb.le (by linarith)
    linarith

theorem kStar_spec : 127 ≤ kStar ∧ Bstar * ((2 : ℝ) ^ (kStar - 127))⁻¹ ≤ 1 / 4 := by
  refine ⟨Nat.le_add_right _ _, ?_⟩
  have hB : 0 < Bstar := by unfold Bstar wC; positivity
  have hK : kStar - 127 = ⌈Real.log (4 * Bstar) / Real.log 2⌉₊ := by unfold kStar; omega
  rw [hK]
  set K := ⌈Real.log (4 * Bstar) / Real.log 2⌉₊
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hle : Real.log (4 * Bstar) ≤ K * Real.log 2 := by
    have := Nat.le_ceil (Real.log (4 * Bstar) / Real.log 2)
    rwa [div_le_iff₀ h2] at this
  have hpow : 4 * Bstar ≤ (2 : ℝ) ^ K := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < 4 * Bstar), ← Real.rpow_natCast,
      Real.rpow_def_of_pos (by norm_num)]
    exact Real.exp_le_exp.mpr (by linarith [mul_comm (K : ℝ) (Real.log 2)])
  rw [mul_inv_le_iff₀ (by positivity)]
  linarith

theorem sigma_spec : 0 < sigma D ∧ sigma D * (1 + kStar) * (1 + Bstar) = beta D / 16 := by
  have hb := beta_pos D
  have hB : 0 < Bstar := by unfold Bstar wC; positivity
  refine ⟨?_, ?_⟩
  · unfold sigma; positivity
  · unfold sigma; field_simp

theorem Bstar_ge : 128 ≤ Bstar := by
  unfold Bstar wC
  have := Real.one_le_exp (show (0:ℝ) ≤ 4 * 9784 by norm_num)
  nlinarith

theorem momentB_nonneg (u : ℝ) : 0 ≤ momentB u := by
  unfold momentB wC
  positivity

end Lemmas

end

end Endpoint.External.JointSupport
