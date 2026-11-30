import ColoringTriangleFree.GeneralDefs
import ColoringTriangleFree.OccupationWeights
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Sections 5-6 (general graphs): fixed-point thresholds, witness, numerical inequality

This file only contains *definitions and statements* (as `Prop`-valued definitions); it follows
`sections/palette.tex` (Subsection "Fixed-point thresholds") and `sections/general.tex` of the
paper.

* `psiDeriv`: `ψ'(y) = (y - ln(1+y))/y²` (`= 1/2` at `0`).
* `PiMap`, `PhiMap`, `IsThresholdFixedPoint`, `subsetThreshold`: the maps `Π_v(b)`,
  `Φ_v(b) = Q exp(-Π_v(b)/Q)`, fixed points in `[s, b_max]^V`, and `D_v(X)`.
* `FixedPointStatement`, `AdmissibleFixedPoint`, `AdmissibleSubset`: Proposition F, parts (1)-(3).
* `Witness`: the finite table of Section 6 (types `ς_z`, heights `h_z`, multipliers `w_z`, `m_z`)
  with its structural properties.
* `PropN W`: **Proposition N (numerical inequality)** for the witness `W`, as a proposition.
  It is meant to be passed as a hypothesis (it is verified by computer, not in Lean).
* `bStar`, `capG`, `OrderedContraction`: refined thresholds, caps and the conclusion of
  Proposition O.
* `TheoremAStatement W`: the conclusion of Theorem A.
-/

open scoped BigOperators ENNReal
open Finset
open ColoringFiveQuarters

namespace ColoringTriangleFree

/-- `ψ'(y) = (y - ln(1 + y))/y²` for `y > 0`, and `ψ'(0) = 1/2`. -/
noncomputable def psiDeriv (y : ℝ) : ℝ :=
  if y = 0 then 1 / 2 else (y - Real.log (1 + y)) / y ^ 2

section FixedPoint

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Normalised number of common neighbours `d_{vi} = |N(v) ∩ N(i)|/Δ`. -/
noncomputable def dCommon (F : SimpleGraph V) [DecidableRel F.Adj] (Δ : ℕ) (v i : V) : ℝ :=
  ((F.neighborFinset v ∩ F.neighborFinset i).card : ℝ) / (Δ : ℝ)

/-- `Π_v(b) = (Δ - deg(v))/Δ + Δ⁻¹ ∑_{i ~ v} ψ(d_{vi}/b_i)`. -/
noncomputable def PiMap (F : SimpleGraph V) [DecidableRel F.Adj] (Δ : ℕ) (b : V → ℝ) (v : V) : ℝ :=
  ((Δ : ℝ) - (F.degree v : ℝ)) / (Δ : ℝ) +
    (1 / (Δ : ℝ)) * ∑ i ∈ F.neighborFinset v, psiFun (dCommon F Δ v i / b i)

/-- `Φ_v(b) = Q exp(-Π_v(b)/Q)` with `Q = 1 + s`. -/
noncomputable def PhiMap (s : ℝ) (F : SimpleGraph V) [DecidableRel F.Adj] (Δ : ℕ) (b : V → ℝ)
    (v : V) : ℝ :=
  (1 + s) * Real.exp (-(PiMap F Δ b v) / (1 + s))

/-- `b_max = Q e^{-1/Q}`. -/
noncomputable def bMax (s : ℝ) : ℝ := (1 + s) * Real.exp (-1 / (1 + s))

/-- `b` is a fixed point of `Φ` in the box `[s, b_max]^V`. -/
def IsThresholdFixedPoint (s : ℝ) (F : SimpleGraph V) [DecidableRel F.Adj] (Δ : ℕ)
    (b : V → ℝ) : Prop :=
  (∀ v, s ≤ b v ∧ b v ≤ bMax s) ∧ ∀ v, PhiMap s F Δ b v = b v

/-- `D_v(X) = (s + |X|/Δ) exp(-(sΔ + |X|)⁻¹ ∑_{i ∈ X} ψ(|N(i) ∩ X|/(Δ b_i)))`. -/
noncomputable def subsetThreshold (s : ℝ) (F : SimpleGraph V) [DecidableRel F.Adj] (Δ : ℕ)
    (b : V → ℝ) (X : Finset V) : ℝ :=
  (s + (X.card : ℝ) / (Δ : ℝ)) *
    Real.exp (-(1 / (s * (Δ : ℝ) + (X.card : ℝ))) *
      ∑ i ∈ X, psiFun (((F.neighborFinset i ∩ X).card : ℝ) / ((Δ : ℝ) * b i)))

/-- **Proposition F(1), statement**: `Φ` is nondecreasing on positive vectors, maps
`[s, b_max]^V` into itself, and has a unique fixed point there. -/
def FixedPointStatement (s : ℝ) (F : SimpleGraph V) [DecidableRel F.Adj] (Δ : ℕ) : Prop :=
  (∀ b b' : V → ℝ, (∀ v, 0 < b v) → (∀ v, b v ≤ b' v) →
      ∀ v, PhiMap s F Δ b v ≤ PhiMap s F Δ b' v) ∧
  (∀ b : V → ℝ, (∀ v, s ≤ b v ∧ b v ≤ bMax s) →
      ∀ v, s ≤ PhiMap s F Δ b v ∧ PhiMap s F Δ b v ≤ bMax s) ∧
  (∃ b : V → ℝ, IsThresholdFixedPoint s F Δ b ∧
      ∀ b' : V → ℝ, IsThresholdFixedPoint s F Δ b' → b' = b)

end FixedPoint

/-- **Proposition F(2), statement**: for every `s ∈ (0,1)` and `ε > 0` there are `Δ_{s,ε}` and
`C_{s,ε}` such that for `Δ ≥ Δ_{s,ε}`, every graph `F` of maximum degree at most `Δ`, every
`q ≥ (1+s)Δ` and the fixed point `b`, the number `b_v - ε` is an admissible threshold at every
vertex `v`, with constant `C_{s,ε}`. -/
def AdmissibleFixedPoint.{u} : Prop :=
  ∀ (s ε : ℝ), 0 < s → s < 1 → 0 < ε →
    ∃ (Δ₀ : ℕ) (C₀ : ℝ), ∀ (V : Type u) [Fintype V] [DecidableEq V]
      (F : SimpleGraph V) [DecidableRel F.Adj] (Δ q : ℕ),
      Δ₀ ≤ Δ → (∀ v, F.degree v ≤ Δ) → (1 + s) * (Δ : ℝ) ≤ (q : ℝ) →
      ∀ b : V → ℝ, IsThresholdFixedPoint s F Δ b →
        ∀ v, Admissible F (unifList q) Δ v (b v - ε) C₀

/-- **Proposition F(3), statement**: for every `s ∈ (0,1)` and `ε > 0` there are `Δ'_{s,ε}` and
`C'_{s,ε}` such that for `Δ ≥ Δ'_{s,ε}`, every vertex `v` of degree `Δ` and every
`X ⊆ N_F(v)`, the number `D_v(X) - ε` is an admissible threshold at `v`. -/
def AdmissibleSubset.{u} : Prop :=
  ∀ (s ε : ℝ), 0 < s → s < 1 → 0 < ε →
    ∃ (Δ₀ : ℕ) (C₀ : ℝ), ∀ (V : Type u) [Fintype V] [DecidableEq V]
      (F : SimpleGraph V) [DecidableRel F.Adj] (Δ q : ℕ),
      Δ₀ ≤ Δ → (∀ v, F.degree v ≤ Δ) → (1 + s) * (Δ : ℝ) ≤ (q : ℝ) →
      ∀ b : V → ℝ, IsThresholdFixedPoint s F Δ b →
        ∀ v, F.degree v = Δ → ∀ X : Finset V, X ⊆ F.neighborFinset v →
          Admissible F (unifList q) Δ v (subsetThreshold s F Δ b X - ε) C₀

/-! ### Constants of Section 6 -/

/-- `s = 311/2000 = 0.1555`. -/
noncomputable def sG : ℝ := 311 / 2000
/-- `Q = 1 + s = 2311/2000`. -/
noncomputable def QG : ℝ := 1 + sG
/-- `δ = 10⁻⁸`. -/
noncomputable def deltaG : ℝ := 1 / 100000000
/-- `e₀ = 2.71828`. -/
noncomputable def e0G : ℝ := 271828 / 100000
/-- `ρ = √(e₀/e)`. -/
noncomputable def rhoG : ℝ := Real.sqrt (e0G / Real.exp 1)
/-- `ℓ_s = ψ'(1/s)/(s Q)`. -/
noncomputable def ellS : ℝ := psiDeriv (1 / sG) / (sG * QG)
/-- Slope function `k(ξ) = (1/2)(1 - ξ) + (249/200) ξ`. -/
noncomputable def slopeK (ξ : ℝ) : ℝ := 1 / 2 * (1 - ξ) + 249 / 200 * ξ
/-- The tangent points `𝒴 = (0.05, 0.85, 2, 3.4, 4.8, 6.2)`. -/
noncomputable def tangY : Fin 6 → ℝ := ![5 / 100, 85 / 100, 2, 34 / 10, 48 / 10, 62 / 10]
/-- The tangent points `Υ = (1, 1.5, 2.2)`. -/
noncomputable def tangU : Fin 3 → ℝ := ![1, 15 / 10, 22 / 10]

/-- `ε_l = (1 - (l+1)/720) ℓ_s`. -/
noncomputable def epsSlab (l : Fin 720) : ℝ :=
  (1 - ((l : ℝ) + 1) / 720) * ellS

/-- **The witness** of Section 6: numbers `0 = ς₀ < ⋯ < ς₅₆ = 1`; for each type `z < 112` a
nondecreasing height `h_z : [0,1] → [1/500, 1]`, affine on each `[l/720, (l+1)/720]`; and for
each `z` and each knot `k/720` nonnegative vectors `w_z(k/720) ∈ ℝ¹⁰`, `m_z(k/720) ∈ ℝ⁷` such
that the entries of `w_z(k/720)` sum to `h_z(k/720)`. -/
structure Witness where
  ς : Fin 113 → ℝ
  ς_zero : ς 0 = 0
  ς_last : ς (Fin.last 112) = 1
  ς_strictMono : StrictMono ς
  h : Fin 112 → ℝ → ℝ
  h_affine : ∀ (z : Fin 112) (l : Fin 720) (x : ℝ),
    (l : ℝ) / 720 ≤ x → x ≤ ((l : ℝ) + 1) / 720 →
      h z x = (1 - (720 * x - (l : ℝ))) * h z ((l : ℝ) / 720) +
        (720 * x - (l : ℝ)) * h z (((l : ℝ) + 1) / 720)
  h_mono : ∀ z : Fin 112, MonotoneOn (h z) (Set.Icc 0 1)
  h_lower : ∀ (z : Fin 112) (x : ℝ), x ∈ Set.Icc (0 : ℝ) 1 → 1 / 500 ≤ h z x
  h_upper : ∀ (z : Fin 112) (x : ℝ), x ∈ Set.Icc (0 : ℝ) 1 → h z x ≤ 1
  w : Fin 112 → Fin 721 → Fin 10 → ℝ
  m : Fin 112 → Fin 721 → Fin 7 → ℝ
  w_nonneg : ∀ z k a, 0 ≤ w z k a
  m_nonneg : ∀ z k a, 0 ≤ m z k a
  w_sum : ∀ (z : Fin 112) (k : Fin 721), ∑ a, w z k a = h z ((k : ℝ) / 720)

namespace Witness

variable (W : Witness)

/-- `p_z = ψ(ς_z/s)`. -/
noncomputable def p (z : Fin 113) : ℝ := psiFun (W.ς z / sG)

/-- `B_z = Q exp(-p_z/Q)`. -/
noncomputable def B (z : Fin 113) : ℝ := QG * Real.exp (-(W.p z) / QG)

/-- `g_j = 1/s - 1/B_{j+1}`. -/
noncomputable def gap (j : Fin 112) : ℝ := 1 / sG - 1 / W.B j.succ

/-- `Ξ_ε(x, t, t̄, j)`, with `η = min{ε, s/b_max}` in the denominator. -/
noncomputable def Xi (ε x tb : ℝ) (j : Fin 112) : ℝ :=
  x * tb * (ε * W.gap j / (1 - min ε (sG / bMax sG)) + 4 / 5 * ellS * Real.sqrt (W.gap j)) -
    4 / 25 * (1 - x) * ellS

/-- Lower pressure function `Π̲(x, t, t̄, j)`. -/
noncomputable def PiLow (x t tb : ℝ) (j : Fin 112) : ℝ :=
  x * psiFun ((t + tb) / W.B j.castSucc) + (1 - x) + x * tb * (psiFun (1 / bMax sG) - 1)

/-- Upper pressure function `Π̄_{y,ε}(x, t, t̄, j)`. -/
noncomputable def PiUp (y ε x t tb : ℝ) (j : Fin 112) : ℝ :=
  x * psiFun ((t + tb) / W.B j.succ) + (1 - x) * (psiFun y - y * psiDeriv y) +
    psiDeriv y * (((1 - x) ^ 2 + x * tb) / sG - W.Xi ε x tb j)

/-- The seven constraint functions `𝐌_{z,ε}(x, t, t̄, j)`. -/
noncomputable def Mvec (z : Fin 112) (ε x t tb : ℝ) (j : Fin 112) : Fin 7 → ℝ :=
  Fin.cons (W.PiLow x t tb j - W.p z.succ)
    (fun a : Fin 6 => W.p z.castSucc - W.PiUp (tangY a) ε x t tb j)

/-- The ten lower-bound functions `𝐕_{z,ε,x₀}(x, t, t̄, j)`. -/
noncomputable def Vvec (z : Fin 112) (ε x₀ x t tb : ℝ) (j : Fin 112) : Fin 10 → ℝ :=
  Fin.cons (W.B z.succ)
    (Fin.append
      (fun a : Fin 6 =>
        W.B z.castSucc * (1 + (W.p z.castSucc - W.PiUp (tangY a) ε x t tb j) / QG))
      (fun a : Fin 3 =>
        min (W.B z.castSucc)
          (Real.exp (-(x₀ * tangU a / (sG + x₀))) *
            ((1 + x₀ * tangU a / (sG + x₀)) * (sG + x) - x * psiFun (t / W.B j.succ)))))

/-- `J_{l,z,j}(ξ)`: the supremum of
`h_j(ξ') E_{k(x), k(ξ'), ξ'/(s-δ)}(ρ √(h_z(x) β/(h_j(ξ') β')))` over `0 ≤ ξ' ≤ ξ`,
`x ∈ [l/720, (l+1)/720]`, `β ∈ [B_{z+1} - δ, B_z - δ]`, `β' ∈ [B_{j+1} - δ, B_j - δ]`. -/
noncomputable def Jfun (l : Fin 720) (z j : Fin 112) (ξ : ℝ) : ℝ :=
  sSup {val : ℝ | ∃ ξ' x β β' : ℝ, 0 ≤ ξ' ∧ ξ' ≤ ξ ∧
    (l : ℝ) / 720 ≤ x ∧ x ≤ ((l : ℝ) + 1) / 720 ∧
    W.B z.succ - deltaG ≤ β ∧ β ≤ W.B z.castSucc - deltaG ∧
    W.B j.succ - deltaG ≤ β' ∧ β' ≤ W.B j.castSucc - deltaG ∧
    val = W.h j ξ' * occE (slopeK x) (slopeK ξ') (ENNReal.ofReal (ξ' / (sG - deltaG)))
      (rhoG * Real.sqrt (W.h z x * β / (W.h j ξ' * β')))}

/-- The row `ℒ^{x₀}_{l,z,j}(x, t, t̄)` for the knot `x₀ = k/720`. -/
noncomputable def Lrow (l : Fin 720) (z j : Fin 112) (k : Fin 721) (x t tb : ℝ) : ℝ :=
  e0G * ∑ a, W.w z k a * W.Vvec z (epsSlab l) ((k : ℝ) / 720) x t tb j a +
    ∑ a, W.m z k a * W.Mvec z (epsSlab l) x t tb j a

end Witness

/-- **Proposition N (numerical inequality)** for the witness `W`: for all slabs `l < 720`, all
types `z, j < 112` and all real `x ∈ [l/720, (l+1)/720]`, `0 ≤ t ≤ x`, `0 ≤ t̄ ≤ 1 - x`, with
`ϑ = 720x - l`,
`(1 - ϑ) ℒ^{l/720}_{l,z,j}(x,t,t̄) + ϑ ℒ^{(l+1)/720}_{l,z,j}(x,t,t̄)
  ≥ x ∫₀¹ J_{l,z,j}(1 - t̄ - u t) du + 2·10⁻⁷`.
This is verified by computer (interval arithmetic) for the witness shipped with the paper; in the
Lean development it is only ever used as a hypothesis. -/
def PropN (W : Witness) : Prop :=
  ∀ (l : Fin 720) (z j : Fin 112) (x t tb : ℝ),
    (l : ℝ) / 720 ≤ x → x ≤ ((l : ℝ) + 1) / 720 → 0 ≤ t → t ≤ x → 0 ≤ tb → tb ≤ 1 - x →
    x * (∫ u in (0 : ℝ)..1, W.Jfun l z j (1 - tb - u * t)) + 2 / 10000000 ≤
      (1 - (720 * x - (l : ℝ))) * W.Lrow l z j l.castSucc x t tb +
        (720 * x - (l : ℝ)) * W.Lrow l z j l.succ x t tb

section Caps

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A valid assignment of types: `p_z ≤ Π_v ≤ p_{z+1}` for `z = typ v`. -/
def IsTypeAssignment (W : Witness) (F : SimpleGraph V) [DecidableRel F.Adj] (Δ : ℕ)
    (b : V → ℝ) (typ : V → Fin 112) : Prop :=
  ∀ v, W.p (typ v).castSucc ≤ PiMap F Δ b v ∧ PiMap F Δ b v ≤ W.p (typ v).succ

/-- Refined threshold `b*_v = min{B_z, max{b_v, max_{X ⊆ N(v)} D_v(X)}}` for a vertex of degree
`Δ` and type `z`, and `b*_v = b_v` otherwise (leaves). -/
noncomputable def bStar (W : Witness) (F : SimpleGraph V) [DecidableRel F.Adj] (Δ : ℕ)
    (b : V → ℝ) (typ : V → Fin 112) (v : V) : ℝ :=
  if F.degree v = Δ then
    min (W.B (typ v).castSucc)
      (max (b v)
        ((F.neighborFinset v).powerset.sup' ⟨∅, Finset.empty_mem_powerset _⟩
          (fun X => subsetThreshold sG F Δ b X)))
  else b v

/-- The caps `Λ_v = 1/(Δ (b*_v - δ))` of Section 6. -/
noncomputable def capG (W : Witness) (F : SimpleGraph V) [DecidableRel F.Adj] (Δ : ℕ)
    (b : V → ℝ) (typ : V → Fin 112) (v : V) : ℝ :=
  1 / ((Δ : ℝ) * (bStar W F Δ b typ v - deltaG))

/-- Residual degree `ξ = deg_{F[S]}(v)/Δ` of the node `(S, v)`. -/
noncomputable def resDeg (F : SimpleGraph V) [DecidableRel F.Adj] (Δ : ℕ) (S : Finset V)
    (v : V) : ℝ :=
  ((F.neighborFinset v ∩ S).card : ℝ) / (Δ : ℝ)

/-- **Proposition O (ordered contraction), conclusion**: for every induced subgraph `F[S]` and
every `v ∈ S` there is an ordering `w_1, …, w_d` of `N_{F[S]}(v)` such that, with the node data
`β = b*_v - δ`, `η = h_z(ξ)`, `k = k(ξ)`, `τ = ξ/(s - δ)` (`z` the type and `ξΔ` the residual
degree), the hypothesis of Lemma H3 holds with `ρ = √(e₀/e)`:
`Δ⁻¹ ∑_i η(ω_i) E_{k(ω), k(ω_i), τ(ω_i)}(ρ a(ω)/a(ω_i)) ≤ e ρ² β(ω) η(ω)`. -/
def OrderedContraction (W : Witness) (F : SimpleGraph V) [DecidableRel F.Adj] (Δ : ℕ)
    (b : V → ℝ) (typ : V → Fin 112) : Prop :=
  ∀ (S : Finset V) (v : V), v ∈ S →
    ∃ ws : List V, ws.Nodup ∧ ws.toFinset = F.neighborFinset v ∩ S ∧
      (1 / (Δ : ℝ)) * ∑ i : Fin ws.length,
        W.h (typ (ws.get i)) (resDeg F Δ (S \ insert v (ws.take i.1).toFinset) (ws.get i)) *
          occE (slopeK (resDeg F Δ S v))
            (slopeK (resDeg F Δ (S \ insert v (ws.take i.1).toFinset) (ws.get i)))
            (ENNReal.ofReal
              (resDeg F Δ (S \ insert v (ws.take i.1).toFinset) (ws.get i) / (sG - deltaG)))
            (rhoG *
              Real.sqrt (W.h (typ v) (resDeg F Δ S v) * (bStar W F Δ b typ v - deltaG)) /
              Real.sqrt
                (W.h (typ (ws.get i))
                    (resDeg F Δ (S \ insert v (ws.take i.1).toFinset) (ws.get i)) *
                  (bStar W F Δ b typ (ws.get i) - deltaG))) ≤
        Real.exp 1 * rhoG ^ 2 * (bStar W F Δ b typ v - deltaG) * W.h (typ v) (resDeg F Δ S v)

end Caps

/-- **Hard-core gap for the caps of Section 6, statement** (Proposition O + Lemmas H3, H2, H1;
this is condition (HC) of Theorem C in the proof of Theorem A): there are absolute `θ ∈ (0, 1]`
and `Δ₃` such that for every `Δ ≥ Δ₃`, every graph `F` of maximum degree at most `Δ` in which
every vertex of degree at least `2` has degree exactly `Δ` (a padded graph), every fixed point
`b` of `Φ` (with `s = 311/2000`) and every valid type assignment, all hard-core measures on
induced subgraphs of `F` with activities below the caps `Λ_v = 1/(Δ(b*_v - δ))` have unit-rate
gap at least `θ`. -/
def HCGeneral.{u} (W : Witness) : Prop :=
  ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ ∃ Δ₃ : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj] (Δ : ℕ),
    Δ₃ ≤ Δ → (∀ v, F.degree v ≤ Δ) → (∀ v, 2 ≤ F.degree v → F.degree v = Δ) →
    ∀ (b : V → ℝ) (typ : V → Fin 112),
      IsThresholdFixedPoint sG F Δ b → IsTypeAssignment W F Δ b typ →
        HCGap F (capG W F Δ b typ) θ

/-- **Theorem A (general graphs), conclusion** (to be proved from `PropN W`): there are absolute
`κ > 0` and `Δ₀` such that for every `Δ ≥ Δ₀`, every graph `G` on `n ≥ 1` vertices of maximum
degree at most `Δ` and every integer `q ≥ (2311/2000) Δ`, the uniform measure on proper
`q`-colourings satisfies the unit-rate Poincaré inequality with constant `κ`, the heat-bath
chain has `gap(P) ≥ κ/n`, and `t_mix(P, ε) ≤ ⌈(n/κ)((n/2) ln q + ln(1/ε))⌉` for `ε ∈ (0, 1)`. -/
def TheoremAStatement.{u} : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∃ Δ₀ : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Δ q : ℕ),
    Δ₀ ≤ Δ → (∀ v, G.degree v ≤ Δ) → (2311 / 2000 : ℝ) * (Δ : ℝ) ≤ (q : ℝ) →
      HasUnitRateGap G (unifList q) κ ∧
      HasChainGap (Ω G (unifList q)) (heatBathKernel G (unifList q)) (κ / (Fintype.card V : ℝ)) ∧
      (∀ ε : ℝ, 0 < ε → ε < 1 → ∀ σ₀ ∈ Ω G (unifList q), ∀ t : ℕ,
        ⌈((Fintype.card V : ℝ) / κ) *
          ((Fintype.card V : ℝ) / 2 * Real.log (q : ℝ) + Real.log (1 / ε))⌉₊ ≤ t →
        tvDist (Ω G (unifList q))
          (fun y => markovPow (Ω G (unifList q)) (heatBathKernel G (unifList q)) t σ₀ y) ≤ ε)

end ColoringTriangleFree
