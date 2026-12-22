import Potts.Model.Defs

/-! # Potts measures without blanks, weighted variance and edge projections

`pw G β A x` is the unnormalized List Potts weight with lists `A` (a pinned
site has a singleton list) and real edge factors `β`. Expectations and
variances are taken with respect to an unnormalized weight `π` on a finite
set of states; `condE Ω π U f` is the conditional expectation of `f` given
the labels on the sites `U`.
-/

open Finset ColoringFiveQuarters

namespace Potts

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Unnormalized List Potts weight: `∏` of `β e` over monochromatic edges. -/
def pw (G : SimpleGraph V) [DecidableRel G.Adj] (β : Sym2 V → ℝ) (A : V → Finset ℕ)
    (x : V → ℕ) : ℝ :=
  (if x ∈ Fintype.piFinset A then 1 else 0) * ∏ e ∈ mono G x, β e

/-- Expectation of `f` under the normalized weight `π` on `Ω`. -/
def wE (Ω : Finset (V → ℕ)) (π f : (V → ℕ) → ℝ) : ℝ :=
  (∑ x ∈ Ω, π x * f x) / ∑ x ∈ Ω, π x

/-- Variance of `f` under the normalized weight `π` on `Ω`. -/
def wVar (Ω : Finset (V → ℕ)) (π f : (V → ℕ) → ℝ) : ℝ :=
  wE Ω π fun x => (f x - wE Ω π f) ^ 2

/-- Conditional expectation of `f` given the labels on the sites `U`. -/
def condE (Ω : Finset (V → ℕ)) (π f : (V → ℕ) → ℝ) (U : Finset V) (x : V → ℕ) : ℝ :=
  (∑ y ∈ Ω.filter (fun y => ∀ i ∈ U, y i = x i), π y * f y) /
    ∑ y ∈ Ω.filter (fun y => ∀ i ∈ U, y i = x i), π y

/-- The two endpoints of an edge, as a set of sites. -/
def ends (e : Sym2 V) : Finset V := univ.filter (· ∈ e)

/-- Number of edges of `E` at the site `i`. -/
def edgeDeg (E : Finset (Sym2 V)) (i : V) : ℕ := (E.filter (i ∈ ·)).card

end

end Potts
