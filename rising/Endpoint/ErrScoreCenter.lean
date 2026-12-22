import Endpoint.ErrScoreTransfer

/-! # Choosing the centering constant from each parent law -/

open Finset ColoringFiveQuarters
open scoped Classical
noncomputable section

namespace Endpoint.History.Frame

open ReportLaw JointReport Masks

universe u
variable {V S : Type u} {C : Type} {W : Type*} [Fintype V] [DecidableEq V]
  [Fintype C] [DecidableEq C] [Fintype S] [DecidableEq S] [Fintype W]
  {t : ℕ} {A : Frame V C} {d : C} {j : S ↪ V} {good : Record S V C t → Prop}


namespace Draws

variable (P : A.Draws d j good W) (f : (V → C) → ℝ)
  (χ : ∀ w : (A.Chosen d j good), ↥(A.endFrame d j w.val.1).space → ℝ)

def centerAt (w : (A.Chosen d j good)) := avg (P.raw f w).μ ((P.raw f w).clipped (χ w))

omit [DecidableEq S] [Fintype S] in
theorem center_invariant (e : (A.Chosen d j good) → ℝ) :
    ({ P with center := e } : A.Draws d j good W).centerAt f χ = P.centerAt f χ := rfl

end Draws

variable (A d j good) {ρ : ℝ} (hρ : 0 < ρ) (hs : 9 * ρ ≤ 1 / 8) (c₁ : ℝ)
  (reg : (A.Chosen d j good) → (V → Option C) → Bool)
  (f : (V → C) → ℝ) (χ : ∀ w : (A.Chosen d j good), ↥(A.endFrame d j w.val.1).space → ℝ)

/-- Computing the scalar from a zero-centered draw leaves all posterior means intact. -/
def eightCenter :=
  (A.eightDraws d j good hρ hs c₁ 0 reg).centerAt f χ

def centeredDraws : A.Draws d j good (V → Tag) :=
  A.eightDraws d j good hρ hs c₁ (A.eightCenter d j good hρ hs c₁ reg f χ) reg

omit [DecidableEq S] [Fintype S] in
theorem centeredDraws_scalar (w : (A.Chosen d j good)) :
    let R := (A.centeredDraws d j good hρ hs c₁ reg f χ).raw f w
    R.d = avg R.μ (R.clipped (χ w)) := rfl

end Endpoint.History.Frame
end
