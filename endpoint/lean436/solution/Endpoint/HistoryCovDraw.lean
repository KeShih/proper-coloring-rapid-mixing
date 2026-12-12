import Endpoint.HistoryCovLocal
import Endpoint.HistoryCovSupport

/-! # Evaluating the corrected mask score after a report -/

open Finset ColoringFiveQuarters
open scoped Classical

noncomputable section
namespace Endpoint.History.Frame

open ReportLaw JointReport

variable {V C W : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    [Fintype W] {ρ : ℝ}
    (A : Frame V C) (d : C) (F : (V → C) → ℝ) (i : V)
    (D : Draw (A.original i) ρ W)
    (reg : (V → Option C) → Bool) (Z : (V → Option C) → W → ℝ) (n : ℕ)

/-- The mask, test and denominator are evaluated on the residual slots.
Only the uniform parent mean and report means use the previous frame. -/
def drawScore (y : Index V C) (τ : V → C) : ℝ :=
  let x := slots (A.memo i) A.graph i τ
  D.H x (A.graph.neighborFinset i)
    (fun z => childMean A.graph A.palette i d F z -
      Masks.avg (uniform A.graph A.palette) (fun σ => F σ.val))
    (Z x) n (fun z => ReportLaw.mass (A.original i) x z /
      ((Reports.legal (A.original i) x).card : ℝ)) (reg x) y

theorem drawScore_local (y : Index V C) (τ σ : V → C)
    (h : ∀ k, A.graph.Adj i k → τ k = σ k) :
    A.drawScore d F i D reg Z n y τ = A.drawScore d F i D reg Z n y σ := by
  have he : slots (A.memo i) A.graph i τ = slots (A.memo i) A.graph i σ := by
    funext k
    by_cases hk : A.graph.Adj i k
    · simp [slots,hk,h k hk]
    · simp [slots,hk]
  unfold drawScore
  rw [he]

theorem drawScore_parent (hρ : 0 < ρ) (hρ' : ρ < 1) (hi : A.live i)
    (hne : A.space.Nonempty) (center : ℝ) (y : Index V C) (σ : ↥A.space) :
    (D.parent (A.memo i) A.graph A.palette i d F hρ hρ' (A.slack i) (A.sub i) (A.legal i hi)
      hne center (fun s => reg (slots (A.memo i) A.graph i s.val))
      (fun s => Z (slots (A.memo i) A.graph i s.val)) n).H σ y =
      A.drawScore d F i D reg Z n y (outcome i d (some y) σ.val) := by
  have hp : (fun z => chance (A.original i) (A.memo i) A.graph A.palette i z σ.val) =
      (fun z => ReportLaw.mass (A.original i) (slots (A.memo i) A.graph i σ.val) z /
        ((Reports.legal (A.original i) (slots (A.memo i) A.graph i σ.val)).card : ℝ)) := by
    funext z
    rw [chance_eq,availCard,avail_eq _ _ _ _ _ (A.sub i) (A.legal i hi)]
  rw [A.drawScore_local d F i D reg Z n y _ σ.val (fun k hk => by
    simp [outcome,Erasure.project,recolor,hk.ne.symm])]
  simp only [Draw.parent,drawScore,hp]

theorem drawScore_zero (hρ : 0 < ρ) (hρ' : ρ < 1) (y : Index V C) (τ : V → C)
    (hr : ratio (slots (A.memo i) A.graph i τ) (A.graph.neighborFinset i)
      (A.original i) ρ y = 0) :
    A.drawScore d F i D reg Z n y τ = 0 :=
  D.H_support _ _ _ _ _ hρ hρ' (A.slack i) _ _ y hr

end Endpoint.History.Frame
end
