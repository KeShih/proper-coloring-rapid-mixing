import Endpoint.ErrScoreScalarDispActual
import Endpoint.ErrScorePairParent
import Endpoint.ErrScoreScalar
import Endpoint.HistoryCov

/-! # The regular dispersion estimate on a chosen parent history -/

open Finset ColoringFiveQuarters
open scoped Classical
noncomputable section
namespace Endpoint.History.Frame

open ReportLaw Masks JointReport

universe u

variable {V S : Type u} {C : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  [Fintype S] [DecidableEq S] {t : ℕ} (A : Frame V C) (d : C) (j : S ↪ V)
  (good : Record S V C t → Prop)
  {ρ : ℝ} (hρ : 0 < ρ) (hs : 9 * ρ ≤ 1 / 8) (c₁ : ℝ)
  (center : A.Chosen d j good → ℝ) (reg : A.Chosen d j good → (V → Option C) → Bool)

local notation "P" => (A.eightDraws d j good hρ hs c₁ center reg)

omit [Fintype S] [DecidableEq S] in
theorem eight_dispersion (f : (V → C) → ℝ) (w : A.Chosen d j good)
    {c : ℝ} (hc : 0 < c)
    (hm : ∀ σ : ↥(A.endFrame d j w.val.1).space,
      let b := A.endFrame d j w.val.1
      let i := j w.val.2.val
      let x := slots (b.memo i) b.graph i σ.val
      let r := b.graph.neighborFinset i
      reg w x → (c * Fintype.card C ≤ ∑ z, Thinning.u (b.original i) ρ x r z) ∧
        Dispersion.BridgeMass (b.original i) ρ x r c) :
    avg ((P).raw f w).μ ((P).raw f w).dispersion ≤
      2 * (1 + 2/ρ^2) / c^2 * (P).pairJ f w := by
  unfold Draws.pairJ avg
  rw [mul_sum]
  refine sum_le_sum fun σ _ => ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (((P).raw f w).μ_nonneg σ)
  let b := A.endFrame d j w.val.1
  let i := j w.val.2.val
  let x := slots (b.memo i) b.graph i σ.val
  let r := b.graph.neighborFinset i
  by_cases h : ((P).raw f w).regular σ
  · obtain ⟨hl,hb⟩ := hm σ h
    have ha : 0 < (availCard b.graph b.palette σ.val i : ℝ) :=
      Nat.cast_pos.mpr (availCard_pos σ.property i)
    have he : ((P).raw f w).p σ = fun z => ReportLaw.mass (b.original i) x z /
        (availCard b.graph b.palette σ.val i : ℝ) := by
      exact funext fun z => chance_eq (b.original i) (b.memo i) b.graph b.palette i σ.val z
    rw [Parent.dispersion, if_pos h, Parent.meanRestricted, he]
    exact Dispersion.report_dispersion x r (b.slack i) hρ hs hc ha ((P).raw f w).e hl hb
  · rw [Parent.dispersion, if_neg h]
    refine mul_nonneg (by positivity) ?_
    exact sum_nonneg fun z _ => sum_nonneg fun y _ =>
      mul_nonneg (((P).D w).pairK_nonneg _ _ _ (P).hρ (P).small (Nat.cast_nonneg _) z y)
        (sq_nonneg _)

end Endpoint.History.Frame
