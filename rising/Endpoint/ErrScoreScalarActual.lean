import Endpoint.ErrScoreScalarComparison
import Endpoint.ErrScoreScalarLip

/-! # The common scalar estimate for the categorical score -/

open Finset ColoringFiveQuarters
open scoped Classical
noncomputable section
namespace Endpoint.History.Frame
open ReportLaw Masks Reports

universe u

variable {V S : Type u} {C : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  [Fintype S] [DecidableEq S] {t : ℕ} (A : Frame V C) (d : C) (j : S ↪ V)
  (good : Record S V C t → Prop) {ρ : ℝ} (hρ : 0 < ρ) (hs : 9 * ρ ≤ 1/8)
  (c₁ : ℝ) (center : A.Chosen d j good → ℝ) (reg : A.Chosen d j good → (V → Option C) → Bool)
  (f : (V → C) → ℝ) (w : A.Chosen d j good)

local notation "B" => (A.endFrame d j (Sigma.fst w.val))
local notation "i" => (j (Subtype.val (Sigma.snd w.val)))
local notation "P" => (A.eightDraws d j good hρ hs c₁ center reg)
local notation "R" => (Draws.raw (A.eightDraws d j good hρ hs c₁ center reg) f w)

def scalarCoefficient (ρ α D : ℝ) :=
  let c := ρ * α / 64
  2 + 6 * D^2/c + (2 + 18 * 304 / c^2) * (2 * (1 + 2/ρ^2) / c^2)

lemma scalarCoefficient_nonneg {α : ℝ} (hρ : 0 < ρ) (ha : 0 < α) (D : ℝ) :
    0 ≤ scalarCoefficient ρ α D := by
  unfold scalarCoefficient
  dsimp
  positivity

omit [Fintype S] [DecidableEq S] in
theorem eight_scalar {α β D : ℝ} {T : Type*} [Fintype T] {L : (R).Lift T}
    {b : Parent.Cutoff L} {χ : ↥(B).space → ℝ}
    (hp : A.FixedPins) (hmargin : ∀ v, (A.original v).card + 2 ≤ Fintype.card C)
    (ha : 0 < α) (hlarge : 8 ≤ ρ * Fintype.card C)
    (hv : 4 * (((B).original i \ (B).graph.neighborFinset i).card +
      4 * β * (Fintype.card C : ℝ)) ≤ α * Fintype.card C)
    (hv' : 4 * (((B).original i \ (B).graph.neighborFinset i).card : ℝ) +
        16 * ρ * Fintype.card C ≤ α * Fintype.card C)
    (hreg : ∀ σ : ↥(B).space,
      let x := slots ((B).memo i) (B).graph i σ.val
      reg w x → α * Fintype.card C ≤ ((Reports.legal ((B).original i) x).card : ℝ) ∧
      ∀ z, ((holders ((B).original i) x z).card : ℝ) ≤ 2 * β * Fintype.card C)
    (hχ : b.Covers χ)
    (hloc : ∀ x y, (B).scalarSlots i x y = 0 → χ x = χ y)
    (hslope : ∀ x y, (x,y) ∈ (B).scalarEdges →
      χ x - χ y ≤ D * (B).scalarSlots i x y / Fintype.card C)
    (hboundary : ∀ x y, (x,y) ∈ (B).scalarEdges → χ y < χ x →
      ∀ z, 0 < (R).p x z → 0 < (R).t x z → b.π x z = 1)
    (hd : center w = avg (R).μ ((R).clipped χ)) :
    (R).scalarCost ≤ scalarCoefficient ρ α D * ((P).pairJ f w + b.U) := by
  have hc := (P).scalar_comparison f w ha (by norm_num : (0:ℝ) ≤ 304) hlarge hv
    ((le_add_of_nonneg_right (by positivity)).trans hv') hreg hχ
    ((B).scalar_lip i hρ (P).small) hslope hboundary
  have hdisp := A.eight_dispersion_regular d j good hρ hs c₁ center reg f w ha hlarge hv'
    (fun σ h => by
      change α * Fintype.card C ≤ ((avail (B).graph (B).palette σ.val i).card : ℝ)
      rw [avail_eq _ _ _ _ _ ((B).sub i) ((B).legal i w.property.2.2)]
      exact (hreg σ h).1)
  refine (B).common_center i (A.finish_lists d hp hmargin _ _) (Draws.inhabited_frame w)
    ((P).raw_uniform f w) ?_ hc hd ((P).pairJ_nonneg f w) (by positivity) hdisp
  intro x y h
  rw [Parent.clipped,Parent.clipped,hloc x y h,(P).meanRestricted_local f w x y h]

end Endpoint.History.Frame
