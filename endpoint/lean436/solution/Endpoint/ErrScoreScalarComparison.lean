import Endpoint.ErrScoreScalarGraph
import Endpoint.ErrScoreScalarCommon
import Endpoint.ErrScoreScalarDispRegular

/-! # Restricted mass comparisons in the actual parent law -/

open Finset ColoringFiveQuarters
open scoped Classical
noncomputable section
namespace Endpoint.History.Frame.Draws
open ReportLaw Masks Reports

variable {V S C W : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  [Fintype S] [DecidableEq S] [Fintype W] {t : ℕ}
  {A : Frame V C} {d : C} {j : S ↪ V} {good : Record S V C t → Prop}
  (P : A.Draws d j good W) (f : (V → C) → ℝ) (w : A.Chosen d j good)

local notation "B" => (A.endFrame d j (Sigma.fst w.val))
local notation "i" => (j (Subtype.val (Sigma.snd w.val)))
local notation "R" => (P.raw f w)

omit [Fintype S] [DecidableEq S] in
theorem scalar_comparison {α β D K : ℝ} {T : Type*} [Fintype T] {L : (R).Lift T}
    {b : Parent.Cutoff L} {χ : ↥(B).space → ℝ}
    (ha : 0 < α) (hK : 0 ≤ K) (hlarge : 8 ≤ P.ρ * Fintype.card C)
    (hv : 4 * (((B).original i \ (B).graph.neighborFinset i).card +
      4 * β * (Fintype.card C : ℝ)) ≤ α * Fintype.card C)
    (hv' : 4 * (((B).original i \ (B).graph.neighborFinset i).card : ℝ) ≤ α * Fintype.card C)
    (hreg : ∀ σ : ↥(B).space, (R).regular σ →
      let x := slots ((B).memo i) (B).graph i σ.val
      α * Fintype.card C ≤ ((Reports.legal ((B).original i) x).card : ℝ) ∧
      ∀ z, ((holders ((B).original i) x z).card : ℝ) ≤ 2 * β * Fintype.card C)
    (hχ : b.Covers χ)
    (hvar : ∀ x y, ∑ z, |(B).scalarRaw i P.ρ x z - (B).scalarRaw i P.ρ y z| ≤
      K * (B).scalarSlots i x y / Fintype.card C)
    (hslope : ∀ x y, (x,y) ∈ (B).scalarEdges →
      χ x - χ y ≤ D * (B).scalarSlots i x y / Fintype.card C)
    (hboundary : ∀ x y, (x,y) ∈ (B).scalarEdges → χ y < χ x →
      ∀ z, 0 < (R).p x z → 0 < (R).t x z → b.π x z = 1) :
    b.Comparison χ ((B).scalarRaw i P.ρ) (B).scalarEdges ((B).scalarSlots i)
      (P.ρ*α/64) D K (Fintype.card C) := by
  have hρ := P.hρ
  have hq : 0 < (Fintype.card C : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt ((B).slack i))
  have hreg' (x) (hx : 0 < χ x) := hreg x
    (by_contra fun hn => hx.ne' (hχ.off x hn))
  refine ⟨by positivity, hq, hK, hχ, P.scalar_nonneg f w, P.scalar_le f w, P.scalar_scaled f w,
    ?_, ?_, fun x y _ => hvar x y, hslope, hboundary, (B).scalar_frequency i hρ P.small.le⟩
  · intro x hx
    have hmass := Thinning.regular_restricted_lower ((B).slack i).le
      (realSlots := (B).graph.neighborFinset i)
      (x := slots ((B).memo i) (B).graph i x.val)
      (fun v hv => by simp [slots,(SimpleGraph.mem_neighborFinset _ _ _).mp hv])
      hρ P.small.le hlarge (hreg' x hx).1 hv'
    refine le_trans (b := ∑ z, (B).scalarRaw i P.ρ x z) ?_
      (sum_le_sum fun z _ => P.scalar_le f w x z)
    unfold scalarRaw
    rw [← sum_div]
    exact (le_div_iff₀ hq).mpr hmass
  · intro x y he hx _
    exact (B).scalar_common i x y he hρ P.small.le hlarge (hreg' x hx).1 (hreg' x hx).2 hv

end Endpoint.History.Frame.Draws
