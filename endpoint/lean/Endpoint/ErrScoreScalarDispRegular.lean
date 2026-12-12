import Endpoint.ErrScoreScalarDispFrame
import Endpoint.ThinningExpectCapped

/-! # Dispersion from the original palette floor and the virtual-slot cap -/

open Finset ColoringFiveQuarters
open scoped Classical
noncomputable section

namespace Endpoint

open ReportLaw Masks JointReport

theorem Masks.Dispersion.bridge_regular {V C : Type*} [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] {s r : Finset V} {x : V → Option C} {a ρ : ℝ}
    (hs : s.card ≤ Fintype.card C) (hx : ∀ i ∈ r, x i ≠ none)
    (hr : 0 < ρ) (hr' : 9 * ρ ≤ 1/8)
    (hlarge : 8 ≤ ρ * Fintype.card C)
    (ha : a * Fintype.card C ≤ (Reports.legal s x).card)
    (hl : 4 * ((s \ r).card : ℝ) + 16 * ρ * Fintype.card C ≤ a * Fintype.card C) :
    ((ρ * a / 64) * Fintype.card C ≤ ∑ z, Thinning.u s ρ x r z) ∧
      BridgeMass s ρ x r (ρ * a / 64) := by
  have hρ : ρ ≤ 1 := by linarith
  have hq : 0 ≤ (16 : ℝ) * ρ * Fintype.card C := by positivity
  refine ⟨Thinning.regular_restricted_lower hs hx hr hρ hlarge ha (by linarith), ?_⟩
  intro I hI hcard
  have hd : 0 < 1-ρ := by linarith
  have h₁ : ρ ≤ ρ / (1-ρ)^2 := by
    rw [le_div_iff₀ (by positivity)]
    exact mul_le_of_le_one_right hr.le (by nlinarith)
  have h₂ : ρ / (1-ρ)^2 ≤ 5 * ρ / 4 := by
    rw [div_le_iff₀ (by positivity)]
    have he : 1 ≤ 5 / 4 * (1 - ρ) ^ 2 := by nlinarith [sq_nonneg ρ]
    linear_combination ρ * he
  have h₃ : ρ / (1-ρ)^2 ≤ 1 := by linarith
  refine Thinning.regular_capped_excluding sdiff_subset hs hx hr h₁ h₃ h₂ hlarge ha ?_
  have hsub : s \ ((s \ I) ∩ r) ⊆ (s \ r) ∪ I := by
    intro i hi
    by_cases hi' : i ∈ I
    · exact mem_union_right _ hi'
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hi
    exact mem_union_left _ (mem_sdiff.mpr ⟨hm,
      fun hr => hn (mem_inter.mpr ⟨mem_sdiff.mpr ⟨hm,hi'⟩,hr⟩)⟩)
  have hdif : ((s \ ((s \ I) ∩ r)).card : ℝ) ≤ ((s \ r).card : ℝ) + I.card := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  linarith

namespace History.Frame

universe u

variable {V S : Type u} {C : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  [Fintype S] [DecidableEq S] {t : ℕ} (A : Frame V C) (d : C) (j : S ↪ V)
  (good : Record S V C t → Prop)
  {ρ : ℝ} (hρ : 0 < ρ) (hs : 9 * ρ ≤ 1 / 8) (c₁ : ℝ)
  (center : A.Chosen d j good → ℝ) (reg : A.Chosen d j good → (V → Option C) → Bool)

local notation "P" => (A.eightDraws d j good hρ hs c₁ center reg)

omit [Fintype S] [DecidableEq S] in
theorem eight_dispersion_regular (f : (V → C) → ℝ) (w : A.Chosen d j good)
    {a : ℝ} (ha : 0 < a) (hlarge : 8 ≤ ρ * Fintype.card C)
    (hvirt : let b := A.endFrame d j w.val.1
             let i := j w.val.2.val
             4 * ((b.original i \ b.graph.neighborFinset i).card : ℝ) +
               16 * ρ * Fintype.card C ≤ a * Fintype.card C)
    (hreg : ∀ σ : ↥(A.endFrame d j w.val.1).space,
      let b := A.endFrame d j w.val.1
      let i := j w.val.2.val
      reg w (slots (b.memo i) b.graph i σ.val) →
        a * Fintype.card C ≤ (availCard b.graph b.palette σ.val i : ℝ)) :
    avg ((P).raw f w).μ ((P).raw f w).dispersion ≤
      2 * (1 + 2/ρ^2) / (ρ*a/64)^2 * (P).pairJ f w := by
  refine A.eight_dispersion d j good hρ hs c₁ center reg f w (by positivity) ?_
  intro σ b i x r h
  refine Dispersion.bridge_regular (b.slack i).le ?_ hρ hs hlarge ?_ hvirt
  · intro k hk
    have hk' := (SimpleGraph.mem_neighborFinset b.graph i k).mp hk
    simp [x, slots, hk']
  · have he := hreg σ h
    change a * Fintype.card C ≤ ((avail b.graph b.palette σ.val i).card : ℝ) at he
    rw [avail_eq _ _ _ _ _ (b.sub i) (b.legal i w.property.2.2)] at he
    exact he

end History.Frame
end Endpoint
