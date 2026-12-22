import Endpoint.MultiTwoLeafAction
import Endpoint.MultiTwoLeafPin

/-! # Summing the two-color leaf currents and paying for the pinning error -/

open Finset ColoringFiveQuarters Endpoint.Forest Endpoint.Pinning
open Endpoint.Palette.LeafEnergy
open Endpoint.Palette.TwoLeaf (pinList)
open scoped Classical

namespace Endpoint.Multi

noncomputable section

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {M : Multi V} {v : V}
  {L : V → Finset ℕ} {x : {i : V // i ≠ v}} {p T : Finset ℕ} {a b α β γ : ℕ}
  (σ : V → ℕ) (τ : {i : V // i ≠ v} → ℕ)

local notation "Y" => {i : V // i ≠ v}
local notation "N" => (M.delete v)
local notation "J" => (L ∘ Subtype.val)
local notation "K" => (pinList J x γ)
local notation "X" => {s // s ∈ Ω M.support L}
local notation "U" => {s // s ∈ Ω (support N) J}
local notation "U'" => {s // s ∈ Ω (support N) K}

local notation "π" => (offCenter (M := M) (L := L) v)
local notation "Z" => (unpinEquiv N J x γ)
local notation "E" => (univ.filter (fun z : U => Subtype.val z x = γ))

variable (hn : M.OneNeighbor v x) (hL : ∀ i, L i ⊆ T) (hT : T = {α,β,γ})
  (ha : α ≠ β) (hb : α ≠ γ) (hg : β ≠ γ) (hl : L v = {α,β})
  (w : V → ℝ) (hw : w v = 0)
  (f : ↥(Ω M.support L) → ℝ)
  (g : ↥(Ω (M.delete v).support (fun i => L i.val)) → ℝ)
  (g' : ↥(Ω (M.delete v).support (pinList (fun i => L i.val) x γ)) → ℝ)
  (hf : ∀ s u, (∀ j : {i : V // i ≠ v}, s.val j.val = u.val j) → f s = g u)
  (hf' : ∀ s u, (∀ j : {i : V // i ≠ v}, s.val j.val = u.val j) → f s = g' u)

local notation "r" => (fun i : Y => w (Subtype.val i))
local notation "F" => (M.doubleAction L σ w)
local notation "A" => (doubleAction N J τ r)
local notation "A'" => (doubleAction N K τ r)
local notation "δ" => (leafDelta (M := M) (v := v) (L := L) (x := x) (γ := γ) τ w g g')

include hn hL hT ha hb hg hl hw hf hf' in
theorem twoLeaf_energy :
    2 * (∑ u : U, (∑ p ∈ T.powersetCard 2, A p g u)^2) +
    2 * (∑ u : U', (∑ p ∈ T.powersetCard 2, A' p g' u)^2) -
    2 * ((∑ u ∈ E, δ {α,γ} u ^ 2) + (∑ u ∈ E, δ {β,γ} u ^ 2)) =
    ∑ j, fiberEnergy (fiber (M.project L v) j) 1
      (fun s => ∑ p ∈ T.powersetCard 2, F p f s) := by
  let B₀ := fun u : U => ∑ p ∈ T.powersetCard 2, A p g u
  let B₁ := fun u : U' => ∑ p ∈ T.powersetCard 2, A' p g' u
  let B' := fun u : U => if hu : u ∈ E then B₁ ((Z).symm ⟨u,hu⟩) else 0
  have he : ∑ u : U', B₁ u ^ 2 = ∑ u ∈ E, B' u ^ 2 := by
    rw [← sum_coe_sort (E)]
    exact Fintype.sum_equiv (Z) _ _ (fun u => by
      simp only [B',dif_pos (Z u).property,Subtype.coe_eta,Equiv.symm_apply_apply])
  rw [he,← sum_add_distrib]
  refine Palette.TwoLeaf.fiber_energy_eq π E (fun s => ∑ p ∈ T.powersetCard 2, F p f s)
    B₀ B' (δ {α,γ}) (δ {β,γ}) (M.project L v) (M.project_surjective L v)
    (fun s t => (M.project_eq L v s t).trans (M.offCenter_eq L v s t).symm) ?_ ?_
  · intro u hu
    have hne : u.val x ≠ γ := fun h => hu (mem_filter.mpr ⟨mem_univ _,h⟩)
    refine ⟨oneColor_ext hn hL hT ha hl u hne,fun s hs => ?_⟩
    rw [twoLeaf_extension σ τ hn hL hT hb hg hl w hw f g g' hf hf' s u (mem_filter.mp hs).2,
      leafDelta,dif_neg hu,add_zero]
  · intro u hu
    obtain ⟨s,t,hne,hs,hs',ht'⟩ := twoColor_ext hn ha hb hg hl u (mem_filter.mp hu).2
    have hext := twoLeaf_extension σ τ hn hL hT hb hg hl w hw f g g' hf hf'
    refine ⟨s,t,hne,hs,?_,?_,?_⟩
    · rw [hext s u (mem_filter.mp (show s ∈ fiber π u by simp [hs])).2,hs']
    · rw [hext t u (mem_filter.mp (show t ∈ fiber π u by simp [hs])).2,ht']
    · rw [show B' u = B₁ ((Z).symm ⟨u,hu⟩) by simp only [B',dif_pos hu]]
      exact twoLeaf_pin_action σ τ hn hT ha hb hg hl w hw f g g' hf hf' u hu

theorem twoLeaf_delta (hp : p.card = 2) (hγ : γ ∈ p)
    (hpos : ∀ j, j ≠ v → 0 < w j) (he : ∀ u : U', g ((N).unpin J x γ u) = g' u) :
    2 * (∑ u ∈ E, δ p u ^ 2) ≤ (N).assigned J τ x p r g := by
  refine le_trans ?_ ((N).delta_bound J τ x γ hp hγ r (fun j => hpos _ j.property) g g' he)
  rw [← sum_coe_sort (E)]
  apply le_of_eq
  congr 1
  symm
  exact Fintype.sum_equiv (Z) _ _ (fun u => by
    simp only [leafDelta,dif_pos (Z u).property,Subtype.coe_eta,Equiv.symm_apply_apply]
    rfl)

end
end Endpoint.Multi
