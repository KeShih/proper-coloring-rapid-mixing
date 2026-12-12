import Endpoint.MultiTwoLeafFiber
import Endpoint.TwoLeafOperator

/-! # The two-color leaf current on each extension -/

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

include hn hw hf in
private theorem ordinary_action (hp : p.card = 2)
    {s : X} {u : U} (hc : ∀ j : Y, s.val j.val = u.val j)
    (hcase : s.val v ∉ p ∨ s.val x.val ∉ p ∨ p ⊆ L v) :
    F p f s = A p g u := by
  have hpass (hh : Passive M v L J p s.val u.val) : F p f s = A p g u :=
    passive_doubleAction σ τ hp f g (fun _ _ h => hf _ _ h.color) hh
  by_cases hv : s.val v ∈ p
  · by_cases hx : s.val x.val ∈ p
    · exact leaf_doubleAction σ τ hp ((hcase.resolve_left (not_not.mpr hv)).resolve_left
        (not_not.mpr hx)) hw f g (fun _ _ h => hf _ _ h.color) (hn.leafMatch hc hv hx)
    · exact hpass (passive_isolated hc (fun i hi => by rw [(hn.adj _).mp hi]; exact hx))
  · exact hpass (passive_outside hc hv)

include hn hf' in
private theorem restricted_action (hp : p.card = 2)
    {s : X} {u : U'} (hc : ∀ j : Y, s.val j.val = u.val j)
    (hv : s.val v ∈ p) (hcase : ¬ p ⊆ L v ∨ s.val x.val ∉ p) :
    F p f s = A' p g' u := by
  rw [← mix_doubleAction,← mix_doubleAction,twoLeafMix σ τ hn hp (factor w) f g' hf' hc hv hcase]
  exact mix_factor_image (includeSet v) N K τ (fun d => sum_includeSet v d w) p g' u

def leafDelta (p : Finset ℕ) (u : U) : ℝ :=
  if h : u ∈ E then A' p g' ((Z).symm ⟨u,h⟩) - A p g u else 0

local notation "δ" => (leafDelta (M := M) (v := v) (L := L) (x := x) (γ := γ) τ w g g')

include hn hL hT hb hg hl hw hf hf' in
theorem twoLeaf_extension (s : X) (u : U) (he : π s = u) :
    (∑ p ∈ T.powersetCard 2, F p f s) = (∑ p ∈ T.powersetCard 2, A p g u) +
      δ {s.val v,γ} u := by
  have hc (j : Y) : s.val j.val = u.val j := by rw [← he]; rfl
  have hsv := ((mem_Ω_iff ..).mp s.property).1 v
  have hs := hL v hsv
  have hx := hL x.val (((mem_Ω_iff ..).mp s.property).1 x.val)
  have hne := ((mem_Ω_iff ..).mp s.property).2 v x.val ((hn.adj _).mpr rfl)
  rw [hl] at hsv
  have hvg : s.val v ≠ γ := by simp at hsv; grind
  let q : Finset ℕ := {s.val v,γ}
  have hq : q ∈ T.powersetCard 2 := mem_powersetCard.mpr
    ⟨insert_subset hs (singleton_subset_iff.mpr (by simp [hT])),card_pair hvg⟩
  have hpair (p : Finset ℕ) (hp : p ∈ T.powersetCard 2) :
      F p f s = A p g u + (if q = p then δ q u else 0) := by
    have hpc := (mem_powersetCard.mp hp).2
    by_cases h : s.val v ∈ p ∧ s.val x.val ∈ p ∧ ¬ p ⊆ L v
    · have hp' : p = {s.val v,s.val x.val} := (eq_of_subset_of_card_le
        (insert_subset h.1 (singleton_subset_iff.mpr h.2.1)) (by rw [card_pair hne,hpc])).symm
      have heq : s.val x.val = γ := by
        by_contra h'
        apply h.2.2
        rw [hp',hl]
        refine insert_subset hsv (singleton_subset_iff.mpr ?_)
        rw [hT] at hx
        simp only [mem_insert,mem_singleton] at hx ⊢
        exact hx.imp_right fun h => h.resolve_right h'
      have hu : u ∈ E := mem_filter.mpr ⟨mem_univ _,(hc x).symm.trans heq⟩
      let z := (Z).symm ⟨u,hu⟩
      have hcz : ∀ j : Y, s.val j.val = z.val j := hc
      have hqp : q = p := by rw [hp',heq]
      rw [restricted_action σ τ hn w f g' hf' hpc hcz h.1 (.inl h.2.2),
        if_pos hqp,hqp,leafDelta,dif_pos hu]
      exact (add_sub_cancel _ _).symm
    · have hh : s.val v ∉ p ∨ s.val x.val ∉ p ∨ p ⊆ L v := by tauto
      rw [ordinary_action σ τ hn w hw f g hf hpc hc hh]
      by_cases hqp : q = p
      · have hu : u ∉ E := by
          intro hu
          have heq := (hc x).trans (mem_filter.mp hu).2
          apply h
          rw [← hqp,heq,hl]
          simp [q,insert_subset_iff,hb.symm,hg.symm]
        rw [if_pos hqp,leafDelta,dif_neg hu,add_zero]
      · simp [hqp]
  rw [sum_congr rfl hpair,sum_add_distrib]
  simp only [sum_ite_eq,if_pos hq]
  rfl

include σ hn hT ha hb hg hl hw hf hf' in
theorem twoLeaf_pin_action (u : U) (hu : u ∈ E) :
    (∑ p ∈ T.powersetCard 2, A' p g' ((Z).symm ⟨u,hu⟩)) =
      (∑ p ∈ T.powersetCard 2, A p g u) + δ {α,γ} u + δ {β,γ} u := by
  obtain ⟨s,t,_,he,hs,_⟩ := twoColor_ext hn ha hb hg hl u (mem_filter.mp hu).2
  have he' := (mem_filter.mp (show s ∈ fiber π u by simp [he])).2
  have hc (j : Y) : s.val j.val = u.val j := by rw [← he']; rfl
  have hx : s.val x.val ∉ ({α,β} : Finset ℕ) := by
    rw [hc,(mem_filter.mp hu).2]
    simp [hb.symm,hg.symm]
  let z := (Z).symm ⟨u,hu⟩
  have hcz : ∀ j : Y, s.val j.val = z.val j := hc
  have heq := (restricted_action σ τ hn w f g' hf' (card_pair ha) hcz
    (by simp [hs]) (.inr hx)).symm.trans
    (ordinary_action σ τ hn w hw f g hf (card_pair ha) hc (.inr (.inl hx)))
  rw [Palette.TwoLeaf.sum_three hT ha hb hg,Palette.TwoLeaf.sum_three hT ha hb hg]
  change A' {α,β} g' z + _ + _ = _
  rw [heq]
  simp only [leafDelta,dif_pos hu]
  ring

end
end Endpoint.Multi
