import Endpoint.MultiTwoLeafDef

/-! # Pair currents when a two-color leaf blocks an inversion -/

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

private theorem twoLeafActive (hn : M.OneNeighbor v x) (hab : a ≠ b)
    {s : X} {u : U'} (hc : ∀ i : Y, s.val i.val = u.val i)
    (hv : s.val v ∈ ({a,b} : Finset ℕ)) (d : Finset Y) :
    M.Active L s.val a b (includeSet v d) ↔ (N).Active K u.val a b d := by
  rw [active_pinList_iff _ _ _ _ hab, Multi.Active, Multi.Active, tree_delete]
  constructor
  · rintro ⟨ht, hcolor, he⟩
    refine ⟨⟨ht, ?_, ?_⟩, ?_⟩
    · intro i hi
      rw [← hc]
      exact hcolor _ ((mem_includeSet ..).mpr hi)
    · intro i hi j hij hj
      exact (mem_includeSet ..).mp (he _ ((mem_includeSet ..).mpr hi) _ hij
        (by rw [hc]; exact hj))
    · intro hx
      have ha := (hn.adj _).mpr rfl
      exact notMem_includeSet v d (he _ ((mem_includeSet ..).mpr hx) _ ha.symm
        (by simpa using hv))
  · rintro ⟨⟨ht,hcolor,he⟩,hx⟩
    refine ⟨ht,?_,?_⟩
    · intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
      change (s.val j.val = a ∨ s.val j.val = b) ∧ _
      rw [hc]
      exact hcolor _ hj
    · intro i hi j hij hj
      obtain ⟨k,hk,rfl⟩ := mem_map.mp hi
      by_cases hjv : j = v
      · subst j
        exact (hx ((show k = x from Subtype.ext ((hn.adj _).mp hij.symm)) ▸ hk)).elim
      let l : Y := ⟨j,hjv⟩
      exact (mem_includeSet v d l).mpr (he k hk l hij (by rw [← hc]; exact hj))

private theorem twoLeafMixPair (hn : M.OneNeighbor v x) (hab : a ≠ b)
    (hpick : Cube.pick a b = a) (w : Finset (Finset V) → ℝ)
    (f : X → ℝ) (g : U' → ℝ)
    (hf : ∀ s : X, ∀ u : U', (∀ i : Y, s.val i.val = u.val i) → f s = g u)
    {s : X} {u : U'} (hc : ∀ i : Y, s.val i.val = u.val i)
    (hv : s.val v ∈ ({a,b} : Finset ℕ))
    (hcase : ¬ ({a,b} : Finset ℕ) ⊆ L v ∨ s.val x.val ∉ ({a,b} : Finset ℕ)) :
    mix (M.rows L σ) (M.pairRows L σ {a,b}) (M.trees L σ) w f s =
      mix ((N).rows K τ) ((N).pairRows K τ {a,b})
        (fun k => ((N).trees K τ k).image (includeSet v)) w g u := by
  let R := fun s : X => fun u : U' => (∀ i : Y, s.val i.val = u.val i) ∧
    s.val v ∈ ({a,b} : Finset ℕ) ∧
    (¬ ({a,b} : Finset ℕ) ⊆ L v ∨ s.val x.val ∉ ({a,b} : Finset ℕ))
  refine transport_image_or_fixed σ τ (includeSet v) hab hpick R
    (includeSet_injective v) (fun _ _ h => twoLeafActive hn hab h.1 h.2.1)
    ?_ ?_ w f g (fun _ _ h => hf _ _ h.1) ⟨hc,hv,hcase⟩
  · intro t z h d hd
    by_cases hmem : v ∈ d
    · right
      have hout : t.val x.val ∉ ({a,b} : Finset ℕ) :=
        h.2.2.resolve_left (not_not.mpr (by
          simpa [insert_subset_iff] using (hd.2.1 _ hmem).2))
      have hpass : Passive M v L J {a,b} t.val z.val :=
        passive_isolated h.1 (fun i hi => by rw [(hn.adj i).mp hi]; exact hout)
      intro t' ht
      refine ⟨fun i => ?_, (flip_mem_pair ht v).mpr h.2.1,
        Or.inr (mt (flip_mem_pair ht x.val).mp hout)⟩
      rw [ht,hpass.active_center hd hmem, if_neg (by simpa using i.property)]
      exact h.1 i
    · exact Or.inl (includeSet_range hmem)
  · intro t z t' z' h d ht hz
    refine ⟨fun i => ?_, (flip_mem_pair ht v).mpr h.2.1,
      h.2.2.imp_right (fun he => mt (flip_mem_pair ht x.val).mp he)⟩
    simp only [ht,hz,mem_includeSet,h.1]

theorem twoLeafMix (hn : M.OneNeighbor v x) (hp : p.card = 2)
    (w : Finset (Finset V) → ℝ) (f : X → ℝ) (g : U' → ℝ)
    (hf : ∀ s : X, ∀ u : U', (∀ i : Y, s.val i.val = u.val i) → f s = g u)
    {s : X} {u : U'} (hc : ∀ i : Y, s.val i.val = u.val i)
    (hv : s.val v ∈ p) (hcase : ¬ p ⊆ L v ∨ s.val x.val ∉ p) :
    mix (M.rows L σ) (M.pairRows L σ p) (M.trees L σ) w f s =
      mix ((N).rows K τ) ((N).pairRows K τ p)
        (fun k => ((N).trees K τ k).image (includeSet v)) w g u := by
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hp
  rcases Cube.pick_mem a b with h₁ | h₂
  · exact twoLeafMixPair σ τ hn hab h₁ w f g hf hc hv hcase
  · rw [pair_comm a b] at hv hcase ⊢
    exact twoLeafMixPair σ τ hn hab.symm ((Cube.pick_comm b a).trans h₂) w f g hf hc hv hcase

end
end Endpoint.Multi
