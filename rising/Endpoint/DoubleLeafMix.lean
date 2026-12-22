import Endpoint.DoubleLeaf

/-! # Multipliers in a pair containing exactly one of the two neighbors -/

open Finset ColoringFiveQuarters Endpoint.Pinning Endpoint.Palette.LeafEnergy
open scoped Classical

namespace Endpoint.Multi

variable {V : Type*} [DecidableEq V] {M : Multi V} {v : V} {x y : {i : V // i ≠ v}}
  {s s' : V → ℕ} {u u' : {i : V // i ≠ v} → ℕ} {p : Finset ℕ}
  {a b : ℕ}

local notation "Y" => {i : V // i ≠ v}

lemma LeafMatch.flip (hr : LeafMatch M v x {a,b} s u) (d : Finset Y)
    (hs : ∀ i, s' i = if i ∈ leafSet v x d then Equiv.swap a b (s i) else s i)
    (hu : ∀ j, u' j = if j ∈ d then Equiv.swap a b (u j) else u j) :
    LeafMatch M v x {a,b} s' u' := by
  refine ⟨fun i => ?_, (flip_mem_pair hs v).mpr hr.center, fun i => ?_, hr.single⟩
  · simp only [hs, hu, mem_leafSet, hr.color]
  · rw [flip_mem_pair hs]
    exact hr.unique i

variable [Fintype V]

theorem TwoNeighbors.spare_leaf (hn : M.TwoNeighbors v x y)
    {L : V → Finset ℕ} (hv : M.spare L v = 1)
    {d : Finset Y} (hy : y ∉ d) :
    ∑ i ∈ leafSet v x d, M.spare L i =
      ∑ i ∈ d, (M.delete v).spare (fun j => L j.val) i := by
  rw [leafSet]
  split
  · rename_i hx
    rw [sum_insert (notMem_includeSet _ _), hn.spare, hv, if_pos hx, if_neg hy]
    ring
  · rename_i hx
    rw [hn.spare, if_neg hx, if_neg hy]
    ring

variable (M v x) (L : V → Finset ℕ) (σ : V → ℕ) (τ : {i : V // i ≠ v} → ℕ)

local notation "X" => {i // i ∈ Ω (support M) L}
local notation "J" => (L ∘ Subtype.val)
local notation "U" => {i // i ∈ Ω (support (delete M v)) J}

private theorem leaf_mix_pair (hab : a ≠ b) (hpick : Cube.pick a b = a)
    (hL : ({a,b} : Finset ℕ) ⊆ L v) (w : Finset (Finset V) → ℝ)
    (f : X → ℝ) (g : U → ℝ)
    (hf : ∀ i : X, ∀ j : U, LeafMatch M v x {a,b} i.val j.val → f i = g j)
    {i : X} {j : U} (hr : LeafMatch M v x {a,b} i.val j.val) :
    mix (M.rows L σ) (M.pairRows L σ {a,b}) (M.trees L σ) w f i =
      mix ((M.delete v).rows J τ) ((M.delete v).pairRows J τ {a,b})
        (fun k => ((M.delete v).trees J τ k).image (leafSet v x)) w g j := by
  refine transport_image σ τ (leafSet v x) hab hpick
    (fun i : X => fun j : U => LeafMatch M v x {a,b} i.val j.val)
    (leafSet_injective x) (fun _ _ h => h.active_iff hL) ?_ ?_ w f g hf hr
  · exact fun _ _ h _ hd => h.active_range hd
  · exact fun _ _ _ _ h d hs hu => h.flip d hs hu

/-- The contribution of the pair equals that on the deletion graph after
adding the center to the mark of its sole neighbor in this pair. -/
theorem leaf_mix (hp : p.card = 2) (hL : p ⊆ L v) (w : Finset (Finset V) → ℝ)
    (f : X → ℝ) (g : U → ℝ)
    (hf : ∀ i : X, ∀ j : U, LeafMatch M v x p i.val j.val → f i = g j)
    {i : X} {j : U} (hr : LeafMatch M v x p i.val j.val) :
    mix (M.rows L σ) (M.pairRows L σ p) (M.trees L σ) w f i =
      mix ((M.delete v).rows J τ) ((M.delete v).pairRows J τ p)
        (fun k => ((M.delete v).trees J τ k).image (leafSet v x)) w g j := by
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hp
  rcases Cube.pick_mem a b with h₁ | h₂
  · exact leaf_mix_pair M v x L σ τ hab h₁ hL w f g hf hr
  · rw [pair_comm a b] at hL hf hr ⊢
    exact leaf_mix_pair M v x L σ τ hab.symm ((Cube.pick_comm b a).trans h₂) hL w f g hf hr

end Endpoint.Multi
