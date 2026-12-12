import Endpoint.DoubleProject

/-! # Pair projections in the joined sector -/

open Finset ColoringFiveQuarters Endpoint.Pinning Endpoint.Forest
open Endpoint.Palette.LeafEnergy
open scoped Classical

namespace Endpoint.Multi

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {M : Multi V} (v : V)
  {x y : {i : V // i ≠ v}} (h : x ≠ y) (hxy : ¬ (M.delete v).support.Adj x y)
  (L : V → Finset ℕ)

local notation "Y" => {i : V // i ≠ v}
local notation "Z" => {i : Y // i ≠ y}
local notation "z" => (Subtype.mk x h : Z)
local notation "N" => (contract (delete M v) h hxy)
local notation "J" => (contractList h (L ∘ Subtype.val))
local notation "X" => {i // i ∈ Ω (support M) L}
local notation "U" => {i // i ∈ Ω (support N) J}

/-- The two endpoint labels are pulled back from the merged vertex, and
the center and the merged vertex both have colors in the chosen pair. -/
def joinedMatch (p : Finset ℕ) (s : X) (u : U) : Prop :=
  (∀ i : Y, s.val i.val = u.val (merge h i)) ∧ s.val v ∈ p ∧ u.val z ∈ p

lemma swap_mem_of_mem {a b c : ℕ} (hc : c ∈ ({a,b} : Finset ℕ)) :
    Equiv.swap a b c ∈ ({a,b} : Finset ℕ) := by
  rcases mem_insert.mp hc with rfl | h
  · simp
  rw [mem_singleton.mp h]
  simp

lemma joinedMatch_flip {a b : ℕ} {s s' : X} {u u' : U}
    (hr : joinedMatch v h hxy L {a,b} s u) (d : Finset Z)
    (hs : ∀ i, s'.val i = if i ∈ joined v h d then Equiv.swap a b (s.val i) else s.val i)
    (hu : ∀ j, u'.val j = if j ∈ d then Equiv.swap a b (u.val j) else u.val j) :
    joinedMatch v h hxy L {a,b} s' u' := by
  refine ⟨fun i => ?_, ?_, ?_⟩
  · rw [hs, hu]
    exact joined_recolor v h hr.1 d (Equiv.swap a b) i
  · rw [hs]
    split
    · exact swap_mem_of_mem hr.2.1
    · exact hr.2.1
  · rw [hu]
    split
    · exact swap_mem_of_mem hr.2.2
    · exact hr.2.2

variable (hn : M.TwoNeighbors v x y) (σ : V → ℕ) (τ : {i : {i : V // i ≠ v} // i ≠ y} → ℕ)

include hn in
private theorem joined_mix_pair {a b : ℕ} (hab : a ≠ b) (hpick : Cube.pick a b = a)
    (hL : ({a,b} : Finset ℕ) ⊆ L v)
    (w : Finset (Finset V) → ℝ) (f : X → ℝ) (g : U → ℝ)
    (hf : ∀ s u, joinedMatch v h hxy L {a,b} s u → f s = g u)
    {s : X} {u : U} (hr : joinedMatch v h hxy L {a,b} s u) :
    mix (M.rows L σ) (M.pairRows L σ {a,b}) (M.trees L σ) w f s =
      mix ((N).rows J τ) ((N).pairRows J τ {a,b})
        (fun k => ((N).trees J τ k).image (joined v h)) w g u := by
  refine transport_image σ τ (joined v h) hab hpick (joinedMatch v h hxy L {a,b})
    (joined_injective v h) ?_ ?_ ?_ w f g hf hr
  · intro s' u' hr' d
    exact active_joined_iff v h hn hxy hr'.1 (by simpa using hr'.2.1)
      (by simpa using hr'.2.2) ⟨hL (by simp), hL (by simp)⟩ d
  · intro s' u' hr' d hd
    exact ⟨_, joined_image_active v h hn hr'.1 (by simpa using hr'.2.1)
      (by simpa using hr'.2.2) hd⟩
  · intro s' u' s'' u'' hr' d hs hu
    exact joinedMatch_flip v h hxy L hr' d hs hu

include hn in
/-- Every multiplier of the marked-component family intertwines with its
counterpart on the contracted coloring space. -/
theorem joined_mix {p : Finset ℕ} (hp : p.card = 2) (hL : p ⊆ L v)
    (w : Finset (Finset V) → ℝ) (f : X → ℝ) (g : U → ℝ)
    (hf : ∀ s u, joinedMatch v h hxy L p s u → f s = g u)
    {s : X} {u : U} (hr : joinedMatch v h hxy L p s u) :
    mix (M.rows L σ) (M.pairRows L σ p) (M.trees L σ) w f s =
      mix ((N).rows J τ) ((N).pairRows J τ p)
        (fun k => ((N).trees J τ k).image (joined v h)) w g u := by
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hp
  rcases Cube.pick_mem a b with h₁ | h₂
  · exact joined_mix_pair v h hxy L hn σ τ hab h₁ hL w f g hf hr
  · rw [pair_comm a b] at hL hf hr ⊢
    exact joined_mix_pair v h hxy L hn σ τ hab.symm ((Cube.pick_comm b a).trans h₂) hL w f g hf hr

end

end Endpoint.Multi
