import Endpoint.TwoLeafActive
import Endpoint.LeafEnergyOperator

/-! # Intertwining the two-color leaf projections -/

open Finset ColoringFiveQuarters Endpoint.Pinning Endpoint.Pinning.Cube
open Endpoint.Palette.LeafEnergy Endpoint.Palette.Isolated Endpoint.Palette.Separate
open scoped Classical

namespace Endpoint.Palette.TwoLeaf

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {L L' : V → Finset ℕ}
  {s : Finset V} {σ : V → ℕ} {T p : Finset ℕ} {e : V → Option ℕ}
  {v i : V} {a b c γ : ℕ} {d : Finset V}

local notation "H" => G.deleteIncidenceSet v
local notation "S" => {x // x ∈ pinned G L s σ}
local notation "Y" => {y // y ∈ pinned H L' (s.erase v) (Function.update σ v c)}
local notation "R" => Match G L L' s σ T e v c i γ

private lemma valid_of_active (hab : a ≠ b) (hpick : pick a b = a) {x : V → ℕ}
    (hd : Active G L s x a b d) : Valid L a b := by
  obtain ⟨j,hj⟩ := hd.ne
  obtain ⟨_,ha,hb⟩ := hd.2.2.1 j hj
  exact ⟨hab,hpick,mem_biUnion.mpr ⟨j,mem_univ _,ha⟩,mem_biUnion.mpr ⟨j,mem_univ _,hb⟩⟩

private lemma absent' (hab : a ≠ b) (hpick : pick a b = a)
    (f : S → ℝ) (x : S) (hd : ¬ Active G L s x.val a b d) : one {a,b} d f x = 0 := by
  by_cases h : Valid L a b
  · exact absent h f x hd
  have he : pairRows G L s σ {a,b} = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun k hk => h ?_
    have hm := (mem_filter.mp hk).2
    have hh := is_home (G := G) (L := L) (s := s) (σ := σ) k.1
    have hs : ({a,b} : Finset ℕ) ⊆ univ.biUnion L := by
      rw [← hm]
      exact insert_subset hh.2.2.1 (singleton_subset_iff.mpr hh.2.2.2)
    exact ⟨hab,hpick,hs (by simp),hs (by simp)⟩
  simp [one,proj,he]

private lemma swap_mem (a b c : ℕ) :
    Equiv.swap a b c ∈ ({a,b} : Finset ℕ) ↔ c ∈ ({a,b} : Finset ℕ) := by
  by_cases ha : c = a
  · simp [ha]
  by_cases hb : c = b
  · simp [hb]
  rw [Equiv.swap_apply_of_ne_of_ne ha hb]

private lemma transfer_match {x z : S} {y z' : Y}
    (hxy : R {a,b} x y) (hz : extKey s T z.val = extKey s T x.val)
    (hz' : extKey (s.erase v) T z'.val = extKey (s.erase v) T y.val)
    (he : ∀ j, j ≠ v → z.val j = z'.val j)
    {D : Finset V} (hs : ∀ j, z.val j = if j ∈ D then Equiv.swap a b (x.val j) else x.val j) :
    R {a,b} z z' := by
  have hm (j) : z.val j ∈ ({a,b} : Finset ℕ) ↔ x.val j ∈ ({a,b} : Finset ℕ) := by
    rw [hs]; split
    · exact swap_mem _ _ _
    · rfl
  refine ⟨hz.trans hxy.1,hz'.trans hxy.2.1,he,?_⟩
  simp only [Blocked,hm]
  exact hxy.2.2.2

private lemma nonempty_transfer (hv : e v = none) (hn : sectorNeighbors G s e v = {i})
    (hab : a ≠ b) (hpick : pick a b = a) (hp : ({a,b} : Finset ℕ) ⊆ T)
    (hnd : v ∉ d) (hd : d.Nonempty)
    (f : S → ℝ) (g : Y → ℝ) (hf : ∀ x y, R {a,b} x y → f x = g y)
    (x : S) (y : Y) (hxy : R {a,b} x y) :
    one {a,b} d f x + one {a,b} (insert v d) f x = one {a,b} d g y := by
  have ht := active_transfer hv hn hab hp hxy hnd hd
  by_cases h : Active H L' (s.erase v) y.val a b d
  · obtain ⟨y',hy',he',hg⟩ := present (valid_of_active hab hpick h) hp g y h
    rcases ht.mpr h with ha|ha
    · obtain ⟨z,hz,he,hz'⟩ := present (valid_of_active hab hpick ha) hp f x ha
      have hm : R {a,b} z y' := transfer_match hxy hz hy' (fun j hj => by
        rw [he, he', hxy.2.2.1 j hj]) he
      rw [hz',absent' hab hpick f x (Leaf.exclusive hnd hd ha),add_zero,hg,hf x y hxy,hf z y' hm]
    · obtain ⟨z,hz,he,hz'⟩ := present (valid_of_active hab hpick ha) hp f x ha
      have hm : R {a,b} z y' := transfer_match hxy hz hy' (fun j hj => by
        simp only [he,he',mem_insert,hj,false_or,hxy.2.2.1 j hj]) he
      rw [hz',absent' hab hpick f x (fun ha' => Leaf.exclusive hnd hd ha' ha),
        zero_add,hg,hf x y hxy,hf z y' hm]
  · have h₁ : ¬ Active G L s x.val a b d := fun h' => h (ht.mp (.inl h'))
    have h₂ : ¬ Active G L s x.val a b (insert v d) := fun h' => h (ht.mp (.inr h'))
    rw [absent' hab hpick f x h₁,absent' hab hpick f x h₂,absent' hab hpick g y h,add_zero]

local notation "W" => B G L s σ
local notation "W'" => B H L' (s.erase v) (Function.update σ v c)

private lemma projection_pair (hv : e v = none) (hn : sectorNeighbors G s e v = {i})
    (hab : a ≠ b) (hpick : pick a b = a) (hp : ({a,b} : Finset ℕ) ⊆ T)
    (d : Finset V) (f : S → ℝ) (g : Y → ℝ) (hf : ∀ x y, R {a,b} x y → f x = g y)
    (x : S) (y : Y) (hxy : R {a,b} x y) :
    proj (Walsh.rows W) ((pairRows G L s σ {a,b}).filter fun k => d ∈ Leaf.marks v k) f x =
      one {a,b} d g y := by
  by_cases hnd : v ∈ d
  · have he (k : Walsh.Mode W) : d ∉ Leaf.marks v k := by
      intro h
      obtain ⟨E,_,rfl⟩ := mem_image.mp h
      exact notMem_erase _ _ hnd
    rw [absent' hab hpick g y (fun h => notMem_erase _ _ (h.1 hnd))]
    simp [proj,he]
  rcases d.eq_empty_or_nonempty with rfl|hd
  · have he : ((pairRows G L s σ {a,b}).filter fun k => ∅ ∈ Leaf.marks v k) =
        ((pairRows G L s σ {a,b}).filter fun k => {v} ∈ Walsh.trees W k) := by
      refine filter_congr fun k _ => ?_
      rw [Leaf.mark_iff hnd]
      have hh : ∅ ∉ Walsh.trees W k := fun h => (active_mark h).ne.ne_empty rfl
      simp [hh]
    rw [he,absent' hab hpick g y (fun h => h.ne.ne_empty rfl)]
    change one {a,b} {v} f x = 0
    by_cases ha : Active G L s x.val a b {v}
    · obtain ⟨z,hz,he,hz'⟩ := present (valid_of_active hab hpick ha) hp f x ha
      have hm : R {a,b} z y := transfer_match hxy hz rfl (fun j hj => by
        simp only [he,mem_singleton,hj,if_false,hxy.2.2.1 j hj]) he
      rw [hz',hf z y hm,hf x y hxy,sub_self,zero_div]
    · exact absent' hab hpick f x ha
  rw [Leaf.proj_sum hnd hd]
  exact nonempty_transfer hv hn hab hpick hp hnd hd f g hf x y hxy

theorem project_one (hv : e v = none) (hn : sectorNeighbors G s e v = {i})
    (hp : p ∈ T.powersetCard 2) (d : Finset V) (f : S → ℝ) (g : Y → ℝ)
    (hf : ∀ x y, R p x y → f x = g y) (x : S) (y : Y) (hxy : R p x y) :
    proj (Walsh.rows W) ((pairRows G L s σ p).filter fun k => d ∈ Leaf.marks v k) f x =
      one p d g y := by
  obtain ⟨hp,h2⟩ := mem_powersetCard.mp hp
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp h2
  rcases pick_mem a b with h|h
  · exact projection_pair hv hn hab h hp d f g hf x y hxy
  · rw [pair_comm a b] at hp hf hxy ⊢
    exact projection_pair hv hn hab.symm ((pick_comm b a).trans h) hp d f g hf x y hxy

/-- For a fixed pair, transport an arbitrary multiplier on the reduced marks.
The matching relation selects the pinned child only on blocked orientations. -/
theorem transport (hv : e v = none) (hn : sectorNeighbors G s e v = {i})
    (hp : p ∈ T.powersetCard 2) (w : Finset (Finset V) → ℝ)
    (f : S → ℝ) (g : Y → ℝ) (hf : ∀ x y, R p x y → f x = g y)
    {x : S} {y : Y} (hxy : R p x y) :
    mix (Walsh.rows W) (pairRows G L s σ p) (Leaf.marks v) w f x =
      mix (Walsh.rows W') (pairRows H L' (s.erase v) (Function.update σ v c) p)
        (Walsh.trees W') w g y := by
  refine combine (pair_ortho p) (pair_ortho p)
    (fun k => (Walsh.trees_nonempty W k).image _) (Walsh.trees_nonempty W')
    ?_ w f g hf hxy
  intro d f' g' hf' x' y' hxy'
  exact project_one hv hn hp d f' g' hf' x' y' hxy'

end
end Endpoint.Palette.TwoLeaf
