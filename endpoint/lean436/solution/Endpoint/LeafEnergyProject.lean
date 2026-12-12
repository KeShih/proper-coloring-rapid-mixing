import Endpoint.Leaf
import Endpoint.DeletionEnergy

/-! # A tree projection after deletion of an isolated vertex or full leaf -/

open Finset ColoringFiveQuarters Endpoint.Pinning Endpoint.Pinning.Cube
open Endpoint.Palette.Isolated Endpoint.Palette.Separate
open scoped Classical

namespace Endpoint.Palette.LeafEnergy

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
  (s : Finset V) (σ : V → ℕ) (T : Finset ℕ) (e : V → Option ℕ) (v : V) (c : ℕ)

local notation "H" => G.deleteIncidenceSet v
local notation "S" => {x // x ∈ pinned G L s σ}
local notation "Y" => {y // y ∈ pinned H L (s.erase v) (Function.update σ v c)}

/-- Sector membership at both ends and agreement off the deleted site. -/
def Matches (x : S) (y : Y) : Prop :=
  extKey s T x.val = e ∧
  extKey (s.erase v) T y.val = Function.update e v (some c) ∧
  ∀ i, i ≠ v → x.val i = y.val i

variable {G L s σ T e v c}
  {x : ↥(pinned G L s σ)}
  {y : ↥(pinned (G.deleteIncidenceSet v) L (s.erase v) (Function.update σ v c))}
  {a b : ℕ} {p : Finset ℕ} {d : Finset V}

theorem active_child (hn : v ∉ d) (hxy : Matches G L s σ T e v c x y) :
    Active H L (s.erase v) y.val a b d ↔ Leaf.Reduced G L s v x.val a b d := by
  have hne (i : V) (hi : i ∈ d) : i ≠ v := fun h => hn (h ▸ hi)
  have he : (H).induce (↑d : Set V) = G.induce (↑d : Set V) :=
    G.induce_deleteIncidenceSet_of_notMem hn
  unfold Active Leaf.Reduced
  rw [he]
  constructor
  · rintro ⟨hs, ht, hl, ha⟩
    refine ⟨hs.trans (erase_subset _ _), ht, fun i hi => ?_, fun i hi j hj hij h => ?_⟩
    · rw [hxy.2.2 _ (hne _ hi)]
      exact hl i hi
    · rw [hxy.2.2 _ hj] at h
      exact ha i hi j (SimpleGraph.deleteIncidenceSet_adj.mpr ⟨hij, hne _ hi, hj⟩) h
  · rintro ⟨hs, ht, hl, ha⟩
    refine ⟨fun i hi => mem_erase.mpr ⟨hne _ hi, hs hi⟩, ht, fun i hi => ?_,
      fun i hi j hij h => ?_⟩
    · rw [← hxy.2.2 _ (hne _ hi)]
      exact hl i hi
    · obtain ⟨hij, _, hj⟩ := SimpleGraph.deleteIncidenceSet_adj.mp hij
      rw [← hxy.2.2 _ hj] at h
      exact ha i hi j hj hij h

omit [Fintype V] [DecidableEq V] in
private theorem apart (ha : sectorNeighbors G s e v = ∅) : Apart G s e v := by
  intro i hi hei hij
  have hm : i ∈ sectorNeighbors G s e v := mem_filter.mpr ⟨hi, hij, hei⟩
  rw [ha] at hm
  exact notMem_empty _ hm

private theorem on_isolated (ha : sectorNeighbors G s e v = ∅)
    (hx : extKey s T x.val = e) (hp : ({a,b} : Finset ℕ) ⊆ T)
    (hr : Leaf.Reduced G L s v x.val a b d) : Active G L s x.val a b d := by
  refine ⟨hr.1, hr.2.1, hr.2.2.1, fun i hi j hij hj => ?_⟩
  have hT : x.val i ∈ T := hp (by simpa using (hr.2.2.1 i hi).1)
  have he : e i = none := by rw [← congrFun hx i]; simp [extKey, hr.1 hi, hT]
  have hn : j ≠ v := by
    rintro rfl
    exact apart ha i (hr.1 hi) he hij.symm
  exact hr.2.2.2 i hi j hn hij hj

private theorem excludes_insert (ha : sectorNeighbors G s e v = ∅)
    (hx : extKey s T x.val = e) (hp : ({a,b} : Finset ℕ) ⊆ T)
    (hn : v ∉ d) (hd : d.Nonempty) : ¬ Active G L s x.val a b (insert v d) := by
  intro h
  have he := Isolated.single hx hp (apart ha) h (mem_insert_self _ _)
  obtain ⟨i, hi⟩ := hd
  have hi' : i ∈ insert v d := mem_insert_of_mem hi
  rw [he, mem_singleton] at hi'
  exact hn (hi' ▸ hi)

private theorem nonempty_transfer
    (hv : e v = none)
    (hc : sectorNeighbors G s e v = ∅ ∨ (T ⊆ residual G L s σ v ∧ Leaf.Thin G s e v))
    (hp : ({a,b} : Finset ℕ) ⊆ T) (hab : Valid L a b)
    (hn : v ∉ d) (hd : d.Nonempty)
    (f : S → ℝ) (g : Y → ℝ)
    (hfg : ∀ x y, Matches G L s σ T e v c x y → f x = g y)
    (hxy : Matches G L s σ T e v c x y) :
    one {a,b} d f x + one {a,b} (insert v d) f x = one {a,b} d g y := by
  by_cases hr : Leaf.Reduced G L s v x.val a b d
  · have h : ∃ z : S, extKey s T z.val = e ∧
        (∀ i, i ≠ v → z.val i = if i ∈ d then Equiv.swap a b (x.val i) else x.val i) ∧
        one {a,b} d f x + one {a,b} (insert v d) f x = (f x - f z) / 2 := by
      rcases hc with ha | ⟨hl, ha⟩
      · obtain ⟨z, hz, he, hf⟩ := present hab hp f x (on_isolated ha hxy.1 hp hr)
        refine ⟨z, hz.trans hxy.1, fun i _ => he i, ?_⟩
        rw [absent hab f x (excludes_insert ha hxy.1 hp hn hd), add_zero, hf]
      · exact Leaf.evaluate hxy.1 hv hl hp ha hn hd hab f hr
    obtain ⟨z, hz, he, hf⟩ := h
    obtain ⟨z', hz', he', hg⟩ := present hab hp g y ((active_child hn hxy).mpr hr)
    have hm : Matches G L s σ T e v c z z' := by
      refine ⟨hz, hz'.trans hxy.2.1, fun i hi => ?_⟩
      rw [he i hi, he', hxy.2.2 _ hi]
    rw [hf, hg, hfg _ _ hxy, hfg _ _ hm]
  · have h₁ : ¬ Active G L s x.val a b d := fun h =>
      hr ⟨h.1, h.2.1, h.2.2.1, fun i hi j _ => h.2.2.2 i hi j⟩
    have h₂ : ¬ Active G L s x.val a b (insert v d) := by
      rcases hc with ha | ⟨_, ha⟩
      · exact excludes_insert ha hxy.1 hp hn hd
      · exact fun h => hr (Leaf.reduce_insert hxy.1 hp ha hn hd h)
    rw [absent hab f x h₁, absent hab f x h₂, add_zero,
      absent hab g y (mt (active_child hn hxy).mp hr)]

private theorem projection_for_pair
    (hv : e v = none)
    (hc : sectorNeighbors G s e v = ∅ ∨ (T ⊆ residual G L s σ v ∧ Leaf.Thin G s e v))
    (hp : ({a,b} : Finset ℕ) ⊆ T) (hab : Valid L a b)
    (d : Finset V) (f : S → ℝ) (g : Y → ℝ)
    (hfg : ∀ x y, Matches G L s σ T e v c x y → f x = g y)
    (hxy : Matches G L s σ T e v c x y) :
    proj (Walsh.rows (B G L s σ))
      ((pairRows G L s σ {a,b}).filter fun k => d ∈ Leaf.marks v k) f x =
      one {a,b} d g y := by
  by_cases hn : v ∈ d
  · have he (k : Walsh.Mode (B G L s σ)) : d ∉ Leaf.marks v k := by
      intro h
      obtain ⟨D, _, rfl⟩ := mem_image.mp h
      exact notMem_erase _ _ hn
    rw [absent hab g y (fun h => notMem_erase _ _ (h.1 hn))]
    simp [proj, he]
  rcases d.eq_empty_or_nonempty with rfl | hd
  · have he : ((pairRows G L s σ {a,b}).filter fun k => ∅ ∈ Leaf.marks v k) =
        ((pairRows G L s σ {a,b}).filter fun k => {v} ∈ Walsh.trees (B G L s σ) k) := by
      refine filter_congr fun k _ => ?_
      rw [Leaf.mark_iff hn]
      have he' : ∅ ∉ Walsh.trees (B G L s σ) k :=
        fun h => (active_mark h).ne.ne_empty rfl
      simp [he']
    rw [he, absent hab g y (fun h => h.ne.ne_empty rfl)]
    change one {a,b} {v} f x = 0
    by_cases h : Active G L s x.val a b {v}
    · obtain ⟨z, hz, hez, hf⟩ := present hab hp f x h
      have hm : Matches G L s σ T e v c z y := by
        refine ⟨hz.trans hxy.1, hxy.2.1, fun i hi => ?_⟩
        rw [hez, if_neg (by simpa using hi : i ∉ ({v} : Finset V)), hxy.2.2 _ hi]
      rw [hf, hfg _ _ hxy, hfg _ _ hm, sub_self, zero_div]
    · exact absent hab f x h
  · rw [Leaf.proj_sum hn hd]
    exact nonempty_transfer hv hc hp hab hn hd f g hfg hxy

private theorem empty_rows
    (h : ¬ ∃ a b, Valid L a b ∧ p = {a,b}) :
    pairRows G L s σ p = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun k hk => ?_
  exact h ⟨_, _, is_home (G := G) (L := L) (s := s) (σ := σ) k.1, (mem_filter.mp hk).2.symm⟩

/-- After erasing the site in the parent's marked trees, projection onto
a specified tree agrees with the child projection at every matching pair. -/
theorem project_one (hv : e v = none)
    (hc : sectorNeighbors G s e v = ∅ ∨ (T ⊆ residual G L s σ v ∧ Leaf.Thin G s e v))
    (hp : p ⊆ T) (d : Finset V) (f : S → ℝ) (g : Y → ℝ)
    (hfg : ∀ x y, Matches G L s σ T e v c x y → f x = g y)
    {x : S} {y : Y} (hxy : Matches G L s σ T e v c x y) :
    proj (Walsh.rows (B G L s σ))
      ((pairRows G L s σ p).filter fun k => d ∈ Leaf.marks v k) f x =
      one p d g y := by
  by_cases h : ∃ a b, Valid L a b ∧ p = {a,b}
  · obtain ⟨a, b, hab, rfl⟩ := h
    exact projection_for_pair hv hc hp hab d f g hfg hxy
  · simp [one, proj, empty_rows h]

end

end Endpoint.Palette.LeafEnergy
