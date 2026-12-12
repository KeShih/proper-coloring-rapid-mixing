import SpareOne.ConnLeaf

/-! # Lifting a tree flip across one deleted vertex -/

open Finset ColoringFiveQuarters Endpoint.Pinning

namespace SpareOne

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
  {G : SimpleGraph V} [DecidableRel G.Adj] {B : Finset V} {v i : V}
  {x y : V → C} {a b : C}

omit [Fintype V] [DecidableRel G.Adj] in
/-- Keeping the new vertex fixed preserves the original tree flip. -/
lemma tree_same (h : TreeFlip G B x y) (hv : v ∉ B) (c : C) :
    TreeFlip G (insert v B) (recolor x v c) (recolor y v c) := by
  have hd : changed (insert v B) (recolor x v c) (recolor y v c) = changed B x y := by
    ext j
    unfold changed
    rw [mem_filter, mem_filter, mem_insert]
    by_cases hj : j = v <;> simp [recolor, hj, hv]
  unfold TreeFlip
  rw [hd]
  refine ⟨h.1, fun j hj k hk => ?_⟩
  have hjv : j ≠ v := ne_of_mem_of_not_mem (mem_filter.mp hj).1 hv
  have hkv : k ≠ v := ne_of_mem_of_not_mem (mem_filter.mp hk).1 hv
  simpa [recolor, hjv, hkv] using h.2 j hj k hk

/-- If the new vertex has a unique neighbor on the changed tree, changing
its color in the opposite direction extends the flip by a leaf. -/
lemma tree_attach (h : TreeFlip G B x y) (hv : v ∉ B)
    (hi : i ∈ changed B x y) (ha : G.Adj v i)
    (hu : ∀ j ∈ changed B x y, G.Adj v j → j = i) (hx : x i = b) (hy : y i = a) :
    TreeFlip G (insert v B) (recolor x v a) (recolor y v b) := by
  have hab : a ≠ b := by
    rw [← hx, ← hy]
    exact (mem_filter.mp hi).2.symm
  have hd : changed (insert v B) (recolor x v a) (recolor y v b) =
      insert v (changed B x y) := by
    ext j
    unfold changed
    rw [mem_filter, mem_insert, mem_insert, mem_filter]
    by_cases hj : j = v <;> simp [recolor, hj, hab]
  have hp (j : V) (hj : j ∈ insert v (changed B x y)) :
      (recolor x v a j = a ∧ recolor y v b j = b) ∨
      (recolor x v a j = b ∧ recolor y v b j = a) := by
    rcases mem_insert.mp hj with rfl | hj
    · simp [recolor]
    · have hjv : j ≠ v := ne_of_mem_of_not_mem (mem_filter.mp hj).1 hv
      simpa [recolor, hjv, hx, hy] using (h.2 i hi j hj).symm
  unfold TreeFlip
  rw [hd]
  have hv' : v ∉ changed B x y := fun hmem => hv (mem_filter.mp hmem).1
  refine ⟨tree_insert_leaf h.1 hv' hi ha hu, fun j hj k hk => ?_⟩
  rcases hp j hj with ⟨hjx, hjy⟩ | ⟨hjx, hjy⟩
  · rw [hjx, hjy]
    exact hp k hk
  · rw [hjx, hjy]
    exact (hp k hk).symm

end SpareOne
