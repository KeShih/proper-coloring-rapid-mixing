import SpareOne.ConnAttach
import SpareOne.ConnConflict

/-! # Connectivity of tree flips with one spare color

We retain the ambient vertex type throughout the induction. Coordinates
on deleted vertices may be arbitrary, so functions on a partial problem
must agree on assignments with identical live and pinned coordinates.
-/

open Finset ColoringFiveQuarters Endpoint.Pinning

namespace SpareOne

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
  {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset C}
  {B F : Finset V} {σ x y : V → C} {v : V}

/-- Partial colorings on live sites B and fixed sites F. -/
private def Legal (G : SimpleGraph V) (L : V → Finset C) (F : Finset V)
    (σ : V → C) (B : Finset V) (x : V → C) : Prop :=
  (∀ i ∈ B ∪ F, x i ∈ L i) ∧
  (∀ i ∈ B ∪ F, ∀ j ∈ B ∪ F, G.Adj i j → x i ≠ x j) ∧
  ∀ i ∈ F, x i = σ i

omit [Fintype V] [DecidableEq C] [DecidableRel G.Adj] in
private lemma Legal.drop (hx : Legal G L F σ (insert v B) x) :
    Legal G L F σ B x := by
  have sub : B ∪ F ⊆ insert v B ∪ F := by
    rw [insert_union]
    exact subset_insert _ _
  exact ⟨fun i hi => hx.1 i (sub hi),
    fun i hi j hj => hx.2.1 i (sub hi) j (sub hj), hx.2.2⟩

omit [Fintype V] [DecidableEq C] [DecidableRel G.Adj] in
private lemma Legal.extend {a : C} (hx : Legal G L F σ B x)
    (hv : v ∉ B ∪ F) (ha : FreeAt G L (B ∪ F) x v a) :
    Legal G L F σ (insert v B) (recolor x v a) := by
  have eq (i : V) (hi : i ∈ B ∪ F) : recolor x v a i = x i := by
    simp [recolor, ne_of_mem_of_not_mem hi hv]
  have self : recolor x v a v = a := by simp [recolor]
  unfold Legal
  rw [insert_union]
  refine ⟨?_, ?_, fun i hi => (eq i (mem_union_right _ hi)).trans (hx.2.2 i hi)⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · rw [self]; exact ha.1
    · rw [eq i hi]; exact hx.1 i hi
  · intro i hi j hj hij
    rcases mem_insert.mp hi with rfl | hii <;> rcases mem_insert.mp hj with rfl | hj
    · exact (hij.ne rfl).elim
    · rw [self, eq j hj]; exact (ha.2 j hj hij).symm
    · rw [eq i hii, self]; exact ha.2 i hii hij.symm
    · rw [eq i hii, eq j hj]; exact hx.2.1 i hii j hj hij

/-- A residual flip can be lifted, allowing the restored site's color to
be chosen freely at either end. -/
private lemma lift_flip (hL : G.degree v + 1 ≤ (L v).card)
    (hv : v ∉ B) (hx : Legal G L F σ B x) (hy : Legal G L F σ B y)
    (h : TreeFlip G B x y) :
    ∃ a b, FreeAt G L (B ∪ F) x v a ∧ FreeAt G L (B ∪ F) y v b ∧
      TreeFlip G (insert v B) (recolor x v a) (recolor y v b) := by
  by_cases hc : ∃ c, FreeAt G L (B ∪ F) x v c ∧ FreeAt G L (B ∪ F) y v c
  · obtain ⟨c, ha, hb⟩ := hc
    exact ⟨c, c, ha, hb, tree_same h hv c⟩
  · push Not at hc
    obtain ⟨a, ha⟩ := exists_freeAt hL (B ∪ F) x
    have he (i : V) (hi : i ∈ B ∪ F) (hn : i ∉ B) : x i = y i := by
      have hf := (mem_union.mp hi).resolve_left hn
      exact (hx.2.2 i hf).trans (hy.2.2 i hf).symm
    obtain ⟨i, hi, adj, hu, hiy, hb⟩ := flip_conflict hL subset_union_left he h ha hc
    exact ⟨a, x i, ha, hb, tree_attach h hv hi adj hu rfl hiy⟩

omit [Fintype V] [DecidableRel G.Adj] in
private lemma singleton_step (G : SimpleGraph V) (v : V)
    (he : ∀ i ∈ B, x i = y i) :
    (∀ i ∈ insert v B, x i = y i) ∨ TreeFlip G (insert v B) x y := by
  by_cases hv : x v = y v
  · left
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact hv
    · exact he i hi
  · right
    have hd : changed (insert v B) x y = {v} := by
      ext i
      rw [changed, mem_filter, mem_insert, mem_singleton]
      exact ⟨fun hi => hi.1.resolve_right fun h => hi.2 (he i h),
        fun e => ⟨Or.inl e, e.symm ▸ hv⟩⟩
    unfold TreeFlip
    rw [hd]
    constructor
    · rw [coe_singleton]
      exact SimpleGraph.IsTree.of_subsingleton
    · simp

private theorem constant_partial (hL : ∀ i, G.degree i + 1 ≤ (L i).card)
    (F : Finset V) (σ : V → C) (B : Finset V) (hd : Disjoint B F)
    (f : (V → C) → ℝ)
    (hf : ∀ x y, Legal G L F σ B x → Legal G L F σ B y →
      ((∀ i ∈ B, x i = y i) ∨ TreeFlip G B x y) → f x = f y)
    (hx : Legal G L F σ B x) (hy : Legal G L F σ B y) : f x = f y := by
  induction B using Finset.induction_on generalizing f x y with
  | empty => exact hf x y hx hy (Or.inl (by simp))
  | @insert v B hv ih =>
    obtain ⟨hvF, hd'⟩ := disjoint_insert_left.mp hd
    have hn : v ∉ B ∪ F := by simp [hv, hvF]
    choose c hc using exists_freeAt (hL v) (B ∪ F)
    let lift := fun x => recolor x v (c x)
    have hl {x} (hx : Legal G L F σ B x) : Legal G L F σ (insert v B) (lift x) :=
      hx.extend hn (hc x)
    have eq (x) (i) (hi : i ∈ B) : lift x i = x i := by
      simp [lift, recolor, ne_of_mem_of_not_mem hi hv]
    have same {x y} (hx : Legal G L F σ (insert v B) x)
        (hy : Legal G L F σ (insert v B) y) (he : ∀ i ∈ B, x i = y i) :
        f x = f y := hf x y hx hy (singleton_step G v he)
    refine (same hx (hl hx.drop) (fun i hi => (eq x i hi).symm)).trans
      (Eq.trans (b := f (lift y)) ?_ (same (hl hy.drop) hy (eq y)))
    refine ih hd' (fun z => f (lift z)) ?_ hx.drop hy.drop
    intro u w hu hw h
    rcases h with he | hflip
    · exact same (hl hu) (hl hw) fun i hi => by rw [eq u i hi, eq w i hi, he i hi]
    · obtain ⟨a, b, ha, hb, hab⟩ := lift_flip (hL v) hv hu hw hflip
      have hu' := hu.extend hn ha
      have hw' := hw.extend hn hb
      refine (same (hl hu) hu' ?_).trans ((hf _ _ hu' hw' (Or.inr hab)).trans
        (same hw' (hl hw) ?_))
      · intro i hi
        rw [eq u i hi]
        simp [recolor, ne_of_mem_of_not_mem hi hv]
      · intro i hi
        rw [eq w i hi]
        simp [recolor, ne_of_mem_of_not_mem hi hv]

/-- Tree-flip invariance forces constancy in every pinned fiber with one spare color. -/
theorem constant_on_pinned {s : Finset V} (hL : ∀ i, G.degree i + 1 ≤ (L i).card)
    (f : (V → C) → ℝ)
    (hf : ∀ e ∈ inversions G L s σ, f e.1 = f e.2)
    (hx : x ∈ pinned G L s σ) (hy : y ∈ pinned G L s σ) : f x = f y := by
  have valid (x) : Legal G L sᶜ σ s x ↔ x ∈ pinned G L s σ := by
    rw [pinned, mem_filter, mem_Ω_iff]
    simp only [Legal, union_compl, mem_univ, forall_const, mem_compl, IsProper, and_assoc]
  refine constant_partial hL sᶜ σ s disjoint_compl_right f ?_
    ((valid x).mpr hx) ((valid y).mpr hy)
  intro u w hu hw h
  rcases h with he | hflip
  · apply congrArg f
    funext i
    by_cases hi : i ∈ s
    · exact he i hi
    · exact (hu.2.2 i (mem_compl.mpr hi)).trans (hw.2.2 i (mem_compl.mpr hi)).symm
  · exact hf (u,w) (mem_inversions.mpr ⟨⟨(valid u).mp hu, (valid w).mp hw⟩, hflip⟩)

/-- Tree-flip invariance forces constancy on the entire coloring space. -/
theorem constant_on_colorings (hL : ∀ i, G.degree i + 1 ≤ (L i).card)
    (f : (V → C) → ℝ)
    (hf : ∀ x ∈ Ω G L, ∀ y ∈ Ω G L, TreeFlip G univ x y → f x = f y)
    (hx : x ∈ Ω G L) (hy : y ∈ Ω G L) : f x = f y := by
  have toPin {z} (hz : z ∈ Ω G L) : z ∈ pinned G L univ x :=
    mem_filter.mpr ⟨hz, fun i hi => (hi (mem_univ i)).elim⟩
  apply constant_on_pinned hL f _ (toPin hx) (toPin hy)
  intro e he
  obtain ⟨⟨hu, hw⟩, hflip⟩ := mem_inversions.mp he
  exact hf _ (mem_filter.mp hu).1 _ (mem_filter.mp hw).1 hflip

end SpareOne
