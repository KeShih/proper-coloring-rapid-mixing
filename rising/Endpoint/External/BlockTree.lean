import Endpoint.OrderProjection
import Endpoint.Tree

/-! # The tree inequality on residual instances

Fix a block `S` and a proper exterior `x`. A pin `(s', σ')` of the
residual instance `(Order.inside G S, Order.lists G L S x)` is the pin
`(s'.map val, paste S x σ')` of the original instance: pasting is a
bijection of the pinned spaces, it maps oriented tree inversions to
oriented tree inversions (the changed sets correspond, and the induced
trees are isomorphic), and it preserves the residual lists, the live
degrees and hence the spares. So the tree inequality `TreeBound` passes
from the original instance to every residual instance.
-/

open Finset ColoringFiveQuarters Endpoint.Pinning

namespace Endpoint.External

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
  {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset C}

section TreeAux

/-- Uniform averages are invariant under injective relabelling. -/
private lemma tree_finE_image {α β : Type*} [DecidableEq β] (T : Finset α) {g : α → β}
    (hg : Function.Injective g) (h : β → ℝ) : finE (T.image g) h = finE T (h ∘ g) := by
  unfold finE
  rw [sum_image hg.injOn, card_image_of_injective _ hg]
  rfl

private lemma tree_finVar_image {α β : Type*} [DecidableEq β] (T : Finset α) {g : α → β}
    (hg : Function.Injective g) (h : β → ℝ) : finVar (T.image g) h = finVar T (h ∘ g) := by
  unfold finVar finNormSq finInner
  rw [tree_finE_image T hg, tree_finE_image T hg]
  rfl

omit [Fintype V] [DecidableEq V] [DecidableEq C] [DecidableRel G.Adj] in
private lemma tree_mem_map {S : Finset V} {t : Finset ↥S} {v : V} :
    v ∈ t.map (Function.Embedding.subtype (· ∈ S)) ↔ ∃ h : v ∈ S, (⟨v, h⟩ : ↥S) ∈ t := by
  constructor
  · intro hv
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hv
    exact ⟨a.property, ha⟩
  · rintro ⟨h, hv⟩
    exact mem_map_of_mem _ hv

/-- The induced graph on a lifted subset of a block is the induced graph of
the block's induced graph. -/
private def tree_iso (G : SimpleGraph V) (S : Finset V) (t : Finset ↥S) :
    G.induce (↑(t.map (Function.Embedding.subtype (· ∈ S))) : Set V) ≃g
      (Order.inside G S).induce (↑t : Set ↥S) where
  toFun v := ⟨⟨v.val, (tree_mem_map.mp v.property).fst⟩, (tree_mem_map.mp v.property).snd⟩
  invFun a := ⟨a.val.val, mem_map_of_mem _ a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

variable (S : Finset V) (x : V → C)

omit [Fintype V] [DecidableEq C] in
private lemma tree_paste_mk (y : ↥S → C) {v : V} (h : v ∈ S) :
    Order.paste S x y v = y ⟨v, h⟩ := by
  simp [Order.paste, h]

private lemma tree_pinned (hx : x ∈ Ω G L) (s' : Finset ↥S) (σ' : ↥S → C) :
    pinned G L (s'.map (Function.Embedding.subtype (· ∈ S))) (Order.paste S x σ') =
      (pinned (Order.inside G S) (Order.lists G L S x) s' σ').image (Order.paste S x) := by
  ext z
  rw [mem_image]
  constructor
  · intro hz
    obtain ⟨hzΩ, hze⟩ := mem_filter.mp hz
    have hzS : z ∈ pinned G L S x := by
      refine mem_filter.mpr ⟨hzΩ, fun v hv => ?_⟩
      have hvs : v ∉ s'.map (Function.Embedding.subtype (· ∈ S)) :=
        fun h => hv (tree_mem_map.mp h).fst
      rw [hze v hvs, Order.paste_out _ _ _ hv]
    rw [Order.pinned_eq G L S x hx] at hzS
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hzS
    refine ⟨y, mem_filter.mpr ⟨hy, fun i hi => ?_⟩, rfl⟩
    have hvs : i.val ∉ s'.map (Function.Embedding.subtype (· ∈ S)) :=
      fun h => hi (tree_mem_map.mp h).snd
    have := hze i hvs
    rwa [Order.paste_in, Order.paste_in] at this
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨hyΩ, hye⟩ := mem_filter.mp hy
    refine mem_filter.mpr ⟨(mem_filter.mp (Order.paste_mem G L S x hx hyΩ)).1, fun v hv => ?_⟩
    by_cases hS : v ∈ S
    · rw [tree_paste_mk S x y hS, tree_paste_mk S x σ' hS]
      exact hye _ fun h => hv (tree_mem_map.mpr ⟨hS, h⟩)
    · rw [Order.paste_out _ _ _ hS, Order.paste_out _ _ _ hS]

omit [Fintype V] [DecidableRel G.Adj] in
private lemma tree_changed (s' : Finset ↥S) (y z : ↥S → C) :
    changed (s'.map (Function.Embedding.subtype (· ∈ S))) (Order.paste S x y)
        (Order.paste S x z) =
      (changed s' y z).map (Function.Embedding.subtype (· ∈ S)) := by
  ext v
  simp only [changed, mem_filter, tree_mem_map]
  constructor
  · rintro ⟨⟨h, hv⟩, hne⟩
    rw [tree_paste_mk S x y h, tree_paste_mk S x z h] at hne
    exact ⟨h, hv, hne⟩
  · rintro ⟨h, hv, hne⟩
    rw [tree_paste_mk S x y h, tree_paste_mk S x z h]
    exact ⟨⟨h, hv⟩, hne⟩

omit [Fintype V] [DecidableRel G.Adj] in
private lemma tree_treeFlip (s' : Finset ↥S) (y z : ↥S → C) :
    TreeFlip G (s'.map (Function.Embedding.subtype (· ∈ S))) (Order.paste S x y)
        (Order.paste S x z) ↔ TreeFlip (Order.inside G S) s' y z := by
  unfold TreeFlip
  rw [tree_changed]
  refine and_congr (tree_iso G S _).isTree_iff ⟨fun h i hi j hj => ?_, fun h i hi j hj => ?_⟩
  · have := h i (mem_map_of_mem _ hi) j (mem_map_of_mem _ hj)
    simpa only [Function.Embedding.coe_subtype, Order.paste_in] using this
  · obtain ⟨hiS, hi'⟩ := tree_mem_map.mp hi
    obtain ⟨hjS, hj'⟩ := tree_mem_map.mp hj
    rw [tree_paste_mk S x y hiS, tree_paste_mk S x z hiS, tree_paste_mk S x y hjS,
      tree_paste_mk S x z hjS]
    exact h _ hi' _ hj'

private lemma tree_inversions (hx : x ∈ Ω G L) (s' : Finset ↥S) (σ' : ↥S → C) :
    inversions G L (s'.map (Function.Embedding.subtype (· ∈ S))) (Order.paste S x σ') =
      (inversions (Order.inside G S) (Order.lists G L S x) s' σ').image
        (Prod.map (Order.paste S x) (Order.paste S x)) := by
  ext e
  rw [mem_image, mem_inversions, tree_pinned S x hx]
  constructor
  · rintro ⟨⟨h1, h2⟩, hf⟩
    obtain ⟨y, hy, he1⟩ := mem_image.mp h1
    obtain ⟨z, hz, he2⟩ := mem_image.mp h2
    refine ⟨(y, z), mem_inversions.mpr ⟨⟨hy, hz⟩, ?_⟩, ?_⟩
    · rw [← tree_treeFlip S x, he1, he2]
      exact hf
    · exact Prod.ext he1 he2
  · rintro ⟨⟨y, z⟩, he, rfl⟩
    obtain ⟨⟨hy, hz⟩, hf⟩ := mem_inversions.mp he
    exact ⟨⟨mem_image_of_mem _ hy, mem_image_of_mem _ hz⟩, (tree_treeFlip S x s' y z).mpr hf⟩

private lemma tree_residual (s' : Finset ↥S) (σ' : ↥S → C) (a : ↥S) :
    residual G L (s'.map (Function.Embedding.subtype (· ∈ S))) (Order.paste S x σ') a =
      residual (Order.inside G S) (Order.lists G L S x) s' σ' a := by
  ext c
  simp only [Endpoint.Pinning.residual, Order.lists, mem_sdiff, mem_filter, mem_image,
    SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj]
  constructor
  · rintro ⟨hc, hn⟩
    refine ⟨⟨hc, fun j hj hadj he => hn ⟨j, ⟨hadj, fun h => hj (tree_mem_map.mp h).fst⟩, ?_⟩⟩, ?_⟩
    · rw [Order.paste_out _ _ _ hj]
      exact he
    · rintro ⟨b, ⟨hadj, hb⟩, he⟩
      refine hn ⟨b.val, ⟨hadj, fun h => hb (tree_mem_map.mp h).snd⟩, ?_⟩
      rw [Order.paste_in]
      exact he
  · rintro ⟨⟨hc, hx'⟩, hn⟩
    refine ⟨hc, ?_⟩
    rintro ⟨j, ⟨hadj, hj⟩, he⟩
    by_cases hS : j ∈ S
    · rw [tree_paste_mk S x σ' hS] at he
      exact hn ⟨⟨j, hS⟩, ⟨hadj, fun h => hj (tree_mem_map.mpr ⟨hS, h⟩)⟩, he⟩
    · rw [Order.paste_out _ _ _ hS] at he
      exact hx' j hS hadj he

omit [Fintype V] [DecidableEq V] [DecidableEq C] in
private lemma tree_liveDeg (s' : Finset ↥S) (a : ↥S) :
    liveDeg G (s'.map (Function.Embedding.subtype (· ∈ S))) a =
      liveDeg (Order.inside G S) s' a := by
  unfold liveDeg
  rw [← card_map (Function.Embedding.subtype (· ∈ S))]
  congr 1
  ext v
  simp only [mem_filter, tree_mem_map]
  constructor
  · rintro ⟨⟨h, hv⟩, hadj⟩
    exact ⟨h, hv, hadj⟩
  · rintro ⟨h, hv, hadj⟩
    exact ⟨⟨h, hv⟩, hadj⟩

private lemma tree_spare (s' : Finset ↥S) (σ' : ↥S → C) (a : ↥S) :
    spare G L (s'.map (Function.Embedding.subtype (· ∈ S))) (Order.paste S x σ') a =
      spare (Order.inside G S) (Order.lists G L S x) s' σ' a := by
  unfold spare
  rw [tree_residual, tree_liveDeg]

private lemma tree_spare_sum (s' : Finset ↥S) (σ' y z : ↥S → C) :
    ∑ i ∈ changed (s'.map (Function.Embedding.subtype (· ∈ S))) (Order.paste S x y)
        (Order.paste S x z),
        spare G L (s'.map (Function.Embedding.subtype (· ∈ S))) (Order.paste S x σ') i =
      ∑ i ∈ changed s' y z, spare (Order.inside G S) (Order.lists G L S x) s' σ' i := by
  rw [tree_changed, sum_map]
  exact sum_congr rfl fun a _ => tree_spare S x s' σ' a

end TreeAux

/-- The tree inequality is hereditary: it holds on the residual instance of
any set of sites at any proper exterior. -/
theorem treeBound_inside (hT : TreeBound G L) (S : Finset V) {x : V → C}
    (hx : x ∈ Ω G L) : TreeBound (Order.inside G S) (Order.lists G L S x) := by
  intro s' σ' hσ' f'
  have hσ : Order.paste S x σ' ∈ Ω G L := (mem_filter.mp (Order.paste_mem G L S x hx hσ')).1
  have hP := Order.paste_injective S x
  have hf : (fun z : V → C => f' (fun i : ↥S => z i)) ∘ Order.paste S x = f' := by
    funext y
    simp only [Function.comp_apply, Order.paste_in]
  have h := hT (s'.map (Function.Embedding.subtype (· ∈ S))) (Order.paste S x σ') hσ
    (fun z => f' (fun i : ↥S => z i))
  rw [tree_pinned S x hx, tree_finVar_image _ hP, card_image_of_injective _ hP,
    tree_inversions S x hx, sum_image (hP.prodMap hP).injOn] at h
  rw [hf] at h
  refine h.trans_eq (congrArg (· / _) (sum_congr rfl fun e _ => ?_))
  simp only [Prod.map_fst, Prod.map_snd, Order.paste_in, tree_spare_sum]
  rfl

end Endpoint.External
