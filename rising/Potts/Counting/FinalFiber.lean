import Potts.Mixing.Defs
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

/-! # Factorization of the List Potts partition function over connected components

For a graph `H` on a finite type `W`, every edge lies inside one connected
component, so the weight of an assignment is the product of the weights of
its restrictions to the components, and the partition function is the
product of the component partition functions (`sum_pw_eq_prod_components`).
A component `c` is the instance `(c.supp, c.toSimpleGraph, compFactor γ c,
compList L c)`: it is connected (`compGraph_connected`), keeps all degrees
(`compGraph_degree`), and has at most `|E(H)|` edges (`compGraph_card_edges_le`);
there are at most `|W|` components (`card_components_le`).
-/

open Finset ColoringFiveQuarters

set_option linter.unusedSectionVars false

namespace Potts.Final

noncomputable section

variable {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]

instance instFintypeComponent (c : H.ConnectedComponent) : Fintype c :=
  inferInstanceAs (Fintype {v // v ∈ c.supp})

instance instDecidableEqComponent (c : H.ConnectedComponent) : DecidableEq c :=
  inferInstanceAs (DecidableEq {v // v ∈ c.supp})

instance instDecidableRelComponent (c : H.ConnectedComponent) :
    DecidableRel c.toSimpleGraph.Adj :=
  inferInstanceAs (DecidableRel (H.induce c.supp).Adj)

/-- Factors of a component: restriction of `γ`. -/
def compFactor (γ : Sym2 W → ℝ) (c : H.ConnectedComponent) : Sym2 c → ℝ :=
  fun e => γ (e.map Subtype.val)

/-- Lists of a component: restriction of `L`. -/
def compList (L : W → Finset ℕ) (c : H.ConnectedComponent) : c → Finset ℕ :=
  fun u => L u.1

/-- Every monochromatic edge of `H` is the image of a monochromatic edge of exactly
one component: `mono H x` is the union over components of the images. -/
theorem mono_eq_biUnion_components (x : W → ℕ) :
    mono H x = univ.biUnion (fun c : H.ConnectedComponent =>
      (mono c.toSimpleGraph (fun u : c => x u.1)).image (Sym2.map Subtype.val)) := by
  ext e
  simp only [mem_biUnion, mem_univ, true_and, mem_image]
  induction e using Sym2.ind with
  | _ u v =>
  constructor
  · intro he
    simp only [mono, mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      Sym2.lift_mk, decide_eq_true_eq] at he
    obtain ⟨hadj, hx⟩ := he
    refine ⟨H.connectedComponentMk u,
      s(⟨u, SimpleGraph.ConnectedComponent.connectedComponentMk_mem⟩,
        ⟨v, (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj).symm⟩), ?_, ?_⟩
    · simp only [mono, mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        Sym2.lift_mk, decide_eq_true_eq]
      exact ⟨hadj, hx⟩
    · rw [Sym2.map_mk]
  · rintro ⟨c, e', he', hmap⟩
    induction e' using Sym2.ind with
    | _ a b =>
    simp only [mono, mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      Sym2.lift_mk, decide_eq_true_eq] at he'
    rw [Sym2.map_mk] at hmap
    rw [← hmap]
    simp only [mono, mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      Sym2.lift_mk, decide_eq_true_eq]
    exact he'

/-- Images of the monochromatic edge sets of distinct components are disjoint. -/
theorem pairwiseDisjoint_comp_images (x : W → ℕ) :
    ((univ : Finset H.ConnectedComponent) : Set H.ConnectedComponent).PairwiseDisjoint
      (fun c : H.ConnectedComponent =>
        (mono c.toSimpleGraph (fun u : c => x u.1)).image (Sym2.map Subtype.val)) := by
  intro c _ c' _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro e he he'
  simp only [mem_image] at he he'
  obtain ⟨e1, -, rfl⟩ := he
  obtain ⟨e2, -, h2⟩ := he'
  apply hne
  induction e1 using Sym2.ind with
  | _ a b =>
  induction e2 using Sym2.ind with
  | _ a' b' =>
  rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at h2
  have ha : H.connectedComponentMk a.1 = c := a.2
  rcases h2 with ⟨h, -⟩ | ⟨-, h⟩
  · rw [← ha, ← h]
    exact a'.2
  · rw [← ha, ← h]
    exact b'.2

/-- Pointwise component factorization of the List Potts weight. -/
theorem pw_eq_prod_components (γ : Sym2 W → ℝ) (L : W → Finset ℕ) (x : W → ℕ) :
    pw H γ L x = ∏ c : H.ConnectedComponent,
      pw c.toSimpleGraph (compFactor γ c) (compList L c) (fun u : c => x u.1) := by
  simp only [pw, prod_mul_distrib]
  congr 1
  · by_cases hx : x ∈ Fintype.piFinset L
    · rw [if_pos hx, eq_comm]
      refine prod_eq_one fun c _ => ?_
      rw [if_pos]
      rw [Fintype.mem_piFinset] at hx ⊢
      intro u
      exact hx u.1
    · rw [if_neg hx, eq_comm]
      rw [Fintype.mem_piFinset, not_forall] at hx
      obtain ⟨v, hv⟩ := hx
      refine prod_eq_zero (mem_univ (H.connectedComponentMk v)) ?_
      rw [if_neg]
      rw [Fintype.mem_piFinset, not_forall]
      exact ⟨⟨v, SimpleGraph.ConnectedComponent.connectedComponentMk_mem⟩, hv⟩
  · rw [mono_eq_biUnion_components, prod_biUnion (pairwiseDisjoint_comp_images x)]
    refine prod_congr rfl fun c _ => ?_
    rw [prod_image fun e1 _ e2 _ h => Sym2.map.injective Subtype.val_injective h]
    rfl

/-- **Component factorization** of the List Potts partition function.
Proof: (i) pointwise, `pw H γ L x = ∏ c, pw c.toSimpleGraph (compFactor γ c)
(compList L c) (x ∘ val)`: `x ∈ piFinset L ↔ ∀ c, x ∘ val ∈ piFinset (compList L c)`,
and `mono H x` is the disjoint union over `c` of the images
`(mono c.toSimpleGraph (x ∘ val)).image (Sym2.map val)` (an edge `uv` of `H` has
`connectedComponentMk u = connectedComponentMk v` by `ConnectedComponent.eq` and
`Adj.reachable`); use `Finset.prod_biUnion` and `prod_image`
(`Sym2.map.injective Subtype.val_injective`).
(ii) `Finset.prod_univ_sum` turns the right side into a sum over families
`z : (c : _) → c.supp → ℕ` in `piFinset`, and `x ↦ (c ↦ x ∘ val)` is a bijection
`piFinset L ≃ piFinset (fun c => piFinset (compList L c))` with inverse
`z ↦ (v ↦ z (connectedComponentMk v) ⟨v, rfl⟩)` (`Finset.sum_nbij'`). (M) -/
theorem sum_pw_eq_prod_components (γ : Sym2 W → ℝ) (L : W → Finset ℕ) :
    ∑ x ∈ Fintype.piFinset L, pw H γ L x =
      ∏ c : H.ConnectedComponent,
        ∑ z ∈ Fintype.piFinset (compList L c),
          pw c.toSimpleGraph (compFactor γ c) (compList L c) z := by
  classical
  rw [prod_univ_sum]
  refine sum_nbij' (fun (x : W → ℕ) (c : H.ConnectedComponent) (u : c) => x u.1)
    (fun z v => z (H.connectedComponentMk v)
      ⟨v, SimpleGraph.ConnectedComponent.connectedComponentMk_mem⟩) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [Fintype.mem_piFinset] at hx ⊢
    intro c
    rw [Fintype.mem_piFinset]
    intro u
    exact hx u.1
  · intro z hz
    rw [Fintype.mem_piFinset] at hz ⊢
    intro v
    exact (Fintype.mem_piFinset.1 (hz (H.connectedComponentMk v))) ⟨v, _⟩
  · intro x _
    rfl
  · intro z _
    funext c u
    obtain ⟨u, hu⟩ := u
    have hc : H.connectedComponentMk u = c := hu
    subst hc
    rfl
  · intro x _
    exact pw_eq_prod_components γ L x

/-- Proof: `SimpleGraph.ConnectedComponent.connected_toSimpleGraph`. (S) -/
theorem compGraph_connected (c : H.ConnectedComponent) : c.toSimpleGraph.Connected :=
  c.connected_toSimpleGraph

/-- A component keeps every degree.
Proof: `neighborFinset u ↦ (neighborFinset u.1)` via `map (Embedding.subtype _)`:
every `H`-neighbour of `u.1` is in `c.supp` (`ConnectedComponent.connectedComponentMk_eq_of_adj`),
and `induce` keeps adjacency (`SimpleGraph.comap_adj`). (S) -/
theorem compGraph_degree (c : H.ConnectedComponent) (u : c) :
    c.toSimpleGraph.degree u = H.degree u.1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
    ← card_map (Function.Embedding.subtype _)]
  congr 1
  ext w
  simp only [mem_map, SimpleGraph.mem_neighborFinset, Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact hv
  · intro hw
    have hmem : w ∈ c.supp := (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).2
      ((SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hw).symm.trans
        ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).1 u.2))
    exact ⟨⟨w, hmem⟩, hw, rfl⟩

/-- Proof: `Finset.card_le_card_of_injOn (Sym2.map Subtype.val)` into `H.edgeFinset`
(`SimpleGraph.map_mem_edgeSet` / `induce` adjacency). (S) -/
theorem compGraph_card_edges_le (c : H.ConnectedComponent) :
    c.toSimpleGraph.edgeFinset.card ≤ H.edgeFinset.card := by
  refine card_le_card_of_injOn (Sym2.map Subtype.val) (by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have h := (SimpleGraph.mem_edgeSet _).1 (SimpleGraph.mem_edgeFinset.1 he)
      rw [Sym2.map_mk]
      exact SimpleGraph.mem_edgeFinset.2 h) (Sym2.map.injective Subtype.val_injective).injOn

/-- Proof: `Fintype.card_le_of_surjective H.connectedComponentMk`
(`ConnectedComponent.ind`). (S) -/
theorem card_components_le : Fintype.card H.ConnectedComponent ≤ Fintype.card W := by
  exact Fintype.card_le_of_surjective H.connectedComponentMk fun c => c.ind fun v => ⟨v, rfl⟩

/-- Proof: `Fintype.card_subtype_le`. (S) -/
theorem card_supp_le (c : H.ConnectedComponent) : Fintype.card c ≤ Fintype.card W := by
  exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective

/-- Proof: an edge `s(u, v)` of `c.toSimpleGraph` maps to the edge `s(u.1, v.1)`
of `H`. (S) -/
theorem compFactor_mem_Icc {γ : Sym2 W → ℝ} (hγ : ∀ e ∈ H.edgeFinset, 0 ≤ γ e ∧ γ e ≤ 1)
    (c : H.ConnectedComponent) :
    ∀ e ∈ c.toSimpleGraph.edgeFinset, 0 ≤ compFactor γ c e ∧ compFactor γ c e ≤ 1 := by
  intro e he
  induction e using Sym2.ind with
  | _ u v =>
    have h : H.Adj u.1 v.1 :=
      (SimpleGraph.mem_edgeSet c.toSimpleGraph).1 (SimpleGraph.mem_edgeFinset.1 he)
    simp only [compFactor, Sym2.map_mk]
    exact hγ _ (SimpleGraph.mem_edgeFinset.2 h)

end

end Potts.Final
