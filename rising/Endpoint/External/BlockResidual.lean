import Endpoint.External.BlockDefs

/-! # Residual instances of a block

At an exterior `x`, a site `i` of the block `S` keeps the colours of
`range q` not used by its neighbours outside `S`. It has
`deg i - deg_S i` such neighbours, so with `deg i + 2 ≤ q` at least
`deg_S i + 2` colours remain. The density conditions of a dense block
are those of `island_gap` for the induced graph.
-/

open Finset ColoringFiveQuarters Endpoint.Pinning

namespace Endpoint.External

variable {W : Type*} [Fintype W] [DecidableEq W]
  {G : SimpleGraph W} [DecidableRel G.Adj] {q : ℕ}

theorem lists_sub (S : Finset W) (x : W → ℕ) (i : ↥S) :
    Order.lists G (unifList q) S x i ⊆ range q := by
  unfold Order.lists unifList
  exact Finset.filter_subset _ _

/-- Residual lists keep the residual degree plus two colours. -/
theorem lists_card (hdeg : ∀ v, G.degree v + 2 ≤ q) (S : Finset W) (x : W → ℕ) (i : ↥S) :
    (Order.inside G S).degree i + 2 ≤ (Order.lists G (unifList q) S x i).card := by
  rw [Order.degree_inside]
  -- every colour of `range q` not used by a neighbour outside `S` survives
  have hsub : range q \ ((G.neighborFinset (i : W) \ S).image x) ⊆
      Order.lists G (unifList q) S x i := by
    intro c hc
    rw [mem_sdiff] at hc
    unfold Order.lists unifList
    rw [mem_filter]
    refine ⟨hc.1, ?_⟩
    intro j hj hadj hxj
    apply hc.2
    rw [mem_image]
    exact ⟨j, by rw [mem_sdiff, SimpleGraph.mem_neighborFinset]; exact ⟨hadj, hj⟩, hxj⟩
  have h1 := Finset.card_le_card hsub
  have h2 : (range q).card - ((G.neighborFinset (i : W) \ S).image x).card ≤
      (range q \ ((G.neighborFinset (i : W) \ S).image x)).card := le_card_sdiff _ _
  have h3 : ((G.neighborFinset (i : W) \ S).image x).card ≤
      (G.neighborFinset (i : W) \ S).card := card_image_le
  have h4 := card_sdiff_add_card_inter (G.neighborFinset (i : W)) S
  rw [SimpleGraph.card_neighborFinset_eq_degree, card_range] at *
  have h5 := hdeg (i : W)
  omega

/-- The density conditions of a dense block, for the induced graph. -/
theorem dense_inside {S : Finset W} (h : DenseBlock G q S) :
    999 * q ≤ 1000 * Fintype.card ↥S ∧ 1000 * Fintype.card ↥S ≤ 1001 * q ∧
      ∀ i : ↥S, 1000 * (Fintype.card ↥S - 1 - (Order.inside G S).degree i) ≤ q := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [Fintype.card_coe]
  refine ⟨h1, h2, fun i => ?_⟩
  rw [Order.degree_inside]
  exact h3 i i.property

/-- A dense block is nonempty as soon as `q > 0`. -/
theorem dense_nonempty {S : Finset W} (h : DenseBlock G q S) (hq : 0 < q) : S.Nonempty := by
  rw [← Finset.card_pos]
  have := h.1
  omega

end Endpoint.External
