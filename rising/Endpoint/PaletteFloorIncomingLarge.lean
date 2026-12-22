import Endpoint.PaletteFloorIncomingLargeCount

/-! # Local degree over palette size on the heavy collision set -/

open Finset ColoringFiveQuarters Endpoint.Release Endpoint.Link
open scoped Classical

namespace Endpoint.PaletteFloor

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
  {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ} {Y : I → Finset V}
  {κ : ℝ} {c : ℕ} {k : ℝ} {x : V → ℕ} {v l : V}

private theorem large_scalar (hκ : 0 < κ) (hk : 100 ≤ k)
    {n A h D r W b : ℝ} (hh : 0 ≤ h) (hd : 0 ≤ D)
    (hW : r ≤ 2 * W) (ht : κ * W ≤ (4 * (c : ℝ) + 38) * h)
    (hb : k * (h + D) ≤ b) (ha : b ≤ A + 17 * h) (hn : n ≤ 18 * h + D + r) :
    n ≤ largeJ κ c k * A := by
  have hk' : 0 < k := by linarith
  have hl : 18 * h + D ≤ A := by
    linarith [mul_le_mul_of_nonneg_right hk (add_nonneg hh hd)]
  have hl' : k * h ≤ 2 * A := by
    linarith [mul_le_mul_of_nonneg_right hk (add_nonneg hh hd), mul_nonneg hk'.le hd]
  rw [largeJ, add_mul, one_mul, div_mul_eq_mul_div]
  refine hn.trans (add_le_add hl ?_)
  rw [le_div_iff₀ (by positivity)]
  linear_combination k * κ * hW + 2 * k * ht + 2 * (4 * (c : ℝ) + 38) * hl'

omit [Fintype V] in
private theorem internal_external (N T W : Finset V) :
    (N ∩ T).card ≤ (T ∩ W).card + (N \ W).card := by
  have hs : N ∩ T ⊆ T ∩ W ∪ (N \ W) := by
    intro l hl
    by_cases h : l ∈ W
    · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp hl).2,h⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_inter.mp hl).1,h⟩)
  exact (card_le_card hs).trans (card_union_le _ _)

/-- A remaining row has many available heavy alternatives. Its neighbors
in the same island are counted by the heavy users, while the exterior
neighbors are controlled by the number of heavy names and vacancies. -/
theorem largeContacts_degree (hκ : 0 < κ) (hk : 100 ≤ k)
    (hY : Pairwise fun i j => Disjoint (Y i) (Y j))
    (hdeg : ∀ i, G.degree i + 2 ≤ q) (hx : x ∈ Ω G (unifList q))
    (hl : l ∈ largeContacts G q Y κ c k x v) :
    1 + ((G.neighborFinset l ∩ largeContacts G q Y κ c k x v).card : ℝ) ≤
      largeJ κ c k * availCard G (unifList q) x l := by
  obtain ⟨i, j, he, _, hK, hu, hd, hb, _⟩ := (mem_filter.mp hl).2
  subst l
  let L := exteriorList G (range q) (Y i) x
  let h := (vacancies (range q) L (fun z : Y i => x z.val)).card
  let D := (nonneighbors (G.induce (Y i : Set V)) j).card
  have hq : 0 < q := by have := hdeg v; omega
  have ha : (heavy (range q) L ∩ L j).card ≤ availCard G (unifList q) x j.val + 17 * h :=
    (usable_heavy (Y i) j x).trans (Nat.add_le_add_left hK _)
  have hi := largeContacts_in_island (κ := κ) (c := c) (k := k) (v := v) hY i hK
  have hn : 1 + (G.neighborFinset j.val ∩ largeContacts G q Y κ c k x v).card ≤
      18 * h + D + (heavy (range q) L).card := by
    have ht := internal_external (G.neighborFinset j.val) (largeContacts G q Y κ c k x v) (Y i)
    have hext : 1 + (G.neighborFinset j.val \ Y i).card ≤
        (heavy (range q) L).card + h + D := exterior_degree_vacancies hdeg hx _ _
    change (largeContacts G q Y κ c k x v ∩ Y i).card ≤ 17 * h at hi
    omega
  apply large_scalar hκ hk (Nat.cast_nonneg h) (Nat.cast_nonneg D)
    (heavy_width (G := G) hq Y i x) _ _ (by exact_mod_cast ha :
      ((heavy (range q) L ∩ L j).card : ℝ) ≤ (availCard G (unifList q) x j.val : ℝ) + 17 * h)
    (by exact_mod_cast hn)
  · exact_mod_cast hd.le.trans hu
  · exact_mod_cast hb.le

end Endpoint.PaletteFloor
