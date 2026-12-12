import Endpoint.PaletteFloorIncomingLargeDefs
import Endpoint.PaletteFloorIncomingSmallCount

/-! # Row and exterior counts for the remaining heavy contacts -/

open Finset ColoringFiveQuarters Endpoint.Release Endpoint.Link
open scoped Classical

namespace Endpoint.PaletteFloor

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
  {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ} {Y : I → Finset V}
  {κ : ℝ} {c : ℕ} {k : ℝ} {x : V → ℕ} {v : V}

local notation "P" => (range q)

omit [Fintype I] in
theorem heavy_width (hq : 0 < q) (Y : I → Finset V) (i : I) (x : V → ℕ) :
    ((heavy P (exteriorList G P (Y i) x)).card : ℝ) ≤ 2 * width G Y q i := by
  have hrow (z : Y i) :
      (P \ exteriorList G P (Y i) x z).card ≤ (G.neighborFinset z.val \ Y i).card := by
    refine (card_le_card ?_).trans (card_image_le (f := x))
    intro a ha
    obtain ⟨ha, h⟩ := mem_sdiff.mp ha
    exact by_contra fun hh => h (mem_sdiff.mpr ⟨ha, hh⟩)
  have hs := sum_le_sum (s := univ) (fun z _ => hrow z)
  rw [← sum_subtype (Y i) (fun _ => Iff.rfl)
    (fun z => (G.neighborFinset z \ Y i).card)] at hs
  have hn := (heavy_incidence P (exteriorList G P (Y i) x)).trans (Nat.mul_le_mul_left 2 hs)
  rw [card_range] at hn
  rw [width, ← mul_div_assoc, le_div_iff₀ (by exact_mod_cast hq)]
  exact_mod_cast hn

theorem exterior_degree_vacancies (hdeg : ∀ i, G.degree i + 2 ≤ q)
    (hx : x ∈ Ω G (unifList q)) (W : Finset V) (z : W) :
    let L := exteriorList G P W x
    1 + (G.neighborFinset z.val \ W).card ≤
      (heavy P L).card + (vacancies P L (fun j : W => x j.val)).card +
        (nonneighbors (G.induce (W : Set V)) z).card := by
  intro L
  have hy := (mem_Ω_iff ..).mp hx
  have ht (i : W) : x i.val ∈ L i := by
    refine (exteriorList_mem ..).mpr ⟨hy.1 _, ?_⟩
    exact fun j hj _ => (hy.2 i.val j hj).symm
  have hn := K_identity P L (fun j : W => x j.val) (fun _ => sdiff_subset) ht
  rw [card_range] at hn
  have hv : Fintype.card ↥(W : Set V) = Fintype.card ↥W := rfl
  have hi := induced_degree G W z
  have hg := hdeg z.val
  rw [nonneighbors_card, hv]
  omega

theorem usable_heavy (W : Finset V) (z : W) (x : V → ℕ) :
    let L := exteriorList G P W x
    let y := fun j : W => x j.val
    (heavy P L ∩ L z).card ≤ availCard G (unifList q) x z.val + K P L y := by
  intro L y
  have hr : heavy P L ∩ L z ⊆
      avail G (unifList q) x z.val ∪ (occupied y ∩ heavy P L) := by
    intro a ha
    obtain ⟨hh, hL⟩ := mem_inter.mp ha
    by_cases hu : a ∈ occupied y
    · exact mem_union_right _ (mem_inter.mpr ⟨hu, hh⟩)
    apply mem_union_left
    obtain ⟨hp, ht⟩ := (exteriorList_mem ..).mp hL
    apply mem_filter.mpr
    refine ⟨hp, fun j hj => ?_⟩
    by_cases h : j ∈ W
    · exact fun he => hu (mem_image.mpr ⟨⟨j,h⟩,mem_univ _,he⟩)
    · exact ht j hj h
  exact ((card_le_card hr).trans (card_union_le _ _)).trans
    (Nat.add_le_add_left (Nat.le_add_left ..) _)

theorem largeContacts_in_island (hY : Pairwise fun i j => Disjoint (Y i) (Y j))
    (i : I) (hK : K P (exteriorList G P (Y i) x) (fun z : Y i => x z.val) ≤
      17 * (vacancies P (exteriorList G P (Y i) x) (fun z : Y i => x z.val)).card) :
    (largeContacts G q Y κ c k x v ∩ Y i).card ≤
      17 * (vacancies P (exteriorList G P (Y i) x) (fun z : Y i => x z.val)).card := by
  apply le_trans _ (heavy_rows_card G P (Y i) x hK)
  apply card_le_card
  intro l hl
  obtain ⟨hl, hi⟩ := mem_inter.mp hl
  obtain ⟨u, j, hj, hh, _⟩ := (mem_filter.mp hl).2
  have hu : u = i := by
    by_contra hn
    exact disjoint_left.mp (hY hn) (hj.symm ▸ j.property) hi
  subst u
  exact mem_filter.mpr ⟨hi,hh⟩

end Endpoint.PaletteFloor
