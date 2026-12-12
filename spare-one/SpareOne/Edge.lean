import SpareOne.Nonempty
import ColoringFiveQuarters.Consequences

/-! # The cost of adding one edge

An improper extension across the new edge is repaired by changing only its
first endpoint. The unchanged second endpoint determines the old color.
-/

open Finset ColoringFiveQuarters

namespace SpareOne

variable {V C : Type*}

/-- An insertion of the edge joining `x` and `y`. Repeated insertions are harmless. -/
structure EdgeStep (G H : SimpleGraph V) (x y : V) : Prop where
  le : G ≤ H
  adj : H.Adj x y
  only : ∀ u v, H.Adj u v → G.Adj u v ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x)

namespace EdgeStep

variable [Fintype V] [DecidableEq V] [DecidableEq C]
  {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
  {x y : V} {L : V → Finset C}

/-- The new colorings are exactly those old colorings passing the endpoint test. -/
theorem filter_ne (e : EdgeStep G H x y) (L : V → Finset C) :
    (Ω G L).filter (fun σ => σ x ≠ σ y) = Ω H L := by
  ext σ
  rw [mem_filter, mem_Ω_iff, mem_Ω_iff]
  constructor
  · rintro ⟨⟨hL, hG⟩, hne⟩
    refine ⟨hL, fun u v huv => ?_⟩
    rcases e.only u v huv with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hG _ _ h
    · exact hne
    · exact hne.symm
  · rintro ⟨hL, hH⟩
    exact ⟨⟨hL, fun u v h => hH u v (e.le h)⟩, hH x y e.adj⟩

/-- Under the uniform old coloring, the success probability is the exact ratio. -/
theorem ratio (e : EdgeStep G H x y) (L : V → Finset C) :
    finE (Ω G L) (fun σ => if σ x ≠ σ y then 1 else 0) =
      ((Ω H L).card : ℝ) / (Ω G L).card := by
  unfold finE
  rw [← sum_filter, e.filter_ne]
  simp

/-- Recoloring the first endpoint injects the failures into the successes. -/
theorem card_le (e : EdgeStep G H x y) (hL : ∀ i, H.degree i + 1 ≤ (L i).card) :
    (Ω G L).card ≤ 2 * (Ω H L).card := by
  have hav : ∀ σ, ∃ c, c ∈ avail H L σ x := by
    intro σ
    apply Finset.card_pos.mp
    apply lt_of_lt_of_le _ (availCard_ge_sub_degree H L σ x)
    exact Nat.sub_pos_of_lt (hL x)
  choose c hc using hav
  let bad := (Ω G L).filter (fun σ => σ x = σ y)
  have repair : bad.card ≤ (Ω H L).card := by
    apply Finset.card_le_card_of_injOn (fun σ => recolor σ x (c σ))
    · intro σ hσ
      obtain ⟨hs, _⟩ := mem_filter.mp hσ
      have h := (mem_filter.mp (hc σ))
      rw [← e.filter_ne, mem_coe, mem_filter]
      refine ⟨recolor_mem_Ω hs (mem_filter.mpr ⟨h.1, fun z hz => h.2 z (e.le hz)⟩), ?_⟩
      simpa [recolor, e.adj.ne.symm] using (h.2 y e.adj).symm
    · intro σ hσ τ hτ h
      have same (i) (hi : i ≠ x) : σ i = τ i := by
        simpa [recolor, hi] using congrFun h i
      funext i
      by_cases hi : i = x
      · subst i
        exact (mem_filter.mp hσ).2.trans
          ((same y e.adj.ne.symm).trans (mem_filter.mp hτ).2.symm)
      · exact same i hi
  have split := card_filter_add_card_filter_not (s := Ω G L) (fun σ => σ x = σ y)
  change bad.card + ((Ω G L).filter (fun σ => σ x ≠ σ y)).card = _ at split
  rw [e.filter_ne] at split
  omega

/-- Every step succeeds with probability at least one half for spare-one lists. -/
theorem half_le (e : EdgeStep G H x y) {B : V → Finset ℕ}
    (hL : ∀ i, H.degree i + 1 ≤ (B i).card) :
    (1 : ℝ) / 2 ≤ finE (Ω G B) (fun σ => if σ x ≠ σ y then 1 else 0) := by
  rw [e.ratio]
  have hsub : Ω H B ⊆ Ω G B := by
    rw [← e.filter_ne]
    exact filter_subset _ _
  have hpos : (0 : ℝ) < (Ω G B).card := by
    exact_mod_cast Finset.card_pos.mpr ((SpareOne.nonempty hL).mono hsub)
  have hle : ((Ω G B).card : ℝ) ≤ 2 * (Ω H B).card := by
    exact_mod_cast e.card_le hL
  rw [le_div_iff₀ hpos]
  linarith

end EdgeStep
end SpareOne
