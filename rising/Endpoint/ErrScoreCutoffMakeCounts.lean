import Endpoint.Reports

/-! # Stability of the legal count and the holder counts under slot changes -/

open Finset

namespace Endpoint.Cutoff

variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  (s : Finset V) (x z : V → Option C) (E : Finset V)
  (he : ∀ i ∈ s, i ∉ E → x i = z i)

include he

theorem holders_le (c : C) :
    (Reports.holders s x c).card ≤ (Reports.holders s z c).card + E.card := by
  suffices hs : Reports.holders s x c ⊆ Reports.holders s z c ∪ E from
    (card_le_card hs).trans (card_union_le _ _)
  intro i hi
  obtain ⟨his, hix⟩ := mem_filter.mp hi
  by_cases h : i ∈ E
  · exact mem_union_right _ h
  exact mem_union_left _ (mem_filter.mpr ⟨his, (he i his h).symm.trans hix⟩)

theorem legal_le [Fintype C] :
    (Reports.legal s x).card ≤ (Reports.legal s z).card + E.card := by
  have hs : (Reports.legal s x).image some ⊆ (Reports.legal s z).image some ∪ E.image z := by
    intro y hy
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hy
    by_cases h : c ∈ Reports.legal s z
    · exact mem_union_left _ (mem_image_of_mem some h)
    have hn : (Reports.holders s z c).card ≠ 0 :=
      fun hz => h (mem_filter.mpr ⟨mem_univ _, hz⟩)
    obtain ⟨i, hi⟩ := card_pos.mp (Nat.pos_of_ne_zero hn)
    obtain ⟨his, hiz⟩ := mem_filter.mp hi
    refine mem_union_right _ (mem_image.mpr ⟨i, ?_, hiz⟩)
    by_contra hiE
    have hx : i ∈ Reports.holders s x c := mem_filter.mpr ⟨his, (he i his hiE).trans hiz⟩
    exact (card_pos.mpr ⟨i, hx⟩).ne' (mem_filter.mp hc).2
  have h := (card_le_card hs).trans (card_union_le _ _)
  rw [card_image_of_injective _ (Option.some_injective C),
    card_image_of_injective _ (Option.some_injective C)] at h
  exact h.trans (Nat.add_le_add_left card_image_le _)

end Endpoint.Cutoff
