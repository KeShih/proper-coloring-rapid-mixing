import Endpoint.PaletteFloorAttachDefs

/-! # Inverting a whole-class transposition inside a single island -/

open Finset ColoringFiveQuarters Endpoint.Pinning
open scoped Classical

namespace Endpoint.PaletteFloor.Attach
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {q : ℕ} {Y : Finset V} {s : V} {x z : V → ℕ} {p : V × ℕ}
    (hp : p ∈ pairs G q Y s x)
include hp

private theorem first_mem : p.1 ∈ G.neighborFinset s ∩ Y :=
  (mem_sdiff.mp (mem_product.mp (mem_filter.mp hp).1).1).1

private theorem first_unique : p.1 ∉ Link.defects (G.neighborFinset s) (range q) x :=
  (mem_sdiff.mp (mem_product.mp (mem_filter.mp hp).1).1).2

private theorem first_listed : x p.1 ∈ range q := by
  by_contra h
  exact first_unique hp (mem_filter.mpr ⟨(mem_inter.mp (first_mem hp)).1, Or.inl h⟩)

private theorem second_mem : p.2 ∈ target G q Y s x :=
  (mem_product.mp (mem_filter.mp hp).1).2

theorem change_first : change Y x p p.1 = p.2 := by
  rw [change, if_pos (mem_inter.mp (first_mem hp)).2, Equiv.swap_apply_left]

theorem change_pair : ((p.1, x p.1).1, change Y x p (p.1, x p.1).1) = p :=
  Prod.ext rfl (change_first hp)

theorem change_invol : change Y (change Y x p) (p.1, x p.1) = x := by
  funext i
  simp only [change, (mem_inter.mp (first_mem hp)).2, if_true, Equiv.swap_apply_left]
  by_cases h : i ∈ Y
  · rw [if_pos h, if_pos h, Equiv.swap_comm p.2 (x p.1), Equiv.swap_apply_self]
  · simp [h]

private theorem cross {i j : V} (hi : i ∈ Y) (hj : j ∉ Y) (h : G.Adj i j)
    (hne : x i ≠ x j) : change Y x p i ≠ change Y x p j := by
  obtain ⟨h₁, h₂⟩ := (mem_filter.mp hp).2 i hi j
    (mem_sdiff.mpr ⟨(G.mem_neighborFinset ..).mpr h, hj⟩)
  simp only [change, if_pos hi, if_neg hj]
  by_cases h₃ : x i = x p.1
  · rw [h₃, Equiv.swap_apply_left]
    exact (h₁ h₃).symm
  by_cases h₄ : x i = p.2
  · rw [h₄, Equiv.swap_apply_right]
    exact (h₂ h₄).symm
  rw [Equiv.swap_apply_of_ne_of_ne h₃ h₄]
  exact hne

omit hp in
theorem change_pinned (hx : x ∈ pinned G (unifList q) Y z) (hp : p ∈ pairs G q Y s x) :
    change Y x p ∈ pinned G (unifList q) Y z := by
  obtain ⟨hx, he⟩ := mem_filter.mp hx
  obtain ⟨hL, ha⟩ := (mem_Ω_iff ..).mp hx
  refine mem_filter.mpr ⟨(mem_Ω_iff ..).mpr ⟨?_, ?_⟩, ?_⟩
  · intro i
    unfold change
    split
    · by_cases h₁ : x i = x p.1
      · rw [h₁, Equiv.swap_apply_left]
        exact (mem_sdiff.mp (second_mem hp)).1
      by_cases h₂ : x i = p.2
      · rw [h₂, Equiv.swap_apply_right]
        exact hL p.1
      rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
      exact hL i
    · exact hL i
  · intro i j h
    by_cases hi : i ∈ Y
    · by_cases hj : j ∈ Y
      · simp only [change, if_pos hi, if_pos hj]
        exact (Equiv.swap _ _).injective.ne (ha i j h)
      exact cross hp hi hj h (ha i j h)
    by_cases hj : j ∈ Y
    · exact (cross hp hj hi h.symm (ha j i h.symm)).symm
    simp only [change, if_neg hi, if_neg hj]
    exact ha i j h
  · intro i hi
    rw [change, if_neg hi]
    exact he i hi

private theorem not_second {i : V} (hi : G.Adj s i) (hy : i ∈ Y) : x i ≠ p.2 := by
  intro he
  exact (mem_sdiff.mp (second_mem hp)).2 (mem_union_right _
    (mem_image.mpr ⟨i, mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr hi, hy⟩, he⟩))

private theorem outside_second : ∃ i, G.Adj s i ∧ i ∉ Y ∧ x i = p.2 := by
  obtain ⟨hp₂, hbad⟩ := mem_sdiff.mp (second_mem hp)
  have hh : ¬ ∀ i, G.Adj s i → x i ≠ p.2 :=
    fun h => hbad (mem_union_left _ (mem_filter.mpr ⟨hp₂, h⟩))
  push Not at hh
  obtain ⟨i, hi, he⟩ := hh
  exact ⟨i, hi, fun hy => not_second hp hi hy he, he⟩

private theorem change_other {i : V} (hi : G.Adj s i) (hne : i ≠ p.1) :
    change Y x p i = x i := by
  have he : x i ≠ x p.1 := fun e =>
    first_unique hp (mem_filter.mpr ⟨(mem_inter.mp (first_mem hp)).1, Or.inr
      ⟨i, (G.mem_neighborFinset ..).mpr hi, hne, e⟩⟩)
  unfold change
  split
  · rename_i hy
    exact Equiv.swap_apply_of_ne_of_ne he (not_second hp hi hy)
  · rfl

private theorem old_available : x p.1 ∈ avail G (unifList q) (change Y x p) s := by
  refine mem_filter.mpr ⟨first_listed hp, fun i hi => ?_⟩
  by_cases h : i = p.1
  · subst i
    rw [change_first hp]
    exact (not_second hp hi (mem_inter.mp (first_mem hp)).2).symm
  rw [change_other hp hi h]
  exact fun e => first_unique hp (mem_filter.mpr ⟨(mem_inter.mp (first_mem hp)).1,
    Or.inr ⟨i, (G.mem_neighborFinset ..).mpr hi, h, e⟩⟩)

theorem change_reverse :
    (p.1, x p.1) ∈ reversePairs G q s (change Y x p) := by
  obtain ⟨i, hi, hy, he⟩ := outside_second hp
  have hn : i ≠ p.1 := fun e => hy (e.symm ▸ (mem_inter.mp (first_mem hp)).2)
  refine mem_product.mpr ⟨mem_filter.mpr ⟨(mem_inter.mp (first_mem hp)).1, Or.inr
    ⟨i, (G.mem_neighborFinset ..).mpr hi, hn, ?_⟩⟩, old_available hp⟩
  exact (change_other hp hi hn).trans (he.trans (change_first hp).symm)

theorem change_avail :
    avail G (unifList q) (change Y x p) s = insert (x p.1) (avail G (unifList q) x s) := by
  ext a
  rw [mem_insert]
  constructor
  · intro ha
    obtain ⟨hla, hh⟩ := mem_filter.mp ha
    by_cases h : a = x p.1
    · exact Or.inl h
    refine Or.inr (mem_filter.mpr ⟨hla, fun i hi => ?_⟩)
    by_cases hn : i = p.1
    · exact hn.symm ▸ Ne.symm h
    exact fun e => hh i hi ((change_other hp hi hn).trans e)
  · rintro (rfl | ha)
    · exact old_available hp
    obtain ⟨hla, hh⟩ := mem_filter.mp ha
    refine mem_filter.mpr ⟨hla, fun i hi => ?_⟩
    by_cases hn : i = p.1
    · subst i
      obtain ⟨j, hj, _, he⟩ := outside_second hp
      rw [change_first hp, ← he]
      exact hh j hj
    rw [change_other hp hi hn]
    exact hh i hi

theorem change_card :
    availCard G (unifList q) (change Y x p) s = availCard G (unifList q) x s + 1 := by
  rw [availCard, change_avail hp, card_insert_of_notMem]
  · rfl
  · exact fun h => (mem_filter.mp h).2 p.1
      ((G.mem_neighborFinset ..).mp (mem_inter.mp (first_mem hp)).1) rfl

end
end Endpoint.PaletteFloor.Attach
