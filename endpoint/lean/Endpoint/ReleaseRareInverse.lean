import Endpoint.ReleaseRareCount

/-! Reversing low-vacancy switches. -/

open Finset ColoringFiveQuarters

namespace Endpoint.Release

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
  {G : SimpleGraph V} [DecidableRel G.Adj] {P p : Finset C} {L : V → Finset C}
  {x : V → C} {v : V} {c : C} {d : ℕ}

lemma donor_vacant (hv : v ∈ donors P L x p) (hne : c ≠ x v) :
    x v ∈ vacancies P L (recolor x v c) := by
  refine mem_sdiff.mpr ⟨(mem_filter.mp (mem_filter.mp hv).1).2.1, ?_⟩
  intro h
  obtain ⟨w, _, hw⟩ := mem_image.mp h
  by_cases hwv : w = v
  · exact hne (by simpa [recolor, hwv] using hw)
  · exact hwv (donor_unique hv (by simpa [recolor, hwv] using hw))

lemma target_not_single (hv : v ∈ donors P L x p) (hc : c ∈ targets G P L x p v) :
    v ∉ singles P L (recolor x v c) := by
  intro h
  obtain ⟨hl, ho⟩ := (mem_filter.mp h).2
  have hne : c ≠ x v := fun hh => (mem_sdiff.mp hc).2 (mem_insert.mpr (Or.inl hh))
  have hnov : c ∉ vacancies P L x :=
    fun hh => (mem_sdiff.mp hc).2 (mem_insert_of_mem (mem_union_left _ hh))
  have hocc : c ∈ occupied x := by
    by_contra hh
    exact hnov (mem_sdiff.mpr ⟨by simpa [recolor] using hl, hh⟩)
  obtain ⟨w, _, hw⟩ := mem_image.mp hocc
  have hwv : w ≠ v := by rintro rfl; exact hne hw.symm
  obtain ⟨t, ht⟩ := card_eq_one.mp ho
  have hv' : v ∈ users (recolor x v c) (recolor x v c v) := by simp [users]
  have hw' : w ∈ users (recolor x v c) (recolor x v c v) := by simp [users, recolor, hwv, hw]
  rw [ht, mem_singleton] at hv' hw'
  exact hwv (hw'.trans hv'.symm)

lemma vacancies_change (hv : v ∈ donors P L x p) (hc : c ∈ targets G P L x p v) :
    vacancies P L (recolor x v c) = insert (x v) (vacancies P L x) := by
  have hne : c ≠ x v := fun hh => (mem_sdiff.mp hc).2 (mem_insert.mpr (Or.inl hh))
  have hnov : c ∉ vacancies P L x :=
    fun hh => (mem_sdiff.mp hc).2 (mem_insert_of_mem (mem_union_left _ hh))
  ext b
  constructor
  · intro hb
    obtain ⟨hl, h⟩ := mem_sdiff.mp hb
    apply mem_insert.mpr
    by_cases he : b = x v
    · exact Or.inl he
    refine Or.inr (mem_sdiff.mpr ⟨hl, ?_⟩)
    intro ho
    obtain ⟨w, _, hw⟩ := mem_image.mp ho
    have hwv : w ≠ v := by rintro rfl; exact he hw.symm
    exact h (mem_image.mpr ⟨w, mem_univ _, by simpa [recolor, hwv] using hw⟩)
  · intro hb
    rcases mem_insert.mp hb with rfl | h
    · exact donor_vacant hv hne
    refine mem_sdiff.mpr ⟨(mem_sdiff.mp h).1, ?_⟩
    intro ho
    obtain ⟨w, _, hw⟩ := mem_image.mp ho
    by_cases hwv : w = v
    · have he : c = b := by simpa [recolor, hwv] using hw
      exact hnov (he.symm ▸ h)
    exact (mem_sdiff.mp h).2 (mem_image.mpr
      ⟨w, mem_univ _, by simpa [recolor, hwv] using hw⟩)

lemma Dense.move_increment (hd : Dense G P L d) (hx : x ∈ Ω G L)
    (hv : v ∈ donors P L x p) (hc : c ∈ targets G P L x p v) :
    (vacancies P L (recolor x v c)).card = (vacancies P L x).card + 1 ∧
    K P L (recolor x v c) = K P L x + 1 := by
  have hn : x v ∉ vacancies P L x :=
    fun h => (mem_sdiff.mp h).2 (mem_image_of_mem _ (mem_univ _))
  have he := congrArg Finset.card (vacancies_change hv hc)
  rw [card_insert_of_notMem hn] at he
  have hy := recolor_mem_Ω hx (mem_sdiff.mp hc).1
  have := K_identity P L x hd.subset ((mem_Ω_iff G L x).mp hx).1
  have := K_identity P L _ hd.subset ((mem_Ω_iff G L _).mp hy).1
  exact ⟨he, by omega⟩

def reverseMove (t : Σ _x : V → C, Σ _v : V, C) : Σ _x : V → C, Σ _v : V, C :=
  ⟨recolor t.1 t.2.1 t.2.2, t.2.1, t.1 t.2.1⟩

omit [Fintype V] [DecidableEq C] in
lemma reverseMove_injective : Function.Injective (@reverseMove V C _) := by
  apply Function.Involutive.injective
  rintro ⟨x, v, c⟩
  simp [reverseMove, recolor]

def returns (P : Finset C) (L : V → Finset C) (d : ℕ) (y : V → C) :
    Finset (Σ _v : V, C) :=
  if (vacancies P L y).card ≤ 6*d then
    (univ \ singles P L y).sigma fun _ => vacancies P L y
  else ∅

lemma Dense.returns_upper (hd : Dense G P L d) (hx : x ∈ Ω G L) :
    (returns P L d x).card ≤ 12 * d * K P L x := by
  have hs := singles_count P L x (occupied_subset P L x hd.subset
    ((mem_Ω_iff G L x).mp hx).1)
  unfold returns
  split
  · rename_i h
    rw [card_sigma, sum_const, smul_eq_mul, card_sdiff_of_subset (subset_univ _), card_univ]
    calc
      _ ≤ 2 * K P L x * (6*d) := Nat.mul_le_mul (by omega) h
      _ = _ := by ring
  · simp

end Endpoint.Release
