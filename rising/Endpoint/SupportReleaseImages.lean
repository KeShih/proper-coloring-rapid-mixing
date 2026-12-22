import Endpoint.SupportReleaseChoices

/-! # Images of the release switches

At the marked row the new color avoids the pair. All other rows preserve
their exact pair membership, including the orientation of both colors.
-/

open Finset ColoringFiveQuarters

namespace Endpoint.Release

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

def Deletes (p : Finset C) (v : V) (x y : V → C) : Prop :=
  ∀ w c, c ∈ p → (y w = c ↔ w ≠ v ∧ x w = c)

variable {G : SimpleGraph V} [DecidableRel G.Adj] {P p : Finset C}
  {L : V → Finset C} {v u z : V} {a e : C} {x : V → C}

omit [Fintype V] [DecidableEq V] [DecidableEq C] in
private lemma deletes_of_images {y : V → C} (hv : y v ∉ p)
    (h : ∀ w, w ≠ v → y w = x w ∨ (y w ∉ p ∧ x w ∉ p)) :
    Deletes p v x y := by
  intro w c hc
  by_cases hw : w = v
  · subst w
    have hne : y v ≠ c := fun h => hv (h.symm ▸ hc)
    simp [hne]
  rcases h w hw with he | ⟨hy,hx⟩
  · simp [hw,he]
  · have hy' : y w ≠ c := fun h => hy (h.symm ▸ hc)
    have hx' : x w ≠ c := fun h => hx (h.symm ▸ hc)
    simp [hy',hx']

theorem direct_image (hx : x ∈ Ω G L) (he : e ∈ directChoices P L p v x) :
    recolor x v e ∈ Ω G L ∧ Deletes p v x (recolor x v e) := by
  obtain ⟨he,hL⟩ := mem_inter.mp he
  obtain ⟨he,hp⟩ := mem_sdiff.mp he
  refine ⟨direct_legal hx he hL, deletes_of_images (by simpa [recolor] using hp) ?_⟩
  exact fun w hw => Or.inl (by simp [recolor,hw])

theorem indirect_image (hx : x ∈ Ω G L) (hv : x v ∈ p)
    (he : (⟨e,z⟩ : Σ _ : C, V) ∈ indirectChoices P L p v x) :
    indirect x v z e ∈ Ω G L ∧ Deletes p v x (indirect x v z e) := by
  obtain ⟨he,hz⟩ := mem_sigma.mp he
  obtain ⟨he,hp⟩ := mem_sdiff.mp he
  obtain ⟨hz,hl⟩ := mem_sdiff.mp hz
  obtain ⟨hz,hL⟩ := mem_filter.mp hz
  have hl' : e ∈ L z := by simpa [missing] using hl
  have hzv : z ≠ v := donor_ne hz hv
  have hzp : x z ∉ p := (mem_filter.mp hz).2
  refine ⟨indirect_legal hx he hz hl' hL, deletes_of_images
    (by simpa [indirect,recolor] using hzp) ?_⟩
  intro w hw
  by_cases hwz : w = z
  · subst w
    exact Or.inr ⟨by simpa [indirect,recolor,hzv] using hp, hzp⟩
  · exact Or.inl (by simp [indirect,recolor,hw,hwz])

omit [DecidableEq V] in
private lemma donor_avoids (hz : z ∈ donors P L x p) : x z ∉ p :=
  (mem_filter.mp hz).2

lemma doubleton_data (h : (⟨u,z⟩ : Σ _ : V, V) ∈ doubletonChoices G P L p v x) :
    u ∈ donors P L x p ∧ z ∈ donors P L x p ∧ z ≠ u ∧ ¬G.Adj v u ∧
      x z ∈ L v ∧ x z ∈ L u ∧ x u ∈ L z := by
  obtain ⟨hu,hz⟩ := mem_sigma.mp h
  obtain ⟨hn,hu⟩ := mem_inter.mp hu
  obtain ⟨hne,hz⟩ := mem_erase.mp hz
  obtain ⟨hz,hzl⟩ := mem_sdiff.mp hz
  obtain ⟨hz,hul⟩ := mem_filter.mp hz
  obtain ⟨hz,hvl⟩ := mem_filter.mp hz
  exact ⟨hu,hz,hne,fun ha => (mem_sdiff.mp hn).2 ((G.mem_neighborFinset v u).mpr ha),
    hvl,hul,by simpa [missing] using hzl⟩

theorem doubleton_image (hx : x ∈ Ω G L) (hv : x v ∈ p)
    (h : (⟨u,z⟩ : Σ _ : V, V) ∈ doubletonChoices G P L p v x) :
    doubleton x v u z ∈ Ω G L ∧ Deletes p v x (doubleton x v u z) := by
  obtain ⟨hu,hz,hne,hn,hvl,hul,hzl⟩ := doubleton_data h
  have hzp := donor_avoids hz
  have hup := donor_avoids hu
  refine ⟨doubleton_legal hx hv hu hz hne hn hvl hul hzl, deletes_of_images
    (by simpa [doubleton] using hzp) ?_⟩
  intro w hw
  by_cases hwu : w = u
  · subst w
    exact Or.inr ⟨by simpa [doubleton] using hzp, hup⟩
  by_cases hwz : w = z
  · subst w
    exact Or.inr ⟨by simpa [doubleton,hw,hwu] using hup, hzp⟩
  · exact Or.inl (by simp [doubleton,hw,hwu,hwz])

/-- The source family fixes row v. The destination family accepts all
legal assignments obtained by deleting this row from the two-color support. -/
structure ReleaseTo (G : SimpleGraph V) [DecidableRel G.Adj] (p : Finset C)
    (L : V → Finset C) (v : V) (a : C) (F T : Finset (V → C)) : Prop where
  legal : F ⊆ Ω G L
  mark : ∀ x ∈ F, x v = a
  color : a ∈ p
  accepts : ∀ x ∈ F, ∀ y ∈ Ω G L, Deletes p v x y → y ∈ T

end Endpoint.Release
