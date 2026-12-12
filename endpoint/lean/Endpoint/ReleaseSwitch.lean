import Endpoint.ReleaseChoices

/-! Legality and inverse data for the local release switches. -/

namespace Endpoint.Release

open Finset ColoringFiveQuarters

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
  {G : SimpleGraph V} [DecidableRel G.Adj] {P p : Finset C} {L : V → Finset C}
  {x : V → C} {v u z : V} {a e : C}

omit [DecidableEq V] in
lemma donor_unique (hz : z ∈ donors P L x p) {w : V} (h : x w = x z) : w = z := by
  have hs := (mem_filter.mp (mem_filter.mp hz).1).2.2
  obtain ⟨t, ht⟩ := card_eq_one.mp hs
  have hw : w ∈ users x (x z) := by simp [users, h]
  have hz' : z ∈ users x (x z) := by simp [users]
  rw [ht, mem_singleton] at hw hz'
  exact hw.trans hz'.symm

omit [DecidableEq V] in
lemma donor_ne (hz : z ∈ donors P L x p) (hv : x v ∈ p) : z ≠ v :=
  fun h => (mem_filter.mp hz).2 (h.symm ▸ hv)

lemma direct_legal (hx : x ∈ Ω G L) (he : e ∈ vacancies P L x) (hl : e ∈ L v) :
    recolor x v e ∈ Ω G L := by
  apply recolor_mem_Ω hx
  refine mem_filter.mpr ⟨hl, fun w _ hw => (mem_sdiff.mp he).2 ?_⟩
  exact mem_image.mpr ⟨w, mem_univ _, hw⟩

def indirect (x : V → C) (v z : V) (e : C) : V → C :=
  recolor (recolor x z e) v (x z)

lemma indirect_legal (hx : x ∈ Ω G L) (he : e ∈ vacancies P L x)
    (hz : z ∈ donors P L x p) (hzl : e ∈ L z) (hvl : x z ∈ L v) :
    indirect x v z e ∈ Ω G L := by
  apply recolor_mem_Ω (direct_legal hx he hzl)
  refine mem_filter.mpr ⟨hvl, fun w _ hw => ?_⟩
  by_cases h : w = z
  · subst w
    have heq : e = x z := by simpa [recolor] using hw
    exact (mem_sdiff.mp he).2 (mem_image.mpr ⟨z, mem_univ _, heq.symm⟩)
  · exact h (donor_unique hz (by simpa [recolor, h] using hw))

omit [Fintype V] [DecidableEq C] in
theorem indirect_inverse (hv : x v = a) (hz : z ≠ v) (e : C) :
    let y := indirect x v z e
    y z = e ∧ recolor (recolor y z (y v)) v a = x := by
  dsimp only
  constructor
  · simp [indirect, recolor, hz]
  · funext w
    by_cases hw : w = v
    · simp [recolor, hw, hv]
    by_cases hw' : w = z
    · simp [indirect, recolor, hw', hz]
    · simp [indirect, recolor, hw, hw']

/-- The second row u is outside the neighborhood of v. The name at z
is transferred to both. All changes here are simultaneous. -/
def doubleton (x : V → C) (v u z : V) : V → C :=
  fun w => if w = v ∨ w = u then x z else if w = z then x u else x w

lemma doubleton_class (hu : u ∈ donors P L x p) (hz : z ∈ donors P L x p)
    (hne : z ≠ u) (v w : V) :
    doubleton x v u z w = x z ↔ w = v ∨ w = u := by
  unfold doubleton
  split
  · simp_all only
  · rename_i h
    simp only [h, iff_false]
    split
    · exact fun he => hne (donor_unique hu he.symm)
    · rename_i hw
      exact fun he => hw (donor_unique hz he)

lemma doubleton_aux_class (hu : u ∈ donors P L x p) (hne : z ≠ u)
    (hv : z ≠ v) (w : V) :
    doubleton x v u z w = x u ↔ w = z := by
  unfold doubleton
  have hzu : x z ≠ x u := fun h => hne (donor_unique hu h)
  by_cases hw : w = z
  · simp [hw, hv, hne]
  split
  · simp [hw, hzu]
  · rename_i h
    simp only [hw, iff_false]
    exact fun he => h (Or.inr (donor_unique hu he))

theorem doubleton_legal (hx : x ∈ Ω G L) (hv : x v ∈ p)
    (hu : u ∈ donors P L x p) (hz : z ∈ donors P L x p)
    (hne : z ≠ u) (hvu : ¬G.Adj v u)
    (hvL : x z ∈ L v) (huL : x z ∈ L u) (hzL : x u ∈ L z) :
    doubleton x v u z ∈ Ω G L := by
  rw [mem_Ω_iff] at hx ⊢
  have h₁ := doubleton_class hu hz hne v
  have h₂ := doubleton_aux_class hu hne (donor_ne hz hv)
  constructor
  · intro w
    unfold doubleton
    split
    · rename_i h
      rcases h with rfl | rfl
      · exact hvL
      · exact huL
    · split
      · subst w
        exact hzL
      · exact hx.1 w
  · intro i j hij heq
    have h₃ : (i = v ∨ i = u) ↔ (j = v ∨ j = u) := by
      rw [← h₁, ← h₁, heq]
    have h₄ : i = z ↔ j = z := by
      rw [← h₂, ← h₂, heq]
    have hne' := G.ne_of_adj hij
    have hn : ¬ (i = v ∨ i = u) := by
      intro h
      have h' := h₃.mp h
      rcases h with rfl | rfl <;> rcases h' with rfl | rfl
      · exact hne' rfl
      · exact hvu hij
      · exact hvu hij.symm
      · exact hne' rfl
    have hn' := mt h₃.mpr hn
    have hi : i ≠ z := fun h => hne' (h.trans (h₄.mp h).symm)
    have hj : j ≠ z := mt h₄.mpr hi
    apply hx.2 i j hij
    simpa only [doubleton, if_neg hn, if_neg hn', if_neg hi, if_neg hj] using heq

theorem doubleton_inverse (ha : x v = a) (hv : x v ∈ p)
    (hu : u ∈ donors P L x p) (hz : z ∈ donors P L x p) (hne : z ≠ u) :
    let y := doubleton x v u z
    (∀ w, w ≠ v → (y w = y v ↔ w = u)) ∧
    recolor (recolor (recolor y z (y v)) u (y z)) v a = x := by
  dsimp only
  have huv := donor_ne hu hv
  have hzv := donor_ne hz hv
  have hy : doubleton x v u z v = x z := by simp [doubleton]
  have hy' : doubleton x v u z z = x u := by simp [doubleton, hzv, hne]
  constructor
  · intro w hw
    rw [hy, doubleton_class hu hz hne]
    simp [hw]
  · funext w
    by_cases hw : w = v
    · simp [recolor, hw, ha]
    by_cases hw' : w = u
    · simp [recolor, hw', huv, hy']
    by_cases hw'' : w = z
    · simp [recolor, hw'', hzv, hne, hy]
    simp [recolor, doubleton, hw, hw', hw'']

end Endpoint.Release
