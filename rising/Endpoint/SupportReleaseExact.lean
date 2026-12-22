import Endpoint.SupportRelease

/-! # Deleting users from an exact support

The occurrence to be released has to avoid both colors after the switch.
Once the prescribed support has size at least 128, the excess guarantees
enough light vacancies on the good part of the source family.
-/

open Finset ColoringFiveQuarters

namespace Endpoint.Support

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {P : Finset ℕ} {L : V → Finset ℕ}
  {d a b : ℕ} {C : ℝ} {v : V} {A B : Finset V}

lemma exact_closed (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
    (a b : ℕ) (A B : Finset V) :
    ∀ x ∈ exactSupport G L a b A B, ∀ w : V, ∀ c ∈ avail G L x w,
      x w ∉ ({a,b} : Finset ℕ) → c ∉ ({a,b} : Finset ℕ) →
        recolor x w c ∈ exactSupport G L a b A B := by
  intro x hx w c hc hw hc'
  obtain ⟨hΩ,hA,hB⟩ := mem_filter.mp hx
  have he (k : ℕ) (hk : k ∈ ({a,b} : Finset ℕ)) :
      users (recolor x w c) k = users x k := by
    ext i
    by_cases hi : i = w
    · have h₁ : x w ≠ k := fun h => hw (h.symm ▸ hk)
      have h₂ : c ≠ k := fun h => hc' (h.symm ▸ hk)
      simp [hi,recolor,h₁,h₂]
    · simp [recolor,hi]
  exact mem_filter.mpr ⟨recolor_mem_Ω hΩ hc, (he a (by simp)).trans hA,
    (he b (by simp)).trans hB⟩

theorem exact_excess (hab : a ≠ b) (hsize : 128 ≤ A.card + B.card)
    {x : V → ℕ} (hx : x ∈ exactSupport G L a b A B) :
    126 ≤ Release.excess x := by
  have hd := (exactSupport_valid hab ⟨x,hx⟩).1
  obtain ⟨_,hA,hB⟩ := mem_filter.mp hx
  have hsub : Release.occupied x ⊆
      ({a,b} : Finset ℕ) ∪ (univ \ (A ∪ B)).image x := by
    intro c hc
    obtain ⟨u,_,rfl⟩ := mem_image.mp hc
    by_cases hu : u ∈ A ∪ B
    · rw [← hA, ← hB] at hu
      exact mem_union_left _ (by simpa using hu)
    · exact mem_union_right _ (mem_image.mpr
        ⟨u,mem_sdiff.mpr ⟨mem_univ _,hu⟩,rfl⟩)
  have hcount : (Release.occupied x).card ≤ 2 + (univ \ (A ∪ B)).card := by
    exact (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add ((card_insert_le _ _).trans (by simp)) card_image_le))
  have hsum := card_sdiff_add_card_eq_card (subset_univ (A ∪ B))
  rw [card_univ,card_union_of_disjoint hd] at hsum
  unfold Release.excess
  omega

theorem exact_release_to (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
    (hab : a ≠ b) (A B : Finset V) (hv : v ∈ A) :
    Release.ReleaseTo G {a,b} L v a
      (exactSupport G L a b A B) (exactSupport G L a b (A.erase v) B) := by
  refine ⟨filter_subset _ _, ?_, by simp, ?_⟩
  · intro x hx
    exact mem_users.mp ((mem_filter.mp hx).2.1.symm ▸ hv)
  intro x hx y hy hdel
  obtain ⟨_,hA,hB⟩ := mem_filter.mp hx
  have hvB : v ∉ B := (Finset.disjoint_left.mp (exactSupport_valid hab ⟨x,hx⟩).1) hv
  refine mem_filter.mpr ⟨hy, ?_, ?_⟩
  · ext u
    rw [mem_users, hdel u a (by simp), mem_erase, ← hA, mem_users]
  · ext u
    rw [mem_users, hdel u b (by simp), ← mem_users, hB]
    exact and_iff_right_of_imp (fun hu h => hvB (h ▸ hu))

/-- A single deletion from a support of size at least 128. No lower
bound on the number of completions appears in the hypotheses. -/
theorem exact_release (hd : Release.Dense G P L d) (hab : a ≠ b)
    (hC : 9784 ≤ C) (hsize : 128 ≤ A.card + B.card) (hv : v ∈ A) :
    ((exactSupport G L a b A B).card : ℝ) ≤
      price G C v * (exactSupport G L a b (A.erase v) B).card := by
  apply price_bound hC
  apply (exact_release_to G L hab A B hv).count hd
    ((card_insert_le _ _).trans (by simp)) (exact_closed G L a b A B)
  intro x hx hK
  have he := exact_excess hab hsize hx
  unfold Release.K at hK
  right
  omega

private lemma named_swap (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
    (a b : ℕ) (A B : Finset V) :
    exactSupport G L a b A B = exactSupport G L b a B A := by
  ext x
  simp only [exactSupport, mem_filter]
  exact and_congr_right (fun _ => and_comm)

private theorem release_extras (hd : Release.Dense G P L d) (hab : a ≠ b)
    (hC : 9784 ≤ C) (R B U : Finset V) (hU : Disjoint U R)
    (hsize : 127 ≤ R.card + B.card) :
    ((exactSupport G L a b (U ∪ R) B).card : ℝ) ≤
      (∏ v ∈ U, price G C v) * (exactSupport G L a b R B).card := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert w U hw ih =>
    obtain ⟨hwR, hU⟩ := disjoint_insert_left.mp hU
    have hw' : w ∉ U ∪ R := by simp [hw,hwR]
    have hs : 128 ≤ (insert w (U ∪ R)).card + B.card := by
      rw [card_insert_of_notMem hw']
      have : R.card ≤ (U ∪ R).card := card_le_card subset_union_right
      omega
    have h₁ := exact_release hd hab hC hs (mem_insert_self w (U ∪ R))
    rw [erase_insert hw'] at h₁
    rw [insert_union, prod_insert hw, mul_assoc]
    have hn : 0 ≤ C := by linarith
    exact h₁.trans (mul_le_mul_of_nonneg_left (ih hU) (by unfold price; positivity))

/-- The retained-support inequality (52). The retained pair may keep any
127 or more positions. When no users are deleted its size is unrestricted. -/
theorem retained_support (hd : Release.Dense G P L d) (hab : a ≠ b)
    (hC : 9784 ≤ C) {R S : Finset V} (hR : R ⊆ A) (hS : S ⊆ B)
    (hsize : (R = A ∧ S = B) ∨ 127 ≤ R.card + S.card) :
    ((exactSupport G L a b A B).card : ℝ) ≤
      ((∏ v ∈ A \ R, price G C v) * ∏ v ∈ B \ S, price G C v) *
        (exactSupport G L a b R S).card := by
  rcases hsize with ⟨rfl,rfl⟩ | hs
  · simp
  have hn : 0 ≤ C := by linarith
  have hs' : 127 ≤ R.card + B.card := hs.trans (Nat.add_le_add_left (card_le_card hS) _)
  have h₁ := release_extras hd hab hC R B (A \ R) sdiff_disjoint hs'
  rw [sdiff_union_of_subset hR] at h₁
  have h₂ := release_extras hd hab.symm hC S R (B \ S) sdiff_disjoint
    (by omega)
  rw [sdiff_union_of_subset hS, named_swap G L b a B R, named_swap G L b a S R] at h₂
  rw [mul_assoc]
  exact h₁.trans (mul_le_mul_of_nonneg_left h₂
    (prod_nonneg fun v _ => by unfold price; positivity))

/-- The retained fiber used to normalize the biased redraw is nonempty. -/
theorem retained_nonempty (hd : Release.Dense G P L d) (hab : a ≠ b)
    {R S : Finset V} (hR : R ⊆ A) (hS : S ⊆ B)
    (hsize : (R = A ∧ S = B) ∨ 127 ≤ R.card + S.card)
    (h : (exactSupport G L a b A B).Nonempty) :
    (exactSupport G L a b R S).Nonempty := by
  by_contra he
  have hcount := retained_support hd hab (le_refl 9784) hR hS hsize
  rw [not_nonempty_iff_eq_empty.mp he, card_empty, Nat.cast_zero, mul_zero] at hcount
  exact (not_le_of_gt (show 0 < ((exactSupport G L a b A B).card : ℝ)
    by exact_mod_cast card_pos.mpr h)) hcount

end Endpoint.Support
