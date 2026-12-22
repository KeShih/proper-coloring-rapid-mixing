import Mathlib

/-! # Independent coordinates on a finite product space

The donor pairs of distinct islands are independent: the sample space is the
product `Fintype.piFinset S` with the uniform law. Events depending on
disjoint sets of coordinates are independent.
-/

open Finset

namespace Endpoint.External.Avoidance

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]

/-- The product sample space. -/
def space (S : ι → Finset α) : Finset (ι → α) := Fintype.piFinset S

/-- Uniform probability of an event on the product space. -/
noncomputable def prob (S : ι → Finset α) (A : (ι → α) → Prop) [DecidablePred A] : ℝ :=
  (((space S).filter A).card : ℝ) / (space S).card

/-- `A` depends only on the coordinates in `s`. -/
def DependsOn (A : (ι → α) → Prop) (s : Finset ι) : Prop :=
  ∀ ω ω', (∀ i ∈ s, ω i = ω' i) → (A ω ↔ A ω')

omit [DecidableEq α] in
theorem space_card (S : ι → Finset α) : (space S).card = ∏ i, (S i).card := by
  exact Fintype.card_piFinset S

omit [DecidableEq α] in
theorem prob_nonneg (S : ι → Finset α) (A : (ι → α) → Prop) [DecidablePred A] :
    0 ≤ prob S A := by
  unfold prob
  positivity

omit [DecidableEq α] in
theorem prob_le_one (S : ι → Finset α) (A : (ι → α) → Prop) [DecidablePred A] :
    prob S A ≤ 1 := by
  unfold prob
  exact div_le_one_of_le₀ (by exact_mod_cast card_filter_le _ _) (by positivity)

private def splice (s : Finset ι) (ω ω' : ι → α) : ι → α :=
  fun i => if i ∈ s then ω i else ω' i

omit [DecidableEq α] in
private lemma splice_mem {S : ι → Finset α} (s : Finset ι) {ω ω' : ι → α}
    (h : ω ∈ space S) (h' : ω' ∈ space S) : splice s ω ω' ∈ space S := by
  simp only [space, Fintype.mem_piFinset] at *
  intro i
  unfold splice
  split_ifs
  · exact h i
  · exact h' i

omit [Fintype ι] [DecidableEq α] in
private lemma splice_splice (s : Finset ι) (ω ω' : ι → α) :
    splice s (splice s ω ω') (splice s ω' ω) = ω := by
  funext i
  unfold splice
  split_ifs <;> rfl

omit [DecidableEq α] in
private lemma card_indep (S : ι → Finset α) (A B : (ι → α) → Prop)
    [DecidablePred A] [DecidablePred B] {s t : Finset ι} (hA : DependsOn A s)
    (hB : DependsOn B t) (hst : Disjoint s t) :
    ((space S).filter A ×ˢ (space S).filter B).card =
      ((space S).filter (fun ω => A ω ∧ B ω) ×ˢ space S).card := by
  have key : ∀ ω ω' : ι → α, (A (splice s ω ω') ↔ A ω) ∧ (B (splice s ω ω') ↔ B ω') := by
    intro ω ω'
    refine ⟨hA _ _ (fun i hi => by simp [splice, hi]), hB _ _ (fun i hi => ?_)⟩
    have : i ∉ s := Finset.disjoint_right.mp hst hi
    simp [splice, this]
  refine Finset.card_nbij' (fun p => (splice s p.1 p.2, splice s p.2 p.1))
    (fun p => (splice s p.1 p.2, splice s p.2 p.1)) ?_ ?_ ?_ ?_
  · rintro ⟨ω, ω'⟩ hp
    simp only [coe_product, coe_filter, Set.mem_prod, Set.mem_ofPred_eq] at hp ⊢
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
    exact ⟨⟨splice_mem s h1 h3, (key ω ω').1.2 h2, (key ω ω').2.2 h4⟩, splice_mem s h3 h1⟩
  · rintro ⟨σ, τ⟩ hp
    simp only [coe_product, coe_filter, Set.mem_prod, Set.mem_ofPred_eq] at hp ⊢
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hp
    exact ⟨⟨splice_mem s h1 h4, (key σ τ).1.2 h2⟩, splice_mem s h4 h1, (key τ σ).2.2 h3⟩
  · rintro ⟨ω, ω'⟩ _
    simp [splice_splice]
  · rintro ⟨ω, ω'⟩ _
    simp [splice_splice]

omit [DecidableEq α] in
/-- Events on disjoint coordinates are independent. -/
theorem indep (S : ι → Finset α) (_hne : ∀ i, (S i).Nonempty) (A B : (ι → α) → Prop)
    [DecidablePred A] [DecidablePred B] {s t : Finset ι} (hA : DependsOn A s)
    (hB : DependsOn B t) (hst : Disjoint s t) :
    prob S (fun ω => A ω ∧ B ω) = prob S A * prob S B := by
  have h := card_indep S A B hA hB hst
  rw [card_product, card_product] at h
  unfold prob
  rcases Nat.eq_zero_or_pos (space S).card with h0 | h0
  · simp [h0]
  · have hN : ((space S).card : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
    rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hN hN), div_mul_eq_mul_div,
      ← mul_assoc, mul_div_assoc, div_self hN, mul_one]
    exact_mod_cast h.symm

private lemma card_coord (S : ι → Finset α) (i : ι) (A : α → Prop) [DecidablePred A] :
    ((space S).filter (fun ω => A (ω i))).card =
      ((S i).filter A).card * ∏ k ∈ univ.erase i, (S k).card := by
  have h : (space S).filter (fun ω => A (ω i)) =
      Fintype.piFinset (Function.update S i ((S i).filter A)) := by
    rw [Fintype.piFinset_update_eq_filter_piFinset_mem _ _ (filter_subset _ _)]
    ext ω
    simp only [space, mem_filter, Fintype.mem_piFinset]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, h1 i, h2⟩
    · rintro ⟨h1, _, h2⟩
      exact ⟨h1, h2⟩
  rw [h, Fintype.card_piFinset, ← Finset.mul_prod_erase univ _ (mem_univ i),
    Function.update_self]
  congr 1
  apply prod_congr rfl
  intro k hk
  rw [Function.update_of_ne (ne_of_mem_erase hk)]

private lemma prob_coord (S : ι → Finset α) (hne : ∀ i, (S i).Nonempty) (i : ι)
    (A : α → Prop) [DecidablePred A] :
    prob S (fun ω => A (ω i)) = (((S i).filter A).card : ℝ) / (S i).card := by
  unfold prob
  rw [card_coord, space_card, ← Finset.mul_prod_erase univ _ (mem_univ i)]
  have hP : ((∏ k ∈ univ.erase i, (S k).card : ℕ) : ℝ) ≠ 0 := by
    have : 0 < ∏ k ∈ univ.erase i, (S k).card :=
      prod_pos (fun k _ => (hne k).card_pos)
    exact_mod_cast this.ne'
  push_cast
  push_cast at hP
  rw [mul_div_mul_right _ _ hP]

/-- A product event in two distinct coordinates. -/
theorem prob_pair (S : ι → Finset α) (hne : ∀ i, (S i).Nonempty) {i j : ι} (hij : i ≠ j)
    (A B : α → Prop) [DecidablePred A] [DecidablePred B] :
    prob S (fun ω => A (ω i) ∧ B (ω j)) =
      (((S i).filter A).card / (S i).card : ℝ) * (((S j).filter B).card / (S j).card) := by
  have hA : DependsOn (fun ω : ι → α => A (ω i)) {i} := by
    intro ω ω' h
    show A (ω i) ↔ A (ω' i)
    rw [h i (mem_singleton_self i)]
  have hB : DependsOn (fun ω : ι → α => B (ω j)) {j} := by
    intro ω ω' h
    show B (ω j) ↔ B (ω' j)
    rw [h j (mem_singleton_self j)]
  have hst : Disjoint ({i} : Finset ι) {j} := disjoint_singleton.mpr hij
  have := indep S hne _ _ hA hB hst
  rw [this, prob_coord S hne i A, prob_coord S hne j B]

/-- Agreement of functions of two distinct coordinates, when the second has
point probabilities at most `β`. -/
theorem prob_agree_le (S : ι → Finset α) (hne : ∀ i, (S i).Nonempty) {i j : ι} (hij : i ≠ j)
    (f g : α → ℕ) {β : ℝ}
    (hβ : ∀ c, (((S j).filter fun x => g x = c).card : ℝ) ≤ β * (S j).card) :
    prob S (fun ω => f (ω i) = g (ω j)) ≤ β := by
  have hSi : (0:ℝ) < (S i).card := by exact_mod_cast (hne i).card_pos
  have hSj : (0:ℝ) < (S j).card := by exact_mod_cast (hne j).card_pos
  have hsum : prob S (fun ω => f (ω i) = g (ω j)) =
      ∑ a ∈ S i, prob S (fun ω => ω i = a ∧ g (ω j) = f a) := by
    unfold prob
    rw [← Finset.sum_div]
    congr 1
    rw [card_eq_sum_card_fiberwise (f := fun ω => ω i) (t := S i)]
    · push_cast
      apply sum_congr rfl
      intro a _
      rw [filter_filter]
      congr 2
      apply filter_congr
      intro ω _
      constructor
      · rintro ⟨h1, h2⟩
        subst h2
        exact ⟨rfl, h1.symm⟩
      · rintro ⟨h1, h2⟩
        subst h1
        exact ⟨h2.symm, rfl⟩
    · intro ω hω
      have h1 := (mem_filter.mp (mem_coe.mp hω)).1
      exact Fintype.mem_piFinset.mp h1 i
  rw [hsum]
  calc ∑ a ∈ S i, prob S (fun ω => ω i = a ∧ g (ω j) = f a)
      ≤ ∑ a ∈ S i, (1 / ((S i).card : ℝ)) * β := by
        apply sum_le_sum
        intro a ha
        rw [prob_pair S hne hij (fun x => x = a) (fun x => g x = f a)]
        rw [filter_eq', if_pos ha, card_singleton, Nat.cast_one]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [div_le_iff₀ hSj]
        exact hβ (f a)
    _ = β := by
        rw [sum_const, nsmul_eq_mul]
        field_simp

/-- The probability of a single outcome. -/
theorem prob_point (S : ι → Finset α) (hne : ∀ i, (S i).Nonempty) (v : ι → α) :
    prob S (fun ω => ω = v) ≤ ∏ i, (1 / ((S i).card : ℝ)) := by
  unfold prob
  have hpos : (0:ℝ) < (space S).card := by
    rw [space_card]
    push_cast
    exact prod_pos (fun i _ => by exact_mod_cast (hne i).card_pos)
  have hle : ((space S).filter (fun ω => ω = v)).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    rw [mem_filter] at ha hb
    rw [ha.2, hb.2]
  calc _ ≤ (1:ℝ) / (space S).card :=
        div_le_div_of_nonneg_right (by exact_mod_cast hle) hpos.le
    _ = _ := by
        rw [space_card]
        push_cast
        rw [prod_div_distrib, prod_const_one]

end Endpoint.External.Avoidance
