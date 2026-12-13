import NoSpare.Basic

/-! # Independent Bernoulli flags

A flag set `B` has probability `∏ (a if i ∈ B else 1 - a)`. We only need the
mass of the events `S ⊆ B` and the first two moments of a linear statistic
of the free flags, conditioned on a prescribed set of forced flags.
-/

open Finset

namespace NoSpare

variable {V : Type*} [Fintype V] [DecidableEq V]
noncomputable section

/-- Product Bernoulli law of the flags. -/
def flagProb (a : ℝ) (B : Finset V) : ℝ :=
  ∏ i : V, if i ∈ B then a else 1 - a

theorem flagProb_nonneg {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (B : Finset V) :
    0 ≤ flagProb a B :=
  prod_nonneg fun _ _ => ite_nonneg ha (sub_nonneg.mpr ha')

private lemma prod_ite_eq_mul (f g : V → ℝ) (B : Finset V) :
    ∏ i, (if i ∈ B then f i else g i) = (∏ i ∈ B, f i) * ∏ i ∈ Bᶜ, g i := by
  rw [Finset.prod_ite]
  congr 1
  · congr 1; ext i; simp
  · congr 1; ext i; simp

/-- Master identity: summing a product of site-wise choices over all flag sets. -/
private lemma sum_prod_ite (f g : V → ℝ) :
    ∑ B : Finset V, ∏ i, (if i ∈ B then f i else g i) = ∏ i, (f i + g i) := by
  rw [Fintype.prod_add]
  exact sum_congr rfl fun B _ => prod_ite_eq_mul f g B

theorem sum_flagProb (a : ℝ) : ∑ B : Finset V, flagProb a B = 1 := by
  unfold flagProb
  rw [sum_prod_ite (fun _ => a) (fun _ => 1 - a)]
  simp

private lemma ite_flagProb (a : ℝ) (S B : Finset V) :
    (if S ⊆ B then flagProb a B else 0) =
      ∏ i : V, if i ∈ B then a else (if i ∈ S then 0 else 1 - a) := by
  unfold flagProb
  split_ifs with h
  · refine prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ B
    · simp [hi]
    · simp [hi, show i ∉ S from fun h' => hi (h h')]
  · obtain ⟨i, hiS, hiB⟩ := not_subset.mp h
    symm
    exact prod_eq_zero (mem_univ i) (by simp [hiS, hiB])

/-- The flags on `S` are all raised with probability `a ^ |S|`. -/
theorem sum_flagProb_sup (a : ℝ) (S : Finset V) :
    ∑ B : Finset V, (if S ⊆ B then flagProb a B else 0) = a ^ S.card := by
  rw [sum_congr rfl fun B _ => ite_flagProb a S B]
  rw [sum_prod_ite (fun _ => a) (fun i => if i ∈ S then 0 else 1 - a)]
  have : ∀ i : V, (a + if i ∈ S then (0:ℝ) else 1 - a) = if i ∈ S then a else 1 := by
    intro i; split_ifs <;> ring
  rw [prod_congr rfl fun i _ => this i, Fintype.prod_ite_mem, prod_const]

private lemma mean_pt (a : ℝ) (D B : Finset V) (c : ℝ) (e : V → ℝ) :
    (if D ⊆ B then flagProb a B * (c + ∑ i ∈ Dᶜ, if i ∈ B then e i else 0) else 0) =
      c * (if D ⊆ B then flagProb a B else 0) +
        ∑ i ∈ Dᶜ, e i * (if insert i D ⊆ B then flagProb a B else 0) := by
  by_cases hD : D ⊆ B
  · simp only [hD, if_true, insert_subset_iff, and_true]
    rw [mul_add, mul_sum, mul_comm (flagProb a B) c]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  · have h : ∀ i, ¬ insert i D ⊆ B := fun i h => hD ((subset_insert i D).trans h)
    simp [hD, h]

/-- Mean of a linear statistic of the flags outside a forced set `D`. -/
theorem flag_mean (a : ℝ) (D : Finset V) (c : ℝ) (e : V → ℝ) :
    ∑ B : Finset V, (if D ⊆ B then
      flagProb a B * (c + ∑ i ∈ Dᶜ, if i ∈ B then e i else 0) else 0) =
      a ^ D.card * (c + a * ∑ i ∈ Dᶜ, e i) := by
  rw [sum_congr rfl fun B _ => mean_pt a D B c e, sum_add_distrib, ← mul_sum,
    sum_flagProb_sup, sum_comm]
  have h1 : ∀ i ∈ Dᶜ, ∑ B : Finset V, e i * (if insert i D ⊆ B then flagProb a B else 0) =
      a ^ (D.card + 1) * e i := by
    intro i hi
    rw [← mul_sum, sum_flagProb_sup, card_insert_of_notMem (mem_compl.mp hi), mul_comm]
  rw [sum_congr rfl h1, ← mul_sum]
  ring

private lemma square_pt (a : ℝ) (D B : Finset V) (c : ℝ) (e : V → ℝ) :
    (if D ⊆ B then flagProb a B * (c + ∑ i ∈ Dᶜ, if i ∈ B then e i else 0) ^ 2 else 0) =
      c ^ 2 * (if D ⊆ B then flagProb a B else 0) +
        2 * c * ∑ i ∈ Dᶜ, e i * (if insert i D ⊆ B then flagProb a B else 0) +
        ∑ i ∈ Dᶜ, ∑ j ∈ Dᶜ,
          e i * e j * (if insert i (insert j D) ⊆ B then flagProb a B else 0) := by
  by_cases hD : D ⊆ B
  · simp only [hD, if_true, insert_subset_iff, and_true]
    set S := ∑ i ∈ Dᶜ, if i ∈ B then e i else 0 with hS
    have h1 : ∑ i ∈ Dᶜ, e i * (if i ∈ B then flagProb a B else 0) = flagProb a B * S := by
      rw [hS, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    have h2 : ∑ i ∈ Dᶜ, ∑ j ∈ Dᶜ, e i * e j * (if i ∈ B ∧ j ∈ B then flagProb a B else 0) =
        flagProb a B * (S * S) := by
      rw [hS, sum_mul_sum, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      by_cases hi : i ∈ B <;> by_cases hj : j ∈ B <;> simp [hi, hj] <;> ring
    rw [h1, h2]
    ring
  · have h : ∀ i, ¬ insert i D ⊆ B := fun i h => hD ((subset_insert i D).trans h)
    have h' : ∀ i j, ¬ insert i (insert j D) ⊆ B := fun i j h =>
      hD ((subset_insert j D).trans ((subset_insert i _).trans h))
    simp [hD, h, h']

/-- Second moment: the square of the mean plus the Bernoulli variances. -/
theorem flag_square (a : ℝ) (D : Finset V) (c : ℝ) (e : V → ℝ) :
    ∑ B : Finset V, (if D ⊆ B then
      flagProb a B * (c + ∑ i ∈ Dᶜ, if i ∈ B then e i else 0) ^ 2 else 0) =
      a ^ D.card * ((c + a * ∑ i ∈ Dᶜ, e i) ^ 2 + a * (1 - a) * ∑ i ∈ Dᶜ, (e i) ^ 2) := by
  rw [sum_congr rfl fun B _ => square_pt a D B c e, sum_add_distrib, sum_add_distrib,
    ← mul_sum, sum_flagProb_sup, ← mul_sum]
  have h1 : ∑ B : Finset V, ∑ i ∈ Dᶜ, e i * (if insert i D ⊆ B then flagProb a B else 0) =
      a ^ (D.card + 1) * ∑ i ∈ Dᶜ, e i := by
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [← mul_sum, sum_flagProb_sup, card_insert_of_notMem (mem_compl.mp hi), mul_comm]
  have hpair : ∀ i ∈ Dᶜ, ∀ j ∈ Dᶜ, ∑ B : Finset V,
      e i * e j * (if insert i (insert j D) ⊆ B then flagProb a B else 0) =
      a ^ (D.card + 2) * (e i * e j) +
        (if i = j then (a ^ (D.card + 1) - a ^ (D.card + 2)) * e i ^ 2 else 0) := by
    intro i hi j hj
    rw [← mul_sum, sum_flagProb_sup]
    rw [mem_compl] at hi hj
    by_cases hij : i = j
    · subst hij
      rw [insert_idem, card_insert_of_notMem hi]
      simp only [if_true]
      ring
    · rw [card_insert_of_notMem (by simp [hij, hi]), card_insert_of_notMem hj]
      simp only [hij, if_false]
      ring
  have h2 : ∑ B : Finset V, ∑ i ∈ Dᶜ, ∑ j ∈ Dᶜ,
      e i * e j * (if insert i (insert j D) ⊆ B then flagProb a B else 0) =
      a ^ (D.card + 2) * (∑ i ∈ Dᶜ, e i) ^ 2 +
        (a ^ (D.card + 1) - a ^ (D.card + 2)) * ∑ i ∈ Dᶜ, e i ^ 2 := by
    rw [sum_comm]
    rw [sum_congr rfl fun i hi => (sum_comm.trans
      (sum_congr rfl fun j hj => hpair i hi j hj))]
    simp_rw [sum_add_distrib]
    rw [sq (∑ i ∈ Dᶜ, e i), sum_mul_sum, mul_sum, mul_sum]
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
    · refine sum_congr rfl fun i hi => ?_
      rw [sum_ite_eq, if_pos hi]
  rw [h1, h2]
  ring

end
end NoSpare
