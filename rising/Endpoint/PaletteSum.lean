import Endpoint.TripleSpare

/-! # Summing the three-colour inequalities

A diagonal entry of the Gram matrix occurs in `|Q| - 2` triples. Distinct
intersecting pairs occur together exactly once. Disjoint pairs occur in
no triple and their Gram entries are nonnegative.
-/

open Finset

namespace Endpoint

universe u

private lemma pairRows (Q : Finset ℕ) (R : Finset ℕ → Finset ℕ → ℝ) :
    ∑ T ∈ Q.powersetCard 3, ∑ p ∈ T.powersetCard 2, R T p =
      ∑ p ∈ Q.powersetCard 2, ∑ T ∈ (Q.powersetCard 3).filter (fun T => p ⊆ T), R T p := by
  apply sum_comm'
  intro T p
  simp only [mem_filter, mem_powersetCard]
  exact ⟨fun ⟨hT, hp, h2⟩ => ⟨⟨hT, hp⟩, hp.trans hT.1, h2⟩,
    fun ⟨⟨hT, hp⟩, _, h2⟩ => ⟨hT, hp, h2⟩⟩

private lemma commonTriples {Q p t : Finset ℕ} (hp : p ∈ Q.powersetCard 2)
    (ht : t ∈ Q.powersetCard 2) (hne : p ≠ t) (h : ¬Disjoint p t) :
    ((Q.powersetCard 3).filter (fun T => p ⊆ T)).filter (fun T => t ⊆ T) = {p ∪ t} := by
  obtain ⟨hpQ, hp2⟩ := mem_powersetCard.mp hp
  obtain ⟨htQ, ht2⟩ := mem_powersetCard.mp ht
  have h3 : (p ∪ t).card = 3 := by
    have hpos : 0 < (p ∩ t).card := card_pos.mpr
      (nonempty_iff_ne_empty.mpr (mt disjoint_iff_inter_eq_empty.mpr h))
    have hlt : 2 < (p ∪ t).card := by
      by_contra! hle
      exact hne ((eq_of_subset_of_card_le subset_union_left (hle.trans hp2.ge)).trans
        (eq_of_subset_of_card_le subset_union_right (hle.trans ht2.ge)).symm)
    have := card_union_add_card_inter p t
    omega
  ext T
  simp only [mem_filter, mem_powersetCard, mem_singleton]
  constructor
  · rintro ⟨⟨⟨_, hT⟩, hpt⟩, htt⟩
    exact (eq_of_subset_of_card_le (union_subset hpt htt) (by omega)).symm
  · rintro rfl
    exact ⟨⟨⟨union_subset hpQ htQ, h3⟩, subset_union_left⟩, subset_union_right⟩

private lemma entryBound {Q p t : Finset ℕ} (hQ : 3 ≤ Q.card)
    (hp : p ∈ Q.powersetCard 2) (ht : t ∈ Q.powersetCard 2)
    (M : Finset ℕ → Finset ℕ → ℝ) (hdis : Disjoint p t → 0 ≤ M p t) :
    ∑ _T ∈ ((Q.powersetCard 3).filter (fun T => p ⊆ T)).filter (fun T => t ⊆ T), M p t ≤
      M p t + (if t = p then ((Q.card - 3 : ℕ) : ℝ) * M p p else 0) := by
  by_cases he : t = p
  · subst t
    obtain ⟨hsub, h2⟩ := mem_powersetCard.mp hp
    rw [if_pos rfl, filter_filter]
    simp only [and_self, sum_const, nsmul_eq_mul, Pinning.card_triples hsub h2,
      Nat.cast_sub hQ]
    norm_num
    exact le_of_eq (by ring)
  rw [if_neg he, add_zero]
  by_cases hd : Disjoint p t
  · have hempty : ((Q.powersetCard 3).filter (fun T => p ⊆ T)).filter
        (fun T => t ⊆ T) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro T hT
      simp only [mem_filter, mem_powersetCard] at hT
      have hle := card_le_card (union_subset hT.1.2 hT.2)
      rw [card_union_of_disjoint hd, (mem_powersetCard.mp hp).2, (mem_powersetCard.mp ht).2,
        hT.1.1.2] at hle
      omega
    rw [hempty, sum_empty]
    exact hdis hd
  · rw [commonTriples hp ht (Ne.symm he) hd, sum_singleton]

private lemma gramRows (Q : Finset ℕ) (hQ : 3 ≤ Q.card)
    (M : Finset ℕ → Finset ℕ → ℝ)
    (hdis : ∀ p ∈ Q.powersetCard 2, ∀ t ∈ Q.powersetCard 2, Disjoint p t → 0 ≤ M p t) :
    ∑ T ∈ Q.powersetCard 3, ∑ p ∈ T.powersetCard 2, ∑ t ∈ T.powersetCard 2, M p t ≤
      (∑ p ∈ Q.powersetCard 2, ∑ t ∈ Q.powersetCard 2, M p t) +
        ((Q.card : ℝ) - 3) * ∑ p ∈ Q.powersetCard 2, M p p := by
  rw [pairRows Q (fun T p => ∑ t ∈ T.powersetCard 2, M p t),
    mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  calc
    _ = ∑ t ∈ Q.powersetCard 2, ∑ _T ∈ ((Q.powersetCard 3).filter
        (fun T => p ⊆ T)).filter (fun T => t ⊆ T), M p t := by
      apply sum_comm'
      intro T t
      simp only [mem_filter, mem_powersetCard]
      exact ⟨fun ⟨hT, ht, h2⟩ => ⟨⟨hT, ht⟩, ht.trans hT.1.1, h2⟩,
        fun ⟨⟨hT, ht⟩, _, h2⟩ => ⟨hT, ht, h2⟩⟩
    _ ≤ ∑ t ∈ Q.powersetCard 2,
        (M p t + if t = p then ((Q.card - 3 : ℕ) : ℝ) * M p p else 0) :=
      sum_le_sum fun t ht => entryBound hQ hp ht M (hdis p hp t ht)
    _ = _ := by simp [sum_add_distrib, hp, Nat.cast_sub hQ]

variable {X : Type u} [Fintype X]

private lemma expandGram (F : Finset ℕ → X → ℝ) (S : Finset (Finset ℕ)) :
    ∑ x, (∑ p ∈ S, F p x) ^ 2 = ∑ p ∈ S, ∑ t ∈ S, ∑ x, F p x * F t x := by
  simp_rw [sq, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun p _ => sum_comm

/-- The diagonal correction in the spare-count identity cancels the repeated
diagonal entries in the sum over triples. This gives the full-palette
quadratic inequality with the same factor two. -/
theorem paletteSum (Q : Finset ℕ) (hQ : 3 ≤ Q.card)
    (F : Finset ℕ → X → ℝ) (P : Finset ℕ → ℝ) (R : Finset ℕ → Finset ℕ → ℝ)
    (htriple : ∀ T ∈ Q.powersetCard 3, ∑ p ∈ T.powersetCard 2, R T p ≤
      2 * ∑ x, (∑ p ∈ T.powersetCard 2, F p x) ^ 2)
    (hcount : ∀ p ∈ Q.powersetCard 2,
      ∑ T ∈ (Q.powersetCard 3).filter (fun T => p ⊆ T), R T p =
        P p + 2 * ((Q.card : ℝ) - 3) * ∑ x, (F p x) ^ 2)
    (hdis : ∀ p ∈ Q.powersetCard 2, ∀ t ∈ Q.powersetCard 2,
      Disjoint p t → 0 ≤ ∑ x, F p x * F t x) :
    ∑ p ∈ Q.powersetCard 2, P p ≤ 2 * ∑ x, (∑ p ∈ Q.powersetCard 2, F p x) ^ 2 := by
  have hs := sum_le_sum htriple
  have hc := sum_congr rfl hcount
  rw [sum_add_distrib, ← mul_sum] at hc
  rw [pairRows Q R, hc, ← mul_sum] at hs
  simp_rw [expandGram F, sq] at hs
  have hg := gramRows Q hQ (fun p t => ∑ x, F p x * F t x) hdis
  rw [expandGram F]
  linarith only [hs, hg]

end Endpoint
