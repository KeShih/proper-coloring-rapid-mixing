import ClassBounds

/-!
# Deleting vertices with a matching of exceptional operators

The hypotheses are the exact decomposition according to the component of
a vertex, the combinatorial counts, and the two coefficient estimates.
The cutoff in the long tail is 61. The ratio estimates are simultaneous.
-/

open Finset
noncomputable section
namespace Rising.Polymer.Gas

variable {V P : Type*} {G : Gas V P} {p : P} {m : ℕ}

theorem rank_decay (hw : ‖G.w p‖ ≤ (9*disk/16)^m) :
    ‖G.w p‖ ≤ (7/10*((87/100)/growth))^m :=
  hw.trans (pow_le_pow_left₀ (by norm_num [disk]) (by norm_num [disk,growth]) _)

theorem rank_sum (S : Finset P) (edges : P → ℕ)
    (sizes : ∀ p ∈ S, 31 ≤ edges p ∧ (G.supp p).card ≤ edges p)
    (cyc : ∀ p ∈ S, edges p < 61 → ‖G.w p‖ ≤ 2*(disk/2)^(edges p))
    (large : ∀ p ∈ S, 61 ≤ edges p → ‖G.w p‖ ≤ (9*disk/16)^(edges p))
    (count : ∀ m, ((S.filter fun p => edges p = m).card : ℝ) ≤ growth ^ m) :
    ∑ p ∈ S, G.price (7/10) p ≤ 1/100 := by
  have cnt (U : Finset P) (hs : U ⊆ S) (m : ℕ) :
      ((U.filter fun p => edges p = m).card:ℝ) ≤ growth^m := by
    apply le_trans _ (count m)
    exact_mod_cast card_le_card (filter_subset_filter _ hs)
  have h1 : (∑ p ∈ S with edges p < 61, G.price (7/10) p) ≤
      (7/10:ℝ)*(4/5)^31/(1-4/5) := by
    refine tail_sum _ edges _ _ (by norm_num) (by norm_num) ?_ ?_
      (cnt _ (filter_subset _ _))
    · intro p hp
      have hs := sizes p (mem_filter.mp hp).1
      omega
    · intro p hp
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      exact middle_cycle (sizes p hp).1 (cyc p hp he)
  have h2 : (∑ p ∈ S with ¬edges p < 61, G.price (7/10) p) ≤
      (7/10:ℝ)*(87/100)^61/(1-87/100) := by
    refine tail_sum _ edges _ _ (by norm_num) (by norm_num) ?_ ?_
      (cnt _ (filter_subset _ _))
    · intro p hp
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      have hs := sizes p hp
      omega
    · intro p hp
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      exact rank_decay (large p hp (by omega))
  rw [← sum_filter_add_sum_filter_not S (fun p => edges p < 61)]
  exact (add_le_add h1 h2).trans (by norm_num)

variable [DecidableEq V]

structure RankEstimates (G : Gas V P) (edges : P → ℕ) : Prop where
  base : G.Z ∅ = 1
  expand : ∀ A, ∀ i ∈ A, G.Z A = G.Z (A.erase i) +
    (∑ p ∈ G.through A i G.long, G.term A p) +
    ∑ p ∈ G.through A i G.short, G.term A p
  unique : ∀ p ∈ G.short, ∀ r ∈ G.short, ∀ j ∈ G.supp p, j ∈ G.supp r → p = r
  sizes : ∀ p ∈ G.long, 31 ≤ edges p ∧ (G.supp p).card ≤ edges p
  middle : ∀ p ∈ G.long, edges p < 61 → ‖G.w p‖ ≤ 2*(disk/2)^(edges p)
  large : ∀ p ∈ G.long, 61 ≤ edges p → ‖G.w p‖ ≤ (9*disk/16)^(edges p)
  count : ∀ A i m, (((G.through A i G.long).filter fun p => edges p = m).card : ℝ) ≤ growth ^ m
  cycle : ∀ p ∈ G.short, 3 ≤ edges p ∧ (G.supp p).card = edges p ∧
    ‖G.w p‖ * (2:ℝ)^(edges p-1) ≤ disk^(edges p)

variable {edges : P → ℕ}

theorem RankEstimates.rules (h : G.RankEstimates edges) : G.Rules := by
  refine ⟨h.base,h.expand,h.unique,?_,?_⟩
  · exact fun A i => rank_sum _ edges (fun p hp => h.sizes p (mem_filter.mp hp).1)
      (fun p hp => h.middle p (mem_filter.mp hp).1)
      (fun p hp => h.large p (mem_filter.mp hp).1) (h.count A i)
  · intro p hp
    obtain ⟨hm,hv,hw⟩ := h.cycle p hp
    exact cycle_price hm hv hw

theorem RankEstimates.zero_free (h : G.RankEstimates edges) (A : Finset V) :
    G.Z A ≠ 0 ∧ ∀ T ⊆ A, (7/10 : ℝ)^T.card * ‖G.Z (A \ T)‖ ≤ ‖G.Z A‖ :=
  ⟨h.rules.zero_free A,fun _ ht => h.rules.deletion ht⟩

end Rising.Polymer.Gas
end


