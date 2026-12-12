import Endpoint.External.AvoidanceProduct

/-! # Avoiding a finite family of dependent events

Each event depends on a set of coordinates (two islands). If for every event
the probabilities of the events sharing a coordinate with it, itself included,
sum to at most `1/8`, then conditioning an event on avoiding any subfamily of
the others at most doubles its probability (induction on the subfamily: first
avoid the events on disjoint coordinates, preserving the probability by
independence). Multiplying the successive avoidance probabilities gives
`P(avoid all) ≥ ∏ (1 - 2 P(E_k)) ≥ exp(-4 ∑ P(E_k))`.
-/

open Finset

namespace Endpoint.External.Avoidance

variable {ι α κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α] [Fintype κ] [DecidableEq κ]

/-- The sparsity hypothesis of the local lemma. -/
structure Local (S : ι → Finset α) (E : κ → (ι → α) → Prop) [∀ k, DecidablePred (E k)]
    (scope : κ → Finset ι) : Prop where
  nonempty : ∀ i, (S i).Nonempty
  scope_nonempty : ∀ k, (scope k).Nonempty
  depends : ∀ k, DependsOn (E k) (scope k)
  sparse : ∀ k, ∑ k' ∈ univ.filter (fun k' => ¬ Disjoint (scope k') (scope k)),
    prob S (E k') ≤ 1 / 8

/-- Avoid every event of `F`. -/
def avoid (E : κ → (ι → α) → Prop) (F : Finset κ) (ω : ι → α) : Prop := ∀ k ∈ F, ¬ E k ω

instance (E : κ → (ι → α) → Prop) [∀ k, DecidablePred (E k)] (F : Finset κ) :
    DecidablePred (avoid E F) := by
  intro ω; unfold avoid; infer_instance

omit [Fintype ι] [DecidableEq α] [Fintype κ] [DecidableEq κ] in
theorem avoid_depends (E : κ → (ι → α) → Prop) (scope : κ → Finset ι)
    (h : ∀ k, DependsOn (E k) (scope k)) (F : Finset κ) :
    DependsOn (avoid E F) (F.biUnion scope) := by
  intro ω ω' hω
  unfold avoid
  refine forall₂_congr fun k hk => not_congr (h k ω ω' fun i hi => hω i ?_)
  exact mem_biUnion.mpr ⟨k, hk, hi⟩

omit [DecidableEq α] in
private theorem prob_mono {S : ι → Finset α} {A B : (ι → α) → Prop} [DecidablePred A]
    [DecidablePred B] (hAB : ∀ ω, A ω → B ω) : prob S A ≤ prob S B := by
  unfold prob
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast card_le_card (monotone_filter_right _ fun ω _ => hAB ω)

omit [DecidableEq α] in
private theorem prob_congr {S : ι → Finset α} {A B : (ι → α) → Prop} [DecidablePred A]
    [DecidablePred B] (hAB : ∀ ω, A ω ↔ B ω) : prob S A = prob S B :=
  le_antisymm (prob_mono fun ω => (hAB ω).1) (prob_mono fun ω => (hAB ω).2)

omit [DecidableEq α] in
private theorem prob_split (S : ι → Finset α) (A B : (ι → α) → Prop) [DecidablePred A]
    [DecidablePred B] :
    prob S A = prob S (fun ω => A ω ∧ B ω) + prob S (fun ω => A ω ∧ ¬ B ω) := by
  unfold prob
  rw [← add_div, ← Nat.cast_add, ← filter_filter, ← filter_filter,
    card_filter_add_card_filter_not]

omit [DecidableEq α] in
private theorem prob_true (S : ι → Finset α) (hne : ∀ i, (S i).Nonempty) :
    prob S (fun _ => True) = 1 := by
  unfold prob
  rw [filter_true_of_mem (fun _ _ => trivial)]
  have : ((space S).card : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.piFinset_nonempty.mpr hne).card_pos.ne'
  exact div_self this

/-- Union bound over the events of `G` met by an outcome in `B`. -/
private theorem prob_union_le (S : ι → Finset α) (E : κ → (ι → α) → Prop)
    [∀ k, DecidablePred (E k)] (B : (ι → α) → Prop) [DecidablePred B] (G : Finset κ) :
    prob S (fun ω => B ω ∧ ¬ avoid E G ω) ≤ ∑ j ∈ G, prob S (fun ω => E j ω ∧ B ω) := by
  unfold prob
  rw [← sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← Nat.cast_sum]
  refine Nat.cast_le.mpr (le_trans (card_le_card ?_) card_biUnion_le)
  intro ω hω
  rw [mem_filter] at hω
  obtain ⟨hs, hB, hav⟩ := hω
  simp only [avoid, not_forall, not_not] at hav
  obtain ⟨j, hj, hE⟩ := hav
  exact mem_biUnion.mpr ⟨j, hj, mem_filter.mpr ⟨hs, hE, hB⟩⟩

/-- The doubling bound, by strong induction on the size of the avoided family. -/
private theorem conditional_le_aux {S : ι → Finset α} {E : κ → (ι → α) → Prop}
    [∀ k, DecidablePred (E k)] {scope : κ → Finset ι} (h : Local S E scope) :
    ∀ (n : ℕ) (F : Finset κ), F.card = n → ∀ k ∉ F,
      prob S (fun ω => E k ω ∧ avoid E F ω) ≤ 2 * prob S (E k) * prob S (avoid E F) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro F hF k hk
  set F1 := F.filter (fun j => Disjoint (scope j) (scope k)) with hF1
  set F2 := F.filter (fun j => ¬ Disjoint (scope j) (scope k)) with hF2
  -- Drop the events sharing a coordinate with `E k`, then use independence.
  have h1 : prob S (fun ω => E k ω ∧ avoid E F ω) ≤ prob S (E k) * prob S (avoid E F1) := by
    calc prob S (fun ω => E k ω ∧ avoid E F ω)
        ≤ prob S (fun ω => E k ω ∧ avoid E F1 ω) :=
          prob_mono fun ω ⟨hE, hav⟩ => ⟨hE, fun j hj => hav j (mem_filter.mp hj).1⟩
      _ = prob S (E k) * prob S (avoid E F1) := by
          refine indep S h.nonempty _ _ (h.depends k) (avoid_depends E scope h.depends F1) ?_
          rw [disjoint_biUnion_right]
          intro j hj
          exact (mem_filter.mp hj).2.symm
  -- Avoiding the remaining events costs at most a factor `3/4`
  -- (induction hypothesis and the union bound).
  have hsum : ∑ j ∈ F2, prob S (E j) ≤ 1 / 8 := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ => prob_nonneg S (E j))
      (h.sparse k)
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩
  have h2 : 3 / 4 * prob S (avoid E F1) ≤ prob S (avoid E F) := by
    have hsplit := prob_split S (avoid E F1) (avoid E F2)
    have hA : prob S (fun ω => avoid E F1 ω ∧ avoid E F2 ω) ≤ prob S (avoid E F) := by
      refine prob_mono fun ω ⟨h1, h2⟩ j hj => ?_
      by_cases hd : Disjoint (scope j) (scope k)
      · exact h1 j (mem_filter.mpr ⟨hj, hd⟩)
      · exact h2 j (mem_filter.mpr ⟨hj, hd⟩)
    have hB : prob S (fun ω => avoid E F1 ω ∧ ¬ avoid E F2 ω) ≤
        ∑ j ∈ F2, 2 * prob S (E j) * prob S (avoid E F1) := by
      refine le_trans (prob_union_le S E (avoid E F1) F2) (sum_le_sum fun j hj => ?_)
      have hjF : j ∈ F := (mem_filter.mp hj).1
      have hjF1 : j ∉ F1 := fun hj1 => (mem_filter.mp hj).2 (mem_filter.mp hj1).2
      have hlt : F1.card < n := by
        rw [← hF]
        exact card_lt_card ⟨filter_subset _ _, fun hsub => hjF1 (hsub hjF)⟩
      exact ih _ hlt F1 rfl j hjF1
    rw [← sum_mul, ← mul_sum] at hB
    have hp := prob_nonneg S (avoid E F1)
    nlinarith
  have hpk := prob_nonneg S (E k)
  have hpF := prob_nonneg S (avoid E F)
  nlinarith [mul_le_mul_of_nonneg_left h2 hpk]

/-- Conditioning on avoiding other events at most doubles a probability. -/
theorem conditional_le {S : ι → Finset α} {E : κ → (ι → α) → Prop} [∀ k, DecidablePred (E k)]
    {scope : κ → Finset ι} (h : Local S E scope) (k : κ) (F : Finset κ) (hk : k ∉ F) :
    prob S (fun ω => E k ω ∧ avoid E F ω) ≤ 2 * prob S (E k) * prob S (avoid E F) := by
  exact conditional_le_aux h _ F rfl k hk

/-- One more avoided event costs a factor `1 - 2 P(E k)`. -/
private theorem avoid_insert_ge {S : ι → Finset α} {E : κ → (ι → α) → Prop}
    [∀ k, DecidablePred (E k)] {scope : κ → Finset ι} (h : Local S E scope) {k : κ}
    {F : Finset κ} (hk : k ∉ F) :
    (1 - 2 * prob S (E k)) * prob S (avoid E F) ≤ prob S (avoid E (insert k F)) := by
  have hs := prob_split S (avoid E F) (E k)
  have hc := conditional_le h k F hk
  have heq : prob S (fun ω => avoid E F ω ∧ ¬ E k ω) = prob S (avoid E (insert k F)) :=
    prob_congr fun ω => by simp only [avoid, forall_mem_insert]; exact and_comm
  have heq2 : prob S (fun ω => avoid E F ω ∧ E k ω) = prob S (fun ω => E k ω ∧ avoid E F ω) :=
    prob_congr fun ω => and_comm
  linarith

omit [DecidableEq α] in
private theorem prob_avoid_empty {S : ι → Finset α} (hne : ∀ i, (S i).Nonempty)
    (E : κ → (ι → α) → Prop) [∀ k, DecidablePred (E k)] :
    prob S (avoid E ∅) = 1 := by
  rw [prob_congr (B := fun _ => True) (fun ω => by simp [avoid]), prob_true S hne]

omit [DecidableEq κ] [DecidableEq α] in
/-- An event with nonempty scope lies in its own sparse sum. -/
private theorem small_of_scope_nonempty {S : ι → Finset α} {E : κ → (ι → α) → Prop}
    [∀ k, DecidablePred (E k)] {scope : κ → Finset ι} (h : Local S E scope) {k : κ}
    (hk : (scope k).Nonempty) : prob S (E k) ≤ 1 / 8 := by
  refine le_trans (single_le_sum (fun j _ => prob_nonneg S (E j)) ?_) (h.sparse k)
  refine mem_filter.mpr ⟨mem_univ k, ?_⟩
  rw [not_disjoint_iff_nonempty_inter, inter_self]
  exact hk

private theorem avoid_pos_of_small {S : ι → Finset α} {E : κ → (ι → α) → Prop}
    [∀ k, DecidablePred (E k)] {scope : κ → Finset ι} (h : Local S E scope)
    (hsmall : ∀ k, prob S (E k) ≤ 1 / 8) (F : Finset κ) : 0 < prob S (avoid E F) := by
  induction F using Finset.induction_on with
  | empty => rw [prob_avoid_empty h.nonempty]; norm_num
  | insert k F hk ih =>
    have h1 := avoid_insert_ge h hk
    have h2 := hsmall k
    nlinarith

private theorem avoid_ge_of_small {S : ι → Finset α} {E : κ → (ι → α) → Prop}
    [∀ k, DecidablePred (E k)] {scope : κ → Finset ι} (h : Local S E scope)
    (hsmall : ∀ k, prob S (E k) ≤ 1 / 8) (F : Finset κ) :
    ∏ k ∈ F, (1 - 2 * prob S (E k)) ≤ prob S (avoid E F) := by
  induction F using Finset.induction_on with
  | empty => rw [prob_avoid_empty h.nonempty, prod_empty]
  | insert k F hk ih =>
    rw [prod_insert hk]
    have h1 := avoid_insert_ge h hk
    have h2 := hsmall k
    have h3 : 0 ≤ 1 - 2 * prob S (E k) := by linarith
    exact le_trans (mul_le_mul_of_nonneg_left ih h3) h1

private theorem exp_le_of_small {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1 / 8) :
    Real.exp (-4 * p) ≤ 1 - 2 * p := by
  have ha := Real.add_one_le_exp (4 * p)
  have hb : Real.exp (-4 * p) * Real.exp (4 * p) = 1 := by
    rw [← Real.exp_add]; simp
  have hc := Real.exp_pos (-4 * p)
  nlinarith [mul_le_mul_of_nonneg_left ha hc.le]

private theorem avoid_exp_of_small {S : ι → Finset α} {E : κ → (ι → α) → Prop}
    [∀ k, DecidablePred (E k)] {scope : κ → Finset ι} (h : Local S E scope)
    (hsmall : ∀ k, prob S (E k) ≤ 1 / 8) :
    Real.exp (-4 * ∑ k, prob S (E k)) ≤ prob S (avoid E univ) := by
  rw [mul_sum, Real.exp_sum]
  refine le_trans (prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun k _ => ?_)
    (avoid_ge_of_small h hsmall univ)
  exact exp_le_of_small (prob_nonneg S (E k)) (hsmall k)

/- Every event has nonempty scope (`Local.scope_nonempty`; in the paper each
event depends on two islands), so it lies in its own sparse sum and has
probability at most `1/8` (`small_of_scope_nonempty`). Without that field an
always-occurring event with empty scope would satisfy the other conditions. -/

/-- Every avoidance event has positive probability. -/
theorem avoid_pos {S : ι → Finset α} {E : κ → (ι → α) → Prop} [∀ k, DecidablePred (E k)]
    {scope : κ → Finset ι} (h : Local S E scope) (F : Finset κ) : 0 < prob S (avoid E F) := by
  exact avoid_pos_of_small h (fun k => small_of_scope_nonempty h (h.scope_nonempty k)) F

/-- The product of the successive avoidance probabilities. -/
theorem avoid_all_ge {S : ι → Finset α} {E : κ → (ι → α) → Prop} [∀ k, DecidablePred (E k)]
    {scope : κ → Finset ι} (h : Local S E scope) :
    ∏ k, (1 - 2 * prob S (E k)) ≤ prob S (avoid E univ) := by
  exact avoid_ge_of_small h (fun k => small_of_scope_nonempty h (h.scope_nonempty k)) univ

/-- Exponential form of the avoidance probability. -/
theorem avoid_all_exp {S : ι → Finset α} {E : κ → (ι → α) → Prop} [∀ k, DecidablePred (E k)]
    {scope : κ → Finset ι} (h : Local S E scope) :
    Real.exp (-4 * ∑ k, prob S (E k)) ≤ prob S (avoid E univ) := by
  exact avoid_exp_of_small h (fun k => small_of_scope_nonempty h (h.scope_nonempty k))

end Endpoint.External.Avoidance
