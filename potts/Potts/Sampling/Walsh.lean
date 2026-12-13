import Potts.Sampling.Defs
import Potts.Forest.Basic

/-! # The threshold forest update realizes the forest generator (unit masses)

For one instance `(H, L)`, a state `x` and labels `(a, b)`:

* averaging the Walsh character of the parity-chosen trees over the coins
  gives the indicator that the mode `S` avoids the small trees
  (`coin_average`), so `refresh` keeps exactly the modes avoiding them
  (`refresh_eq`);
* the threshold law has tails `P(k ≥ m) = 1/m` (`sum_thr_tail`), hence
  `Σ_k thr k (f x - refresh k) = pairOp` at unit masses
  (`threshold_identity`), the multiplier being `1 / min_{D ∈ S} |D|`;
* summing over the ordered pairs below `2^r` gives twice the generator
  (`sum_pairOp_fin`): the diagonal pairs do nothing and `(a,b)`, `(b,a)`
  act alike.
-/

open Finset ColoringFiveQuarters

namespace Potts.Sampling

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem thr_nonneg {N k : ℕ} (hk : 1 ≤ k) : 0 ≤ thr N k := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold thr
  split_ifs
  · rw [sub_nonneg]
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  · rw [sub_zero]
    positivity

/-- Tails of the threshold law, by induction on the distance `N - m`. -/
private theorem sum_thr_tail_aux (N : ℕ) :
    ∀ j m : ℕ, 1 ≤ m → m + j = N → ∑ k ∈ Icc m N, thr N k = 1 / (m : ℝ) := by
  intro j
  induction j with
  | zero =>
    intro m _ hmN
    subst hmN
    simp [thr]
  | succ j ih =>
    intro m hm hmN
    have hset : Icc m N = insert m (Icc (m + 1) N) := by
      ext k
      simp only [mem_Icc, mem_insert]
      omega
    have hnot : m ∉ Icc (m + 1) N := by simp
    rw [hset, sum_insert hnot, ih (m + 1) (by omega) (by omega)]
    have hlt : m < N := by omega
    simp only [thr, if_pos hlt]
    push_cast
    ring

/-- Tails of the threshold law. -/
theorem sum_thr_tail {N m : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N) :
    ∑ k ∈ Icc m N, thr N k = 1 / (m : ℝ) :=
  sum_thr_tail_aux N (N - m) m hm (by omega)

theorem sum_thr {N : ℕ} (hN : 1 ≤ N) : ∑ k ∈ Icc 1 N, thr N k = 1 := by
  rw [sum_thr_tail le_rfl hN]
  simp

section Instance

variable (H : SimpleGraph V) [DecidableRel H.Adj] (L : V → Finset ℕ)

set_option linter.unusedSectionVars false in
theorem chosen_subset (x : V → ℕ) (a b k : ℕ) (c : V → Bool) :
    chosen H L x a b k c ⊆ trees H L x a b :=
  (filter_subset _ _).trans (filter_subset _ _)

variable {H L}

/-- `(-1)` to the number of elements satisfying `P`, as a product of signs. -/
private theorem neg_one_pow_card_filter {β : Type*} (s : Finset β) (P : β → Prop)
    [DecidablePred P] :
    ((-1 : ℝ) ^ (s.filter P).card) = ∏ b ∈ s, if P b then -1 else 1 := by
  rw [← Finset.prod_filter, Finset.prod_const]

private theorem ite_odd (m : ℕ) : (if Odd m then (-1 : ℝ) else 1) = (-1) ^ m := by
  rcases Nat.even_or_odd m with h | h
  · rw [if_neg (Nat.not_odd_iff_even.mpr h), h.neg_one_pow]
  · rw [if_pos h, h.neg_one_pow]

/-- The character of the chosen trees is a product of coin signs over the union of
the small trees of the mode. -/
private theorem chi_chosen {x : V → ℕ} {a b : ℕ} {S : Finset (Finset V)}
    (hS : S ⊆ trees H L x a b) (k : ℕ) (c : V → Bool) :
    chi S (chosen H L x a b k c) =
      ∏ v ∈ (S ∩ small H L x a b k).biUnion id, if c v = true then -1 else 1 := by
  have hdisj : ((S ∩ small H L x a b k : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint
      id := by
    intro D hD E hE hne
    have hD' : D ∈ S := (mem_inter.mp (mem_coe.mp hD)).1
    have hE' : E ∈ S := (mem_inter.mp (mem_coe.mp hE)).1
    exact trees_disjoint (hS hD') (hS hE') hne
  rw [prod_biUnion hdisj, chi, chosen, inter_filter, neg_one_pow_card_filter]
  refine prod_congr rfl fun D _ => ?_
  rw [ite_odd, neg_one_pow_card_filter]
  rfl

/-- Averaging a character over the coins. -/
theorem coin_average {x : V → ℕ} {a b : ℕ} {S : Finset (Finset V)}
    (hS : S ⊆ trees H L x a b) (k : ℕ) :
    (∑ c : V → Bool, chi S (chosen H L x a b k c)) / 2 ^ Fintype.card V =
      if Disjoint S (small H L x a b k) then 1 else 0 := by
  set U := (S ∩ small H L x a b k).biUnion id with hU
  have hsum : ∑ c : V → Bool, chi S (chosen H L x a b k c) =
      ∏ v : V, (if v ∈ U then (0 : ℝ) else 2) := by
    let h : V → Bool → ℝ := fun v j => if v ∈ U then (if j = true then (-1 : ℝ) else 1) else 1
    have e1 : ∀ c : V → Bool, chi S (chosen H L x a b k c) = ∏ v, h v (c v) := by
      intro c
      rw [chi_chosen hS k c, ← Fintype.prod_ite_mem U]
    rw [Fintype.sum_congr _ _ e1,
      show (∑ c : V → Bool, ∏ v, h v (c v)) = ∏ v, ∑ j, h v j from (Fintype.prod_sum h).symm]
    refine prod_congr rfl fun v _ => ?_
    rw [Fintype.sum_bool]
    by_cases hv : v ∈ U
    · simp only [h, hv, if_true]
      norm_num
    · simp only [h, hv, if_false]
      norm_num
  have hU0 : U = ∅ ↔ Disjoint S (small H L x a b k) := by
    rw [disjoint_iff_inter_eq_empty]
    constructor
    · intro h
      by_contra hne
      obtain ⟨D, hD⟩ := nonempty_iff_ne_empty.mpr hne
      obtain ⟨v, hv⟩ := (mem_trees_spec (hS (mem_inter.mp hD).1)).1
      have : v ∈ U := mem_biUnion.mpr ⟨D, hD, hv⟩
      rw [h] at this
      exact notMem_empty v this
    · intro h
      rw [hU, h, biUnion_empty]
  rw [hsum]
  by_cases hd : Disjoint S (small H L x a b k)
  · rw [if_pos hd, hU0.mpr hd]
    simp
  · rw [if_neg hd]
    obtain ⟨v, hv⟩ := nonempty_iff_ne_empty.mpr (fun h => hd (hU0.mp h))
    rw [prod_eq_zero (mem_univ v) (by simp [hv]), zero_div]

variable (H L)

/-- The refresh keeps the Walsh modes that avoid the small trees. -/
theorem refresh_eq (f : (V → ℕ) → ℝ) (x : V → ℕ) (a b k : ℕ) :
    refresh H L f x a b k =
      ∑ S ∈ (trees H L x a b).powerset,
        if Disjoint S (small H L x a b k) then hat H L f x a b S else 0 := by
  unfold refresh
  have e1 : ∀ c : V → Bool, f (flip x a b (chosen H L x a b k c)) =
      ∑ S ∈ (trees H L x a b).powerset, chi S (chosen H L x a b k c) * hat H L f x a b S :=
    fun c => flip_inversion f (chosen_subset H L x a b k c)
  rw [Fintype.sum_congr _ _ e1, sum_comm, sum_div]
  refine sum_congr rfl fun S hS => ?_
  rw [← sum_mul, mul_div_right_comm, coin_average (mem_powerset.mp hS) k]
  split_ifs <;> simp

set_option linter.unusedSectionVars false in
/-- Diagonal pairs do not move. -/
theorem refresh_self (f : (V → ℕ) → ℝ) (x : V → ℕ) (a k : ℕ) :
    refresh H L f x a a k = f x := by
  have hflip : ∀ T : Finset (Finset V), flip x a a T = x := by
    intro T
    funext i
    simp [flip, Equiv.swap_self]
  unfold refresh
  simp only [hflip, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul]
  push_cast
  field_simp

omit [Fintype V] [DecidableEq V] in
/-- Unit masses make `mmin` the least cardinality in the mode. -/
private theorem mmin_one {S : Finset (Finset V)} (hS : S.Nonempty) :
    ∃ D₀ ∈ S, mmin (fun _ => (1 : ℝ)) S = (D₀.card : ℝ) ∧ ∀ D ∈ S, D₀.card ≤ D.card := by
  have hmass : ∀ D : Finset V, mass (fun _ => (1 : ℝ)) D = (D.card : ℝ) := by
    intro D
    simp [mass]
  obtain ⟨D₀, hD₀, he⟩ := exists_mem_eq_inf' hS (mass (fun _ => (1 : ℝ)))
  refine ⟨D₀, hD₀, by rw [mmin, dif_pos hS, he, hmass], fun D hD => ?_⟩
  have h := inf'_le (mass (fun _ => (1 : ℝ))) hD
  rw [he, hmass, hmass] at h
  exact_mod_cast h

/-- The threshold weight of the modes meeting the small trees is the multiplier. -/
private theorem sum_thr_mode {N : ℕ} (hN : Fintype.card V < N) {x : V → ℕ} {a b : ℕ}
    {S : Finset (Finset V)} (hS : S ⊆ trees H L x a b) :
    ∑ k ∈ Icc 1 N, (if Disjoint S (small H L x a b k) then 0 else thr N k) =
      1 / mmin (fun _ => (1 : ℝ)) S := by
  rcases S.eq_empty_or_nonempty with h0 | hne
  · subst h0
    simp [mmin]
  · obtain ⟨D₀, hD₀, hm, hmin⟩ := mmin_one hne
    have hD₀t := hS hD₀
    have hm1 : 1 ≤ D₀.card := card_pos.mpr (mem_trees_spec hD₀t).1
    have hmN : D₀.card ≤ N := (card_le_univ D₀).trans hN.le
    have hiff : ∀ k, ¬ Disjoint S (small H L x a b k) ↔ D₀.card ≤ k := by
      intro k
      rw [not_disjoint_iff]
      constructor
      · rintro ⟨D, hD, hDs⟩
        exact (hmin D hD).trans (mem_filter.mp hDs).2
      · intro hk
        exact ⟨D₀, hD₀, mem_filter.mpr ⟨hD₀t, hk⟩⟩
    have e1 : ∑ k ∈ Icc 1 N, (if Disjoint S (small H L x a b k) then 0 else thr N k) =
        ∑ k ∈ Icc 1 N, (if D₀.card ≤ k then thr N k else 0) := by
      refine sum_congr rfl fun k _ => ?_
      by_cases hk : D₀.card ≤ k
      · rw [if_pos hk, if_neg ((hiff k).mpr hk)]
      · rw [if_neg hk, if_pos (by by_contra h; exact hk ((hiff k).mp h))]
    have hset : (Icc 1 N).filter (fun k => D₀.card ≤ k) = Icc D₀.card N := by
      ext k
      simp only [mem_filter, mem_Icc]
      omega
    rw [e1, ← sum_filter, hset, sum_thr_tail hm1 hmN, hm]

/-- The threshold mixture of refreshes is the pair operator at unit masses. -/
theorem threshold_identity {N : ℕ} (hN : Fintype.card V < N) (f : (V → ℕ) → ℝ)
    (x : V → ℕ) (a b : ℕ) :
    ∑ k ∈ Icc 1 N, thr N k * (f x - refresh H L f x a b k) =
      pairOp H L (fun _ => 1) f x a b := by
  have hfx : f x = ∑ S ∈ (trees H L x a b).powerset, hat H L f x a b S := by
    have h := flip_inversion (H := H) (L := L) (x := x) (a := a) (b := b) f (empty_subset _)
    rw [flip_empty] at h
    rw [h]
    refine sum_congr rfl fun S _ => ?_
    simp [chi]
  have hdiff : ∀ k, f x - refresh H L f x a b k =
      ∑ S ∈ (trees H L x a b).powerset,
        if Disjoint S (small H L x a b k) then 0 else hat H L f x a b S := by
    intro k
    rw [refresh_eq, hfx, ← sum_sub_distrib]
    refine sum_congr rfl fun S _ => ?_
    split_ifs <;> ring
  simp_rw [hdiff, mul_sum]
  rw [sum_comm]
  unfold pairOp
  refine sum_congr rfl fun S hS => ?_
  rw [div_eq_mul_one_div, mul_comm, ← sum_thr_mode H L hN (mem_powerset.mp hS), sum_mul]
  refine sum_congr rfl fun k _ => ?_
  split_ifs <;> ring

theorem pairOp_comm (w : V → ℝ) (f : (V → ℕ) → ℝ) (x : V → ℕ) (a b : ℕ) :
    pairOp H L w f x a b = pairOp H L w f x b a := by
  have hflip : ∀ T : Finset (Finset V), flip x a b T = flip x b a T := by
    intro T
    funext i
    simp [flip, Equiv.swap_comm]
  have hhat : ∀ S, hat H L f x a b S = hat H L f x b a S := by
    intro S
    unfold hat
    simp only [hflip]
    rw [trees_comm x a b]
  unfold pairOp
  simp only [hhat]
  rw [trees_comm x a b]

/-- The diagonal pair operator vanishes. -/
private theorem pairOp_self (f : (V → ℕ) → ℝ) (x : V → ℕ) (a : ℕ) :
    pairOp H L (fun _ => 1) f x a a = 0 := by
  rw [← threshold_identity H L (N := Fintype.card V + 1) (Nat.lt_succ_self _)]
  simp [refresh_self]

/-- A pair with a label outside the palette has no trees, so its operator vanishes. -/
private theorem pairOp_of_not_mem (w : V → ℝ) (f : (V → ℕ) → ℝ) (x : V → ℕ) {a b : ℕ}
    (h : a ∉ palette L ∨ b ∉ palette L) : pairOp H L w f x a b = 0 := by
  unfold pairOp
  rw [trees_eq_empty_of_not_mem h, powerset_empty, sum_singleton]
  simp [mmin]

/-- Ordered pairs below `2^r` give twice the generator. -/
theorem sum_pairOp_fin {r : ℕ} (hL : palette L ⊆ range (2 ^ r)) (f : (V → ℕ) → ℝ)
    (x : V → ℕ) :
    ∑ a : Fin (2 ^ r), ∑ b : Fin (2 ^ r), pairOp H L (fun _ => 1) f x a b =
      2 * gen H L (fun _ => 1) f x := by
  set F : ℕ → ℕ → ℝ := fun a b => pairOp H L (fun _ => 1) f x a b with hF
  set R := range (2 ^ r)
  have h1 : ∑ a : Fin (2 ^ r), ∑ b : Fin (2 ^ r), pairOp H L (fun _ => 1) f x a b =
      ∑ a ∈ R, ∑ b ∈ R, F a b := by
    rw [← Fin.sum_univ_eq_sum_range (fun a => ∑ b ∈ R, F a b)]
    refine Fintype.sum_congr _ _ fun a => ?_
    rw [← Fin.sum_univ_eq_sum_range (fun b => F a b)]
  -- Split every term by trichotomy.
  have hsplit : ∀ a b, F a b = (if a < b then F a b else 0) + (if b < a then F a b else 0) +
      (if a = b then F a b else 0) := by
    intro a b
    rcases lt_trichotomy a b with h | h | h
    · simp [h, h.ne, not_lt.mpr h.le]
    · simp [h]
    · simp [h, h.ne', not_lt.mpr h.le]
  have hdiag : ∑ a ∈ R, ∑ b ∈ R, (if a = b then F a b else 0) = 0 := by
    refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_
    split_ifs with h
    · subst h
      exact pairOp_self H L f x a
    · rfl
  have hswap : ∑ a ∈ R, ∑ b ∈ R, (if b < a then F a b else 0) =
      ∑ a ∈ R, ∑ b ∈ R, (if a < b then F a b else 0) := by
    rw [sum_comm]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    split_ifs
    · exact pairOp_comm H L _ f x b a
    · rfl
  have hpairs : ∑ a ∈ R, ∑ b ∈ R, (if a < b then F a b else 0) =
      gen H L (fun _ => 1) f x := by
    unfold gen
    rw [← sum_product' (f := fun a b => if a < b then F a b else 0), ← sum_filter]
    symm
    refine sum_subset ?_ ?_
    · intro q hq
      obtain ⟨hq1, hq2⟩ := mem_filter.mp hq
      obtain ⟨ha, hb⟩ := mem_product.mp hq1
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hL ha, hL hb⟩, hq2⟩
    · intro q hq hnq
      have hlt := (mem_filter.mp hq).2
      have hnot : q.1 ∉ palette L ∨ q.2 ∉ palette L := by
        by_contra h
        push Not at h
        exact hnq (mem_filter.mpr ⟨mem_product.mpr h, hlt⟩)
      exact pairOp_of_not_mem H L _ f x hnot
  rw [h1]
  have e2 : ∑ a ∈ R, ∑ b ∈ R, F a b =
      ∑ a ∈ R, ∑ b ∈ R, (if a < b then F a b else 0) +
        ∑ a ∈ R, ∑ b ∈ R, (if b < a then F a b else 0) +
        ∑ a ∈ R, ∑ b ∈ R, (if a = b then F a b else 0) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun b _ => hsplit a b
  rw [e2, hdiag, hswap, hpairs]
  ring

end Instance

end

end Potts.Sampling
