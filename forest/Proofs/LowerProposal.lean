import Proofs.LowerWeights

/-! Jerrum's proposal chain on proper colorings satisfies the same local model. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset Function
namespace Forest.Low

variable {n q : ℕ} {G : Graph n} {x y z : Coloring n q}

def next (G : Graph n) (x : Coloring n q) (i : Fin n) (a : Fin q) : Coloring n q :=
  if mono G (update x i a) = 0 then update x i a else x

theorem proper_iff : 0 < pottsWeight G q 0 x ↔ mono G x = 0 := by
  unfold pottsWeight
  constructor
  · intro h
    by_contra hc
    rw [zero_pow hc] at h
    exact lt_irrefl _ h
  · intro h; rw [h]; simp

theorem next_proper (hx : mono G x = 0) (i : Fin n) (a : Fin q) : mono G (next G x i a) = 0 := by
  unfold next; split_ifs with h; exacts [h, hx]

theorem step_eq (G : Graph n) (x y : Coloring n q) :
    proposalStep G q x y = (∑ i, ∑ a, if next G x i a = y then (1:ℝ) else 0) / ((n:ℝ)*q) := rfl

theorem op_step (G : Graph n) (f : Weight n q) (x : Coloring n q) :
    op (proposalStep G q) f x = (∑ i, ∑ a, f (next G x i a)) / ((n:ℝ)*q) := by
  simp only [op, step_eq, div_mul_eq_mul_div, ← sum_div]
  congr 1
  simp only [sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun a _ => by simp

theorem next_symm (hy : mono G y = 0) (hxy : x ≠ y)
    (i : Fin n) (a : Fin q) : next G x i a = y ↔ a = y i ∧ ∀ j, j ≠ i → x j = y j := by
  unfold next
  constructor
  · intro h
    split_ifs at h with h1
    · refine ⟨by rw [← h, update_self], fun j hj => by rw [← h, update_of_ne hj]⟩
    · exact absurd h hxy
  · rintro ⟨rfl, h⟩
    have e : update x i (y i) = y := by
      funext j
      by_cases hj : j = i
      · subst hj; rw [update_self]
      · rw [update_of_ne hj, h j hj]
    rw [e, if_pos hy]

theorem hd_update_le (x : Coloring n q) (i : Fin n) (a : Fin q) : hd x (update x i a) ≤ 1 := by
  have : (univ.filter fun j => x j ≠ update x i a j) ⊆ {i} := by
    intro j hj
    rw [mem_singleton]
    by_contra hc
    exact (mem_filter.mp hj).2 (update_of_ne hc _ _).symm
  unfold hd
  exact_mod_cast (card_le_card this).trans_eq (card_singleton i)

theorem hd_updates (x y : Coloring n q) (i : Fin n) (a : Fin q) :
    hd (update x i a) (update y i a) ≤ hd x y := by
  unfold hd
  refine Nat.cast_le.mpr (card_le_card fun j hj => ?_)
  rw [mem_filter] at hj ⊢
  refine ⟨mem_univ _, fun h => hj.2 ?_⟩
  by_cases hc : j = i
  · subst hc; rw [update_self, update_self]
  · rw [update_of_ne hc, update_of_ne hc, h]

theorem legal_iff (hx : mono G x = 0) (i : Fin n) (a : Fin q) :
    mono G (update x i a) = 0 ↔ ∀ j ∈ nbr G i, x j ≠ a := by
  rw [mono_eq_zero] at hx ⊢
  simp only [nbr, mem_filter, mem_univ, true_and]
  constructor
  · intro h j hij
    have := h i j hij
    rw [update_self, update_of_ne hij.ne'] at this
    exact this.symm
  · intro h j k hjk
    by_cases h1 : j = i
    · subst h1
      rw [update_self, update_of_ne hjk.ne']
      exact (h k hjk).symm
    · by_cases h2 : k = i
      · subst h2
        rw [update_self, update_of_ne h1]
        exact h j hjk.symm
      · rw [update_of_ne h1, update_of_ne h2]; exact hx j k hjk

/-- The proposal pairs whose legality differs, counted by neighboring discrepancies. -/
theorem next_dist (hx : mono G x = 0) (hy : mono G y = 0) (i : Fin n) (a : Fin q) :
    hd (next G x i a) (next G y i a) ≤ hd x y +
      ∑ j ∈ nbr G i, if x j ≠ y j then
        ((if x j = a then (1:ℝ) else 0) + if y j = a then 1 else 0) else 0 := by
  have hnn : ∀ j ∈ nbr G i, (0:ℝ) ≤ if x j ≠ y j then
      ((if x j = a then (1:ℝ) else 0) + if y j = a then 1 else 0) else 0 := by
    intro j _; split_ifs <;> norm_num
  have hs := sum_nonneg hnn
  have hdiff : ∀ {u v : Coloring n q}, (∀ j ∈ nbr G i, u j ≠ a) → ¬ (∀ j ∈ nbr G i, v j ≠ a) →
      ∃ j ∈ nbr G i, u j ≠ v j ∧ v j = a := by
    intro u v h1 h2
    push Not at h2
    obtain ⟨j, hj, hja⟩ := h2
    exact ⟨j, hj, fun h => h1 j hj (h.trans hja), hja⟩
  unfold next
  split_ifs with h1 h2 h2
  · linarith [hd_updates x y i a]
  · rw [legal_iff hx] at h1; rw [legal_iff hy] at h2
    obtain ⟨j, hj, hne, hja⟩ := hdiff h1 h2
    have h3 := single_le_sum hnn hj
    rw [if_pos hne, if_pos hja] at h3
    have h4 : (0:ℝ) ≤ if x j = a then 1 else 0 := by split_ifs <;> norm_num
    have := hd_tri (update x i a) x y
    rw [hd_comm (update x i a) x] at this
    linarith [hd_update_le x i a]
  · rw [legal_iff hx] at h1; rw [legal_iff hy] at h2
    obtain ⟨j, hj, hne, hja⟩ := hdiff h2 h1
    have h3 := single_le_sum hnn hj
    rw [if_pos hne.symm, if_pos hja] at h3
    have h4 : (0:ℝ) ≤ if y j = a then 1 else 0 := by split_ifs <;> norm_num
    linarith [hd_tri x y (update y i a), hd_update_le y i a]
  · linarith

theorem proposal_model (G : Graph n) (hn : 0 < n) (hq : degMax G + 2 ≤ q) :
    Model (pottsWeight G q 0) (proposalStep G q) 2 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hq' : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hnq : (0:ℝ) < n*q := mul_pos hn' hq'
  constructor
  · constructor
    · exact potts_nn G le_rfl
    · exact mass_pos G (by omega) le_rfl (fun _ => by omega)
    · intro x y
      rw [step_eq]
      exact div_nonneg (sum_nonneg fun i _ => sum_nonneg fun a _ => by split_ifs <;> norm_num)
        hnq.le
    · intro x _
      have := op_step G (fun _ => 1) x
      simp only [op, mul_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      rw [this]; exact div_self hnq.ne'
    · intro x y
      by_cases hxy : x = y
      · rw [hxy]
      by_cases hx : mono G x = 0 <;> by_cases hy : mono G y = 0
      · rw [show pottsWeight G q 0 x = 1 by rw [pottsWeight, hx, pow_zero],
          show pottsWeight G q 0 y = 1 by rw [pottsWeight, hy, pow_zero], one_mul, one_mul,
          step_eq, step_eq]
        congr 1
        refine sum_congr rfl fun i _ => ?_
        simp only [next_symm hy hxy, next_symm hx (Ne.symm hxy)]
        by_cases h : ∀ j, j ≠ i → x j = y j
        · have h' : ∀ j, j ≠ i → y j = x j := fun j hj => (h j hj).symm
          simp only [and_iff_left h, and_iff_left h', sum_ite_eq', mem_univ, if_true]
        · have h' : ¬ ∀ j, j ≠ i → y j = x j := fun g => h fun j hj => (g j hj).symm
          simp only [h, h', and_false, if_false]
      · have h1 : proposalStep G q x y = 0 := by
          rw [step_eq, sum_eq_zero, zero_div]
          refine fun i _ => sum_eq_zero fun a _ => if_neg fun h => hy ?_
          rw [← h]; exact next_proper hx i a
        rw [h1, mul_zero, show pottsWeight G q 0 y = 0 from zero_pow hy, zero_mul]
      · have h1 : proposalStep G q y x = 0 := by
          rw [step_eq, sum_eq_zero, zero_div]
          refine fun i _ => sum_eq_zero fun a _ => if_neg fun h => hx ?_
          rw [← h]; exact next_proper hy i a
        rw [h1, mul_zero, show pottsWeight G q 0 x = 0 from zero_pow hx, zero_mul]
      · rw [show pottsWeight G q 0 x = 0 from zero_pow hx,
          show pottsWeight G q 0 y = 0 from zero_pow hy, zero_mul, zero_mul]
  · intro x y _ hk
    rw [step_eq] at hk
    obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero (div_ne_zero_iff.mp hk).1
    obtain ⟨a, -, ha⟩ := exists_ne_zero_of_sum_ne_zero hi
    have : next G x i a = y := by by_contra hc; exact ha (if_neg hc)
    rw [← this]
    unfold next
    split_ifs
    · linarith [hd_update_le x i a]
    · rw [hd_self]; norm_num
  · exact marginal G
  · intro f l hl hf x y hx hy
    have hx' := proper_iff.mp hx
    have hy' := proper_iff.mp hy
    have hcount : ∑ i, ∑ a : Fin q, ∑ j ∈ nbr G i, (if x j ≠ y j then
        ((if x j = a then (1:ℝ) else 0) + if y j = a then 1 else 0) else 0) ≤
          2 * (degMax G * hd x y) := by
      calc _ = ∑ i, ∑ j ∈ nbr G i, if x j ≠ y j then (2:ℝ) else 0 := by
            refine sum_congr rfl fun i _ => ?_
            rw [sum_comm]
            refine sum_congr rfl fun j _ => ?_
            split_ifs
            · rw [sum_add_distrib, sum_ite_eq, sum_ite_eq, if_pos (mem_univ _),
                if_pos (mem_univ _)]; norm_num
            · simp
        _ = ∑ j, (if x j ≠ y j then (2:ℝ) else 0) * (nbr G j).card := by
            simp only [nbr, sum_filter]
            rw [sum_comm]
            refine sum_congr rfl fun j _ => ?_
            rw [← sum_boole, mul_sum]
            refine sum_congr rfl fun i _ => ?_
            by_cases h3 : G.Adj i j
            · simp [h3, h3.symm]
            · simp [h3, show ¬ G.Adj j i from fun h => h3 h.symm]
        _ ≤ ∑ j, (if x j ≠ y j then (2:ℝ) else 0) * degMax G := by
            refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (by split_ifs <;> norm_num)
            exact_mod_cast le_sup (f := fun j => (nbr G j).card) (mem_univ j)
        _ = _ := by
            have h3 : ∑ j, (if x j ≠ y j then (2:ℝ) else 0) = 2 * hd x y := by
              rw [hd_sum, mul_sum]
              exact sum_congr rfl fun j _ => by split_ifs <;> norm_num
            rw [← sum_mul, h3]; ring
    rw [op_step, op_step, ← sub_div, abs_div, abs_of_pos hnq, div_le_iff₀ hnq]
    rw [← sum_sub_distrib]
    calc |∑ i, (∑ a, f (next G x i a) - ∑ a, f (next G y i a))|
        ≤ ∑ i, ∑ a, |f (next G x i a) - f (next G y i a)| := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
          rw [← sum_sub_distrib]
          exact abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ a : Fin q, l * (hd x y + ∑ j ∈ nbr G i, if x j ≠ y j then
            ((if x j = a then (1:ℝ) else 0) + if y j = a then 1 else 0) else 0) := by
          refine sum_le_sum fun i _ => sum_le_sum fun a _ => ?_
          refine (hf _ _ (proper_iff.mpr (next_proper hx' i a))
            (proper_iff.mpr (next_proper hy' i a))).trans ?_
          exact mul_le_mul_of_nonneg_left (next_dist hx' hy' i a) hl
      _ ≤ l * (n * q * hd x y + 2 * (degMax G * hd x y)) := by
          simp only [← mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ hl
          simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [← mul_assoc]
          exact add_le_add le_rfl hcount
      _ ≤ l * (n * q * hd x y + 2 * (q * hd x y)) := by
          have h3 : (degMax G : ℝ) ≤ q := by exact_mod_cast (by omega : degMax G ≤ q)
          have := hd_nn x y
          gcongr
      _ = _ := by field_simp

end Forest.Low
