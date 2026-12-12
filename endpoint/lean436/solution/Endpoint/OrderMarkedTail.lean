import Endpoint.OrderCountPair

/-! # Uniform ordered samples rarely overload a neighbourhood -/

namespace Endpoint.Order

open Finset

noncomputable section

variable {S : Type*} [Fintype S] [DecidableEq S] {t : ℕ}

def inclusion (t : ℕ) (s : Finset S) : ℝ :=
  ∑ u : Fin t ↪ S, if s ⊆ selected u then tupleWeight S t else 0

lemma inclusion_nonneg (s : Finset S) : 0 ≤ inclusion t s :=
  sum_nonneg fun _ _ => by split; exact tuple_nonneg _ _; exact le_rfl

private def permute (e : Equiv.Perm S) : Equiv.Perm (Fin t ↪ S) where
  toFun u := u.trans e.toEmbedding
  invFun u := u.trans e.symm.toEmbedding
  left_inv u := by ext; simp
  right_inv u := by ext; simp

omit [Fintype S] in
private lemma moved (e : Equiv.Perm S) (u : Fin t ↪ S) (v : S) :
    v ∈ selected (permute e u) ↔ e.symm v ∈ selected u := by
  simp only [selected, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨k,rfl⟩
    exact ⟨k,(e.symm_apply_apply _).symm⟩
  · rintro ⟨k,hk⟩
    exact ⟨k,e.eq_symm_apply.mp hk⟩

lemma inclusion_swap (s : Finset S) {a b : S} (ha : a ∉ s) (hb : b ∉ s) :
    inclusion t (insert a s) = inclusion t (insert b s) := by
  let e := Equiv.swap a b
  have fix : ∀ x ∈ s, e.symm x = x := fun x hx => by
    have hxa : x ≠ a := fun h => ha (h ▸ hx)
    have hxb : x ≠ b := fun h => hb (h ▸ hx)
    simpa [e] using Equiv.swap_apply_of_ne_of_ne hxa hxb
  have h : ∀ u : Fin t ↪ S, insert a s ⊆ selected (permute e u) ↔ insert b s ⊆ selected u := by
    intro u
    have hs : s ⊆ selected (permute e u) ↔ s ⊆ selected u := by
      exact ⟨fun h x hx => by simpa [fix x hx] using (moved e u x).mp (h hx),
        fun h x hx => (moved e u x).mpr (by rw [fix x hx]; exact h hx)⟩
    simp only [insert_subset_iff, hs, moved, show e.symm a = b by simp [e]]
  unfold inclusion
  rw [← Equiv.sum_comp (permute (t := t) e)]
  simp_rw [h]

lemma inclusion_insert {s : Finset S} {i : S} (hi : i ∉ s)
    {τ : ℝ} (h1 : τ ≤ 1) (ht : (t : ℝ) ≤ τ * Fintype.card S) :
    inclusion t (insert i s) ≤ τ * inclusion t s := by
  have hc : 0 < (sᶜ.card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨i,mem_compl.mpr hi⟩)
  apply le_of_mul_le_mul_left _ hc
  calc
    _ = ∑ j ∈ sᶜ, inclusion t (insert j s) := by
      rw [sum_congr rfl (fun j hj => inclusion_swap (t := t) s (mem_compl.mp hj) hi),
        sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      unfold inclusion
      rw [sum_comm, ← mul_assoc, mul_sum]
      refine sum_le_sum fun u _ => ?_
      by_cases h : s ⊆ selected u
      · have hu : (selected u).card = t := by
          rw [selected, card_image_of_injective _ u.injective, card_univ, Fintype.card_fin]
        have he : sᶜ.filter (fun j => j ∈ selected u) = selected u \ s := by
          ext
          simp [and_comm]
        simp only [insert_subset_iff, h, and_true, if_true]
        rw [← sum_filter, he, sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (tuple_nonneg _ _)
        have hc' := card_le_card h
        rw [card_sdiff_of_subset h, Nat.cast_sub hc', hu, card_compl,
          Nat.cast_sub (card_le_univ _)]
        nlinarith [mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg s.card)]
      · simp [insert_subset_iff, h]

theorem inclusion_le (s : Finset S) (ht' : t ≤ Fintype.card S)
    {τ : ℝ} (hτ : 0 ≤ τ) (h1 : τ ≤ 1) (ht : (t : ℝ) ≤ τ * Fintype.card S) :
    inclusion t s ≤ τ ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp [inclusion, tuple_total S ht']
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi, pow_succ']
    exact (inclusion_insert hi h1 ht).trans (mul_le_mul_of_nonneg_left ih hτ)

/-- A deliberately coarse union bound over all subsets of a neighbourhood
suffices when the schedule fraction is chosen before running the reveal. -/
lemma row_tail (N : Finset S) {q : ℕ} (hN : N.card ≤ q)
    {a : ℝ} (ha : 0 < a) (ht' : t ≤ Fintype.card S)
    (ht : (t : ℝ) ≤ Real.exp (-2 / a) * Fintype.card S) :
    (∑ u : Fin t ↪ S, if a * q < ((N ∩ selected u).card : ℝ)
      then tupleWeight S t else 0) ≤ Real.exp (-(q : ℝ)) := by
  let R := N.powerset.filter (fun s => a * q < (s.card : ℝ))
  calc
    _ ≤ ∑ s ∈ R, inclusion t s := by
      unfold inclusion
      rw [sum_comm]
      refine sum_le_sum fun u _ => ?_
      have hn (s : Finset S) : 0 ≤ if s ⊆ selected u then tupleWeight S t else 0 := by
        split
        · exact tuple_nonneg _ _
        · exact le_rfl
      split
      · next h =>
        have hm : N ∩ selected u ∈ R :=
          mem_filter.mpr ⟨mem_powerset.mpr inter_subset_left, h⟩
        simpa [inter_subset_right] using single_le_sum (fun s _ => hn s) hm
      · exact sum_nonneg fun s _ => hn s
    _ ≤ ∑ _ ∈ R, Real.exp (-2 * q) := by
      refine sum_le_sum fun s hs => ?_
      have h1 := Real.exp_le_one_iff.mpr (show -2 / a ≤ 0 by
        exact div_nonpos_of_nonpos_of_nonneg (by norm_num) ha.le)
      refine (inclusion_le s ht' (Real.exp_pos _).le h1 ht).trans ?_
      rw [← Real.exp_nat_mul, Real.exp_le_exp]
      rw [← mul_div_assoc, div_le_iff₀ ha]
      linarith [(mem_filter.mp hs).2]
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      have hR : R.card ≤ 2 ^ q := by
        refine (card_filter_le _ _).trans ?_
        rw [card_powerset]
        exact Nat.pow_le_pow_right (by decide) hN
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
      have hc : (R.card : ℝ) ≤ Real.exp (q : ℝ) := by
        refine le_trans (show (R.card : ℝ) ≤ 2 ^ q by exact_mod_cast hR) ?_
        simpa [← Real.exp_nat_mul] using pow_le_pow_left₀ (by norm_num) h2 q
      refine (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add]
      congr 1
      ring

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (j : S ↪ V)

def Small (D : ℝ) (s : Finset S) : Prop :=
  ∀ v, ((G.neighborFinset v ∩ s.image j).card : ℝ) ≤ D

instance (D : ℝ) (s : Finset S) : Decidable (Small G j D s) := by
  unfold Small
  infer_instance

/-- The probability that any row violates its cap. -/
theorem schedule_tail {q : ℕ} (hq : ∀ v, G.degree v ≤ q)
    {a : ℝ} (ha : 0 < a) (ht' : t ≤ Fintype.card S)
    (ht : (t : ℝ) ≤ Real.exp (-2 / a) * Fintype.card S) :
    (∑ u : Fin t ↪ S, if Small G j (a * q) (selected u)
      then 0 else tupleWeight S t) ≤ Fintype.card V * Real.exp (-(q : ℝ)) := by
  let N := fun v => univ.filter (fun i => G.Adj v (j i))
  have he (v : V) (s : Finset S) :
      ((N v ∩ s).image j) = G.neighborFinset v ∩ s.image j := by
    ext w
    simp only [mem_image, mem_inter, N, mem_filter, mem_univ, true_and,
      SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨i,⟨h,hi⟩,rfl⟩
      exact ⟨h,i,hi,rfl⟩
    · rintro ⟨h,i,hi,rfl⟩
      exact ⟨i,⟨h,hi⟩,rfl⟩
  have hN (v : V) : (N v).card ≤ q := by
    have h := card_le_card (inter_subset_left (s₁ := G.neighborFinset v) (s₂ := univ.image j))
    rw [← he, inter_univ, card_image_of_injective _ j.injective,
      SimpleGraph.card_neighborFinset_eq_degree] at h
    exact h.trans (hq v)
  calc
    _ ≤ ∑ v, ∑ u : Fin t ↪ S, if a * q < ((N v ∩ selected u).card : ℝ)
          then tupleWeight S t else 0 := by
      rw [sum_comm]
      refine sum_le_sum fun u _ => ?_
      have hn (v : V) : 0 ≤ if a * q < ((N v ∩ selected u).card : ℝ)
          then tupleWeight S t else 0 := by
        split
        · exact tuple_nonneg _ _
        · exact le_rfl
      split
      · exact sum_nonneg fun v _ => hn v
      · next h =>
        unfold Small at h
        push Not at h
        obtain ⟨v,hv⟩ := h
        rw [← he, card_image_of_injective _ j.injective] at hv
        simpa only [if_pos hv] using single_le_sum (fun w _ => hn w) (mem_univ v)
    _ ≤ ∑ _ : V, Real.exp (-(q : ℝ)) := sum_le_sum fun v _ => row_tail (N v) (hN v) ha ht' ht
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

end

end Endpoint.Order

