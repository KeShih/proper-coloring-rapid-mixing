import Optimal.DomStationary

/-! # Avoiding a color under the pinned law -/

open Finset ColoringFiveQuarters Endpoint.Pinning

namespace Optimal

private lemma avoid_one {d : ℝ} (hd : 2 ≤ d) (C : Finset ℕ) (hC : d ≤ C.card) (a : ℕ) :
    1 ≤ Real.exp (2 / d) * (((C.erase a).card : ℝ) / C.card) := by
  have he : C.card ≤ (C.erase a).card + 1 := by
    rw [card_erase_eq_ite]
    split <;> omega
  have he' : (C.card : ℝ) ≤ (C.erase a).card + 1 := by exact_mod_cast he
  rw [← mul_div_assoc, le_div_iff₀ (by linarith : (0 : ℝ) < C.card), one_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (Nat.cast_nonneg _))
  rw [add_mul, one_mul, div_mul_eq_mul_div]
  have h : 1 ≤ 2 * ((C.erase a).card : ℝ) / d := by
    rw [le_div_iff₀ (by linarith : 0 < d)]
    linarith
  linarith

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {q : ℕ} {s : Finset V} {σ : V → ℕ}

private lemma avoid_step (hq : G.maxDegree + 2 ≤ q) {i : V} {A : Finset V}
    (hi : i ∉ A) (a : ℕ) (x : V → ℕ) :
    (if ∀ j ∈ A, x j ≠ a then (1 : ℝ) else 0) ≤ Real.exp (2 / ((q : ℝ) - G.maxDegree)) *
      Pv G (unifList q) i (fun y => if ∀ j ∈ insert i A, y j ≠ a then (1 : ℝ) else 0) x := by
  let C := avail G (unifList q) x i
  have hd : (2 : ℝ) ≤ (q : ℝ) - G.maxDegree := by
    rw [le_sub_iff_add_le, add_comm]
    exact_mod_cast hq
  have hC : (q : ℝ) - G.maxDegree ≤ C.card := by
    have hb := availCard_ge_sub_degree G (unifList q) x i
    rw [unifList, card_range] at hb
    rw [sub_le_iff_le_add]
    change (q : ℝ) ≤ (availCard G (unifList q) x i : ℝ) + G.maxDegree
    exact_mod_cast (show q ≤ availCard G (unifList q) x i + G.maxDegree by
      have := G.degree_le_maxDegree i
      omega)
  unfold Pv
  split
  next h =>
    refine (avoid_one hd C hC a).trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)) (Real.exp_pos _).le)
    calc
      ((C.erase a).card : ℝ) = ∑ _ ∈ C.erase a, (1 : ℝ) := by simp
      _ ≤ ∑ c ∈ C, if ∀ j ∈ insert i A, recolor x i c j ≠ a then (1 : ℝ) else 0 := by
        refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (erase_subset a C) ?_)
        · refine sum_le_sum fun c hc => ?_
          have hg : ∀ j ∈ insert i A, recolor x i c j ≠ a := by
            rw [forall_mem_insert]
            refine ⟨by simpa [recolor] using (mem_erase.mp hc).1, fun j hj => ?_⟩
            have hji : j ≠ i := by rintro rfl; contradiction
            simpa [recolor, hji] using h j hj
          rw [if_pos hg]
        · intro c _ _
          split <;> norm_num
  next =>
    exact mul_nonneg (Real.exp_pos _).le
      (div_nonneg (sum_nonneg fun _ _ => by dsimp only; split <;> norm_num) (Nat.cast_nonneg _))

/-- The probability that all live vertices of A avoid a fixed color is bounded
below by exposing their colors one vertex at a time. -/
lemma avoid_pinned (hq : G.maxDegree + 2 ≤ q) (hσ : σ ∈ Ω G (unifList q))
    (A : Finset V) (hA : A ⊆ s) (a : ℕ) :
    1 ≤ Real.exp (2 * ((A.card : ℝ) / ((q : ℝ) - G.maxDegree))) *
      finE (pinned G (unifList q) s σ) (fun x => if ∀ j ∈ A, x j ≠ a then (1 : ℝ) else 0) := by
  induction A using Finset.induction_on with
  | empty => simp [finE_const _ (pinned_nonempty hσ s)]
  | @insert i A hi ih =>
    obtain ⟨his, hAs⟩ := insert_subset_iff.mp hA
    rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_div, mul_add,
      ← mul_div_assoc (2 : ℝ) 1, mul_one, Real.exp_add, mul_assoc]
    refine (ih hAs).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    rw [← dom_finE_Pv his (fun y => if ∀ j ∈ insert i A, y j ≠ a then (1 : ℝ) else 0),
      ← finE_smul]
    exact finE_mono _ (fun x _ => avoid_step hq hi a x)

end Optimal
