import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # Uniform choice trees

A random procedure chooses, at each state, a uniform element of a finite
set of options; it stops when the options are empty. `plans n s` lists
the complete choice sequences of at most `n` choices from `s`, and
`wt s π` is the probability of `π`, the product of the reciprocal option
counts. The probabilities sum to one, and the total probability of the
plans that extend a prefix is at most the probability of the prefix.
-/

open Finset

namespace Endpoint.External.Choice

variable {S : Type*} (opts : S → Finset ℕ) (step : S → ℕ → S)

/-- State after a sequence of choices. -/
def run : S → List ℕ → S
  | s, [] => s
  | s, k :: π => run (step s k) π

/-- Complete plans with at most `n` choices. -/
def plans : ℕ → S → Finset (List ℕ)
  | 0, _ => {[]}
  | n + 1, s =>
    if opts s = ∅ then {[]} else
      (opts s).biUnion fun k => (plans n (step s k)).image (List.cons k)

/-- Probability of a choice sequence. -/
noncomputable def wt : S → List ℕ → ℝ
  | _, [] => 1
  | s, k :: π => ((opts s).card : ℝ)⁻¹ * wt (step s k) π

theorem run_append (s : S) (π ρ : List ℕ) :
    run step s (π ++ ρ) = run step (run step s π) ρ := by
  induction π generalizing s with
  | nil => rfl
  | cons k π ih => exact ih (step s k)

theorem wt_nonneg (s : S) (π : List ℕ) : 0 ≤ wt opts step s π := by
  induction π generalizing s with
  | nil => simp [wt]
  | cons k π ih =>
    simp only [wt]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (ih _)

theorem wt_append (s : S) (π ρ : List ℕ) :
    wt opts step s (π ++ ρ) = wt opts step s π * wt opts step (run step s π) ρ := by
  induction π generalizing s with
  | nil => simp [wt, run]
  | cons k π ih =>
    simp only [List.cons_append, wt, run, ih, mul_assoc]

private theorem plans_succ_of_ne (n : ℕ) (s : S) (h : opts s ≠ ∅) :
    plans opts step (n + 1) s =
      (opts s).biUnion fun k => (plans opts step n (step s k)).image (List.cons k) := by
  rw [plans, if_neg h]

private theorem sum_plans_succ (n : ℕ) (s : S) (h : opts s ≠ ∅) (f : List ℕ → ℝ) :
    ∑ π ∈ plans opts step (n + 1) s, f π =
      ∑ k ∈ opts s, ∑ π ∈ plans opts step n (step s k), f (k :: π) := by
  rw [plans_succ_of_ne opts step n s h, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_image]
    intro x _ y _ hxy
    exact List.cons_injective hxy
  · intro k _ k' _ hkk'
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro π h1 h2
    simp only [Finset.mem_image] at h1 h2
    obtain ⟨a, _, rfl⟩ := h1
    obtain ⟨b, _, hb⟩ := h2
    exact hkk' (List.cons.inj hb).1.symm

theorem sum_wt (n : ℕ) (s : S) : ∑ π ∈ plans opts step n s, wt opts step s π = 1 := by
  induction n generalizing s with
  | zero => simp [plans, wt]
  | succ n ih =>
    by_cases h : opts s = ∅
    · simp [plans, h, wt]
    · rw [sum_plans_succ opts step n s h]
      simp only [wt, ← Finset.mul_sum, ih, mul_one, Finset.sum_const, nsmul_eq_mul]
      have : ((opts s).card : ℝ) ≠ 0 := by
        exact_mod_cast (Finset.nonempty_iff_ne_empty.mpr h).card_pos.ne'
      exact mul_inv_cancel₀ this

/-- Plans extending a prefix carry at most the prefix's probability. -/
theorem sum_wt_prefix (n : ℕ) (s : S) (ρ : List ℕ) :
    ∑ π ∈ (plans opts step n s).filter (fun π => π.take ρ.length = ρ), wt opts step s π ≤
      wt opts step s ρ := by
  induction n generalizing s ρ with
  | zero =>
    cases ρ with
    | nil => simp [plans, wt]
    | cons k ρ' =>
      have : (plans opts step 0 s).filter
          (fun π => π.take (k :: ρ').length = k :: ρ') = ∅ := by
        simp [plans]
      rw [this, Finset.sum_empty]
      exact wt_nonneg opts step s _
  | succ n ih =>
    cases ρ with
    | nil =>
      simp only [List.length_nil, List.take_zero, Finset.filter_true]
      rw [sum_wt]
      simp [wt]
    | cons k ρ' =>
      by_cases h : opts s = ∅
      · have : (plans opts step (n + 1) s).filter
            (fun π => π.take (k :: ρ').length = k :: ρ') = ∅ := by
          simp [plans, h]
        rw [this, Finset.sum_empty]
        exact wt_nonneg opts step s _
      · rw [Finset.sum_filter, sum_plans_succ opts step n s h]
        have key : ∀ k' ∈ opts s,
            (∑ π ∈ plans opts step n (step s k'),
              if (k' :: π).take (k :: ρ').length = k :: ρ' then wt opts step s (k' :: π) else 0) =
            if k = k' then ((opts s).card : ℝ)⁻¹ *
              ∑ π ∈ (plans opts step n (step s k)).filter (fun π => π.take ρ'.length = ρ'),
                wt opts step (step s k) π
            else 0 := by
          intro k' _
          by_cases hk : k = k'
          · subst hk
            simp only [List.length_cons, List.take_succ_cons, List.cons.injEq, true_and,
              if_true, wt]
            rw [Finset.sum_filter, Finset.mul_sum]
            refine Finset.sum_congr rfl fun π _ => ?_
            split_ifs <;> simp
          · rw [if_neg hk]
            refine Finset.sum_eq_zero fun π _ => ?_
            simp only [List.length_cons, List.take_succ_cons, List.cons.injEq]
            rw [if_neg]
            rintro ⟨h1, _⟩
            exact hk h1.symm
        rw [Finset.sum_congr rfl key, Finset.sum_ite_eq]
        split_ifs with hk
        · simp only [wt]
          exact mul_le_mul_of_nonneg_left (ih _ _) (inv_nonneg.mpr (Nat.cast_nonneg _))
        · exact wt_nonneg opts step s _

/-- Every choice of a plan is an option at its state; a plan either uses
all the fuel or stops at a state with no options. -/
theorem mem_plans {n : ℕ} {s : S} {π : List ℕ} (hπ : π ∈ plans opts step n s) :
    (∀ i (hi : i < π.length), π[i] ∈ opts (run step s (π.take i))) ∧
      (π.length = n ∨ opts (run step s π) = ∅) := by
  induction n generalizing s π with
  | zero =>
    simp only [plans, Finset.mem_singleton] at hπ
    subst hπ
    exact ⟨fun i hi => absurd hi (Nat.not_lt_zero _), Or.inl rfl⟩
  | succ n ih =>
    by_cases h : opts s = ∅
    · simp only [plans, h, if_true, Finset.mem_singleton] at hπ
      subst hπ
      exact ⟨fun i hi => absurd hi (Nat.not_lt_zero _), Or.inr h⟩
    · rw [plans_succ_of_ne opts step n s h] at hπ
      simp only [Finset.mem_biUnion, Finset.mem_image] at hπ
      obtain ⟨k, hk, π', hπ', rfl⟩ := hπ
      obtain ⟨h1, h2⟩ := ih hπ'
      refine ⟨fun i hi => ?_, ?_⟩
      · cases i with
        | zero => simpa [run] using hk
        | succ j =>
          simp only [List.getElem_cons_succ, List.take_succ_cons, run]
          exact h1 j (by simpa using hi)
      · rcases h2 with h2 | h2
        · exact Or.inl (by simp [h2])
        · exact Or.inr (by simpa [run] using h2)

/-- A prefix of a valid sequence is valid. -/
theorem valid_take {s : S} {π : List ℕ}
    (hπ : ∀ i (hi : i < π.length), π[i] ∈ opts (run step s (π.take i))) (k : ℕ) :
    ∀ i (hi : i < (π.take k).length), (π.take k)[i] ∈ opts (run step s ((π.take k).take i)) := by
  intro i hi
  have hi' : i < min k π.length := by simpa using hi
  have hik : i < k := lt_of_lt_of_le hi' (Nat.min_le_left _ _)
  have hil : i < π.length := lt_of_lt_of_le hi' (Nat.min_le_right _ _)
  rw [List.getElem_take, List.take_take, Nat.min_eq_left hik.le]
  exact hπ i hil

/-- Probability of a valid sequence bounded factorwise. -/
theorem wt_le_prod {s : S} {π : List ℕ}
    (hπ : ∀ i (hi : i < π.length), π[i] ∈ opts (run step s (π.take i)))
    (β : ℕ → ℝ) (hβ : ∀ i < π.length, ((opts (run step s (π.take i))).card : ℝ)⁻¹ ≤ β i)
    (hβ0 : ∀ i < π.length, 0 ≤ β i) :
    wt opts step s π ≤ ∏ i ∈ range π.length, β i := by
  induction π generalizing s β with
  | nil => simp [wt]
  | cons k π' ih =>
    have hπ' : ∀ i (hi : i < π'.length), π'[i] ∈ opts (run step (step s k) (π'.take i)) := by
      intro i hi
      have := hπ (i + 1) (by simpa using hi)
      simpa [List.take_succ_cons, run] using this
    have hβ' : ∀ i < π'.length,
        ((opts (run step (step s k) (π'.take i))).card : ℝ)⁻¹ ≤ β (i + 1) := by
      intro i hi
      have := hβ (i + 1) (by simpa using hi)
      simpa [List.take_succ_cons, run] using this
    have hβ0' : ∀ i < π'.length, 0 ≤ β (i + 1) := fun i hi => hβ0 (i + 1) (by simpa using hi)
    have h0 : ((opts s).card : ℝ)⁻¹ ≤ β 0 := by
      simpa [run] using hβ 0 (by simp)
    have hb0 : 0 ≤ β 0 := hβ0 0 (by simp)
    have key := ih hπ' (fun i => β (i + 1)) hβ' hβ0'
    rw [List.length_cons, Finset.prod_range_succ', wt, mul_comm _ (β 0)]
    exact mul_le_mul h0 key (wt_nonneg opts step _ _) hb0

end Endpoint.External.Choice
