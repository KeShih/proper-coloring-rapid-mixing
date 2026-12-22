import BalancedBounds

/-!
# A two-state model to dominate marked subgraphs

The positive state has mass 1/5. Inserting its density changes the
moment at a marked vertex to 2^d. Other nonzero moments exceed one.
-/

open Finset
noncomputable section
namespace Rising.PositiveProbe

def value (b : Bool) : ℝ := if b then 2 else -1/2
def prob (b : Bool) : ℝ := if b then 1/5 else 4/5
def mark (b : Bool) : ℝ := if b then 5 else 0
def moment (d : ℕ) := ∑ b, prob b * value b ^ d

theorem positive_table (b c : Bool) : 0 < 1 + (2/3 : ℝ)*value b*value c := by
  cases b <;> cases c <;> norm_num [value]

theorem marked_moment (d : ℕ) :
    ∑ b, prob b * mark b * value b ^ d = (2:ℝ)^d := by
  norm_num [Fintype.sum_bool,prob,mark,value]

theorem initial : moment 0 = 1 ∧ moment 1 = 0 ∧ moment 2 = 1 := by
  norm_num [moment,prob,value,Fintype.sum_bool]

theorem recur (d : ℕ) : moment (d+2) = moment d + 3/2 * moment (d+1) := by
  simp only [moment,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  have he : value b ^ 2 = 1 + 3/2 * value b := by cases b <;> norm_num [value]
  rw [pow_add,he,pow_succ]
  ring

theorem moment_nonneg (d : ℕ) : 0 ≤ moment d := by
  induction d using Nat.twoStepInduction with
  | zero => rw [initial.1]; norm_num
  | one => rw [initial.2.1]
  | more d h1 h2 => rw [recur]; positivity

theorem moments (d : ℕ) (hd : 2 ≤ d) : 1 ≤ moment d ∧ moment d ≤ (2:ℝ)^(d-2) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hd
  clear hd
  rw [Nat.add_sub_cancel_left,add_comm 2 n]
  constructor
  · induction n with
    | zero => norm_num [initial.2.2]
    | succ n ih =>
      rw [recur (n+1)]
      change 1 ≤ moment (n+1) + 3/2 * moment (n+2)
      linarith only [ih,moment_nonneg (n+1)]
  · calc
      moment (n+2) ≤ ∑ b, prob b * value b^2 * 2^n := by
        refine sum_le_sum fun b _ => ?_
        rw [add_comm n 2,pow_add,← mul_assoc]
        have h : 0 ≤ prob b := by cases b <;> norm_num [prob]
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg h (sq_nonneg _))
        exact (le_abs_self _).trans (by
          rw [abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (by cases b <;> norm_num [value]) _)
      _ = _ := by
        rw [← sum_mul,show (∑ b, prob b * value b^2) = 1 from initial.2.2,one_mul]

theorem marked_lower (d : ℕ) :
    1 ≤ ∑ b, prob b * mark b * value b ^ d := by
  rw [marked_moment]
  exact one_le_pow₀ (by norm_num)

end Rising.PositiveProbe
end

