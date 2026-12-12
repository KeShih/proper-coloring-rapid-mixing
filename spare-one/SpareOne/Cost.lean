import SpareOne.Schedule
import Mathlib.Data.Nat.Choose.Bounds

/-! # A polynomial bound on the number of transitions

An estimate uses one group of independent chains per edge. Amplification
uses an odd number of independent estimates. The accounting unit is one
lazy vertex-and-color proposal, including a proposal that leaves the state
unchanged.
-/

noncomputable section
namespace SpareOne

/-- Number of transitions with 2r+1 repetitions of the edge-product estimator. -/
def totalSteps (n q m r : ℕ) (ε : ℝ) : ℕ :=
  (2*r+1) * m * samples m ε * steps n q m ε

variable {n q m : ℕ} {ε : ℝ}

/-- Polynomial upper bound on the number of samples per edge. -/
theorem samples_le (hn : 0 < n) (hm : m ≤ n^2) (he : 0 < ε) (he' : ε < 1) :
    (samples m ε : ℝ) ≤ 4097 * (n : ℝ)^6 * (1/ε)^2 := by
  have h₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h₂ : (1 : ℝ) ≤ 1 / ε := (one_le_div he).mpr he'.le
  have h₃ : (m : ℝ) ≤ (n : ℝ)^2 := by exact_mod_cast hm
  unfold samples
  refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
  calc
    _ ≤ 4096 * ((n : ℝ)^2)^3 / ε^2 + (n : ℝ)^6 * (1/ε)^2 := by
      apply add_le_add
      · gcongr
      · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h₁) (one_le_pow₀ h₂)
    _ = _ := by ring

/-- Polynomial upper bound on the number of transitions per sample. -/
theorem steps_le (hn : 0 < n) (hq : q ≤ n) (hm : m ≤ n^2) (he : 0 < ε) (he' : ε < 1) :
    (steps n q m ε : ℝ) ≤ 67 * (n : ℝ)^4 * (1/ε) := by
  have h₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h₂ : (1 : ℝ) ≤ 1 / ε := (one_le_div he).mpr he'.le
  have h₃ : (m : ℝ) ≤ (n : ℝ)^2 := by exact_mod_cast hm
  have h₄ : (q : ℝ) ≤ n := by exact_mod_cast hq
  have h₅ : (n : ℝ) * q ≤ (n : ℝ)^2 * (1/ε) := by
    calc
      _ ≤ (n : ℝ) * n := by gcongr
      _ ≤ (n : ℝ)^2 * (1/ε) := by
        rw [← sq]
        exact le_mul_of_one_le_right (by positivity) h₂
  unfold steps
  refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
  calc
    _ ≤ 2 * (n : ℝ) * n * ((n : ℝ)^2 * (1/ε) + 32 * (n : ℝ)^2 / ε) +
        (n : ℝ)^4 * (1/ε) := by
      apply add_le_add
      · apply mul_le_mul _ _ (by positivity) (by positivity)
        · gcongr
        · exact add_le_add h₅ (by gcongr)
      · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h₁) h₂
    _ = _ := by ring

theorem totalSteps_le (r : ℕ) (hn : 0 < n) (hq : q ≤ n) (hm : m ≤ n^2)
    (he : 0 < ε) (he' : ε < 1) :
    (totalSteps n q m r ε : ℝ) ≤ 274499 * (2 * (r : ℝ) + 1) * (n : ℝ)^12 * (1/ε)^3 := by
  have hs := samples_le hn hm he he'
  have ht := steps_le hn hq hm he he'
  have hm' : (m : ℝ) ≤ (n : ℝ)^2 := by exact_mod_cast hm
  unfold totalSteps
  push_cast
  calc
    _ ≤ (2 * (r : ℝ) + 1) * (n : ℝ)^2 * (4097 * (n : ℝ)^6 * (1/ε)^2) *
      (67 * (n : ℝ)^4 * (1/ε)) := by gcongr
    _ = _ := by ring

/-- Total number of transitions for q = Δ + 1. -/
theorem delta_plus_one_cost {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) (he : 0 < ε) (he' : ε < 1) :
    (totalSteps (Fintype.card V) (G.maxDegree + 1) G.edgeFinset.card r ε : ℝ) ≤
      274499 * (2 * (r : ℝ) + 1) * (Fintype.card V : ℝ)^12 * (1/ε)^3 :=
  totalSteps_le r Fintype.card_pos G.maxDegree_lt_card_verts
    (G.card_edgeFinset_le_card_choose_two.trans (Nat.choose_le_pow _ _)) he he'

/-- Substituting the logarithmic amplification budget gives a joint
polynomial in the graph order, inverse accuracy and log inverse failure
probability. -/
theorem amplified_cost {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (he : 0 < ε) (he' : ε < 1)
    {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) :
    (totalSteps (Fintype.card V) (G.maxDegree + 1) G.edgeFinset.card
      ⌈4 * Real.log (1/δ)⌉₊ ε : ℝ) ≤
      274499 * (8 * Real.log (1/δ) + 3) * (Fintype.card V : ℝ)^12 * (1/ε)^3 := by
  apply le_trans (delta_plus_one_cost G _ he he')
  have hlog : 0 ≤ 4 * Real.log (1/δ) :=
    mul_nonneg (by norm_num) (Real.log_nonneg ((one_le_div hd).mpr hd'))
  have hb : 2 * (⌈4 * Real.log (1/δ)⌉₊ : ℝ) + 1 ≤ 8 * Real.log (1/δ) + 3 := by
    linarith only [Nat.ceil_lt_add_one hlog]
  gcongr

end SpareOne
