import RankProduct

/-!
# Interpolation in a space of bounded operators

Given the dyadic errors of the approximating operators, the series is
absolutely summable throughout the disk. It is uniformly close to the
original operator and takes its exact value at one.
-/

open Finset Filter Topology
noncomputable section
namespace Rising.RankSeries
open Rising.RankPrice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def step (A : ℕ → E) (z : ℂ) (n : ℕ) :=
  z^(n+1) • (A (n+1)-A n)

def eval (A : ℕ → E) (z : ℂ) := A 0 + ∑' n, step A z n

def rate : ℝ := outer/2
def scale : ℝ := 3 * (1/2:ℝ)^20 * rate

def Approx (W : E) (A : ℕ → E) : Prop :=
  ∀ n, ‖A n - W‖ ≤ (1/2:ℝ)^20 * (1/2:ℝ)^n

variable {W : E} {A : ℕ → E} {z : ℂ}

theorem majorant (h : Approx W A) (hz : ‖z‖ ≤ outer) (n : ℕ) :
    ‖step A z n‖ ≤ scale * rate^n := by
  have ha : ‖A (n+1)-A n‖ ≤ 3*(1/2:ℝ)^20*(1/2:ℝ)^(n+1) := by
    have he : A (n+1)-A n = A (n+1)-W - (A n-W) := by abel
    rw [he]
    refine (norm_sub_le _ _).trans ((add_le_add (h _) (h _)).trans ?_)
    rw [pow_succ]
    exact le_of_eq (by ring)
  rw [step,norm_smul,norm_pow]
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz _) ha (norm_nonneg _)
    (by unfold outer; positivity)).trans ?_
  unfold scale rate
  rw [pow_succ,pow_succ,div_pow]
  exact le_of_eq (by ring)

theorem geom : Summable (fun n : ℕ => scale * rate^n) :=
  (summable_geometric_of_lt_one (by norm_num [rate,outer] : 0 ≤ rate)
     (by norm_num [rate,outer])).mul_left scale

theorem absolute (h : Approx W A) (hz : ‖z‖ ≤ outer) :
    Summable (fun n => ‖step A z n‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (majorant h hz) geom

set_option maxHeartbeats 800000 in
theorem close (h : Approx W A) (hz : ‖z‖ ≤ outer) :
    ‖eval A z - W‖ < delta := by
  have h0 := h 0
  rw [pow_zero,mul_one] at h0
  have hs : ‖∑' n, step A z n‖ ≤ ∑' n, scale * rate^n :=
    (norm_tsum_le_tsum_norm (absolute h hz)).trans
      ((absolute h hz).tsum_le_tsum (majorant h hz) geom)
  rw [tsum_mul_left,tsum_geometric_of_lt_one
    (by norm_num [rate,outer] : 0 ≤ rate) (by norm_num [rate,outer])] at hs
  rw [eval,add_sub_right_comm]
  have hsmall : (1/2:ℝ)^20 + scale * (1-rate)⁻¹ < delta := by
    norm_num [rate,scale,outer,delta]
  calc
    ‖A 0 - W + ∑' n, step A z n‖ ≤ ‖A 0 - W‖ + ‖∑' n, step A z n‖ := norm_add_le _ _
    _ ≤ (1/2:ℝ)^20 + scale * (1-rate)⁻¹ := add_le_add h0 hs
    _ < delta := hsmall

variable [CompleteSpace E]

theorem endpoint (h : Approx W A) : eval A 1 = W := by
  have he (n : ℕ) : A 0 + ∑ j ∈ range n, step A 1 j = A n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,← add_assoc,ih,step,one_pow,one_smul]
      abel
  have hlim : Tendsto A atTop (𝓝 W) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).const_mul ((1/2:ℝ)^20)
    rw [mul_zero] at hl
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
      (fun i => dist_nonneg) (fun i => by rw [dist_eq_norm]; exact h i)
  have hs : Summable (step A 1) := (absolute h (by norm_num [outer])).of_norm
  have ht : Tendsto (fun n => A 0 + ∑ j ∈ range n, step A 1 j) atTop (𝓝 (eval A 1)) :=
    tendsto_const_nhds.add hs.hasSum.tendsto_sum_nat
  simp only [he] at ht
  exact tendsto_nhds_unique ht hlim

end Rising.RankSeries
end
