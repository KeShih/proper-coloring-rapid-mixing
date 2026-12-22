import RankDeletion

/-!
# Exceptional edge costs in the centered expansion

The combinatorial input counts the paths left between branch vertices
and marks and the ordinary edges incident with selected error operators.
Only the nonnegative part of graph excess is needed.
-/

open Finset
noncomputable section
namespace Rising.RankPrice
open Rising.Polymer

def outer : ℝ := 201/200
def slack : ℝ := 1001/1000
def delta : ℝ := 1/65536

theorem series_error :
    (1/2:ℝ)^20 * (1+3*(outer/2)/(1-outer/2)) < delta := by
  norm_num [outer,delta]

theorem allowance : outer * slack * (1+90*delta) ≤ disk := by
  norm_num [outer,slack,delta,disk]

theorem cuts {m v b r t k a p : ℕ} (leaves : b ≤ k) (pairs : 2*r ≤ k)
    (degree : a + 2*v ≤ 2*t + 4*r + 2*m + b)
    (split : 2*p + 6*v ≤ 6*m + 2*b + 2*k) :
    a ≤ 2*t + 2*(m-v) + 3*k ∧ p ≤ 3*(m-v) + 2*k := by omega

theorem term {p a t e k : ℕ} (hp : p ≤ 3*e+2*k) (ha : a ≤ 2*t+2*e+3*k) :
    (5:ℝ)^p * 3^a * (10*delta)^t ≤ (1125:ℝ)^e * 675^k * (90*delta)^t := by
  have hd : 0 < delta := by norm_num [delta]
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 5) hp)
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) ha)
      (by positivity) (by positivity)) (by positivity : 0 ≤ (10*delta)^t)) ?_
  rw [pow_add,pow_add,pow_add,pow_mul,pow_mul,pow_mul,pow_mul,pow_mul]
  have he : (1125:ℝ) = 5^3 * 3^2 := by norm_num
  have hk : (675:ℝ) = 5^2 * 3^3 := by norm_num
  have ht : (90:ℝ)*delta = 3^2 * (10*delta) := by ring
  rw [he,hk,ht]
  simp only [mul_pow]
  exact le_of_eq (by ring)

theorem dilute {m e : ℕ} (he : 61*e ≤ m) : (1125:ℝ)^e ≤ (9/8:ℝ)^m := by
  have h : (1125:ℝ) ≤ (9/8:ℝ)^61 := by norm_num
  refine le_trans (pow_le_pow_left₀ (by norm_num) h e) ?_
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) he

theorem after_sum {m e k : ℕ} (he : 61*e ≤ m) :
    (outer * slack / 2)^m * 1125^e * 675^k * (1+90*delta)^m ≤
    675^k * (9*disk/16)^m := by
  have ho : 0 < outer := by norm_num [outer]
  have hs : 0 < slack := by norm_num [slack]
  have hd : 0 < delta := by norm_num [delta]
  calc
    _ ≤ (outer * slack / 2)^m * (9/8:ℝ)^m * 675^k * (1+90*delta)^m :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (dilute he) (by positivity)) (by positivity)) (by positivity)
    _ = 675^k * (outer * slack / 2 * (9/8) * (1+90*delta))^m := by
      rw [mul_pow (outer * slack / 2 * (9/8)),mul_pow (outer * slack / 2)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith only [allowance]) m) (by positivity)

theorem final_constant (k : ℕ) : (60000:ℝ)^k ≤ ((2:ℝ)^16)^k :=
  pow_le_pow_left₀ (by norm_num) (by norm_num) _

end Rising.RankPrice
end
