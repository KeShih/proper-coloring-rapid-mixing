import Targets.Finite

/-! The last step of Part V. Here the marks, their masses and the two
comparison estimates are inputs. This file does not construct the marks
or prove the localization and energy estimates for graph colorings. -/

set_option autoImplicit false
noncomputable section
open Finset Filter
namespace Forest.LastStep

/-- A finite family of marked moves with weights [·] from Section 17.
Size is the number of vertices of T. The statistic inside is |T ∩ S|. -/
structure Marks where
  count : ℕ
  weight : Fin count → ℝ
  nonneg : ∀ i, 0 ≤ weight i
  size : Fin count → ℕ
  inside : Fin count → ℕ

namespace Marks

variable (a : Marks)

def mass : ℝ := ∑ i, a.weight i
def first : ℝ := ∑ i, a.weight i * a.size i
def localFirst : ℝ := ∑ i, a.weight i * a.inside i
def small (m : ℕ) : ℝ := ∑ i, if a.size i ≤ m then a.weight i else 0

/-- The contribution from trees larger than m bounds their total weight
times m. There is no division by a possibly small total mass. -/
theorem tail (m : ℕ) : m * (a.mass - a.small m) ≤ a.first := by
  unfold first mass small
  rw [← sum_sub_distrib, mul_sum]
  refine sum_le_sum fun i _ => ?_
  split
  · rw [sub_self, mul_zero]
    exact mul_nonneg (a.nonneg i) (Nat.cast_nonneg _)
  · rename_i hi
    rw [sub_zero, mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (le_of_not_ge hi)) (a.nonneg i)

/-- The two weighted inequalities at θ = 1/(2K) force a finite lower bound
on small-tree mass, up to the two unnormalized comparison errors. -/
theorem obstruction (m : ℕ) {K C e d : ℝ} (hK : 0 < K)
    (pair : a.first ≤ K * a.localFirst + e)
    (loc : a.localFirst ≤ 1 / (2*K) * a.first + C * a.mass + d) :
    (m - 2*K*C) * a.mass ≤ m * a.small m + 2*(e + K*d) := by
  have h := mul_le_mul_of_nonneg_left loc hK.le
  rw [mul_add, mul_add, ← mul_assoc, show K * (1 / (2*K)) = 1/2 by field_simp] at h
  linarith only [a.tail m, pair, h]

end Marks

/-- Smaller than every fixed inverse power eventually. -/
def negligible (n : ℕ → ℕ) (x : ℕ → ℝ) : Prop :=
  ∀ p : ℕ, ∀ᶠ j in atTop, |x j| * (n j : ℝ)^p ≤ 1

/-- Section 22 in unnormalized form. Given the two comparisons,
polynomially visible mass and negligible mass on every bounded size are
incompatible. The index j can range over arbitrary growing graph sizes. -/
theorem no_slow_sequence (a : ℕ → Marks) (n : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (p : ℕ) (mass : ∀ᶠ j in atTop, 1 ≤ (a j).mass * (n j : ℝ)^p)
    (small : ∀ m, negligible n (fun j => (a j).small m))
    {K C : ℝ} (hK : 0 < K) {e d : ℕ → ℝ} (he : negligible n e) (hd : negligible n d)
    (pair : ∀ᶠ j in atTop, (a j).first ≤ K * (a j).localFirst + e j)
    (loc : ∀ᶠ j in atTop, (a j).localFirst ≤
      1 / (2*K) * (a j).first + C * (a j).mass + d j) :
    False := by
  obtain ⟨m, hm⟩ := exists_nat_gt (2*K*C+1)
  obtain ⟨b, hb⟩ := exists_nat_gt ((m : ℝ) + 2*(1+K))
  obtain ⟨j, hn', hw, ht, hl, hs, he', hd'⟩ :=
    ((hn.eventually (eventually_ge_atTop b)).and (mass.and (pair.and
      (loc.and ((small m (p+1)).and ((he (p+1)).and (hd (p+1)))))))).exists
  have hb' : (b : ℝ) ≤ n j := by exact_mod_cast hn'
  have hc : 1 ≤ (m : ℝ) - 2*K*C := by linarith only [hm]
  have hj : (n j : ℝ) ≤ ((m : ℝ) - 2*K*C) * (a j).mass * (n j : ℝ)^(p+1) := by
    rw [pow_succ, ← mul_assoc, mul_assoc ((m : ℝ) - 2*K*C)]
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) (hc.trans (le_mul_of_one_le_right (zero_le_one.trans hc) hw))
  have h := hj.trans (mul_le_mul_of_nonneg_right ((a j).obstruction m hK ht hl)
    (by positivity : 0 ≤ (n j : ℝ)^(p+1)))
  have drop : ∀ x : ℝ, |x| * (n j : ℝ)^(p+1) ≤ 1 → x * (n j : ℝ)^(p+1) ≤ 1 :=
    fun x h => (mul_le_mul_of_nonneg_right (le_abs_self x) (by positivity)).trans h
  linarith only [h, hb, hb', drop _ he', mul_le_mul_of_nonneg_left (drop _ hs)
    (Nat.cast_nonneg m), mul_le_mul_of_nonneg_left (drop _ hd') hK.le]

end Forest.LastStep
