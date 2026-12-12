import Endpoint.MultiCases
import Endpoint.MultiChargesDef

/-! # Combining the three cost comparisons at degree two -/

open Finset ColoringFiveQuarters Endpoint.Forest Endpoint.Palette.LeafEnergy
open scoped Classical

namespace Endpoint.Multi

variable {V : Type*} [Fintype V] [DecidableEq V] (M : Multi V)
  (L : V → Finset ℕ) (σ : V → ℕ)

theorem winCharge_nonneg (w : V → ℝ) (p : Finset ℕ) (i j : V)
    (f : ↥(Ω M.support L) → ℝ) : 0 ≤ M.winCharge L σ w p i j f :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem chosen_bound {w : V → ℝ} (h : M.Bound L σ w)
    (f : ↥(Ω M.support L) → ℝ) :
    let b := slow (M.rows L σ) (M.weight L σ w) f
    cost (fun k => ∑ i ∈ chooseMin w (M.trees L σ k), M.spare L i) b ≤
      2 * ∑ x, total (M.rows L σ) b x ^ 2 :=
  h _ (fun k => choose_spec w (M.trees_nonempty L σ k)) f

namespace Assembly

variable {p q r a b Y : ℝ} {I J : Type*}

/-- Combining the two induction bounds on the deletion and contraction,
with the price of identifying two signs deduced pair by pair. -/
theorem contracted {S : Finset I} {U V W D : I → ℝ}
    (hy : q ≤ 2 * a) (hc : r ≤ 2 * b)
    (hcharge : p ≤ q + r - ∑ i ∈ S, (U i + V i - 2 * W i))
    (hgen : 2 * a + 2 * b - 2 * ∑ i ∈ S, D i ≤ Y)
    (hsign : ∀ i ∈ S, 2 * D i + 2 * W i ≤ U i + V i) : p ≤ Y := by
  have hs : 2 * ∑ i ∈ S, D i ≤ ∑ i ∈ S, (U i + V i - 2 * W i) := by
    rw [mul_sum]
    exact sum_le_sum fun i hi => le_sub_iff_add_le.mpr (hsign i hi)
  exact hcharge.trans ((sub_le_sub (add_le_add hy hc) hs).trans hgen)

/-- Adjacent endpoints cannot contribute an equal extension. -/
theorem adjacent {S : Finset I} {U V : I → ℝ}
    (hy : q ≤ 2 * a) (hcharge : p ≤ q - ∑ i ∈ S, (U i + V i))
    (hgen : 2 * a ≤ Y) (hu : ∀ i ∈ S, 0 ≤ U i) (hv : ∀ i ∈ S, 0 ≤ V i) : p ≤ Y :=
  hcharge.trans ((sub_le_self q (sum_nonneg fun i hi =>
    add_nonneg (hu i hi) (hv i hi))).trans (hy.trans hgen))

/-- Parallel edges use a disjoint sum of pins at the common endpoint. -/
theorem parallel [Fintype J] {S : Finset I} {U : I → ℝ}
    {B R : J → ℝ} {D : I → J → ℝ}
    (hy : q ≤ 2 * a) (hpin : ∀ j, R j ≤ 2 * B j)
    (hcharge : p ≤ q + ∑ j, R j - ∑ i ∈ S, (U i + U i))
    (hgen : 2 * a + 2 * (∑ j, B j) - 2 * ∑ i ∈ S, ∑ j, D i j ≤ Y)
    (hsign : ∀ i ∈ S, 2 * ∑ j, D i j ≤ 2 * U i) : p ≤ Y := by
  have hp : ∑ j, R j ≤ 2 * ∑ j, B j := by
    rw [mul_sum]
    exact sum_le_sum fun j _ => hpin j
  have hs : 2 * (∑ i ∈ S, ∑ j, D i j) ≤ ∑ i ∈ S, (U i + U i) := by
    rw [mul_sum]
    exact sum_le_sum fun i hi => (hsign i hi).trans_eq (two_mul _)
  exact hcharge.trans ((sub_le_sub (add_le_add hy hp) hs).trans hgen)

end Assembly

end Endpoint.Multi
