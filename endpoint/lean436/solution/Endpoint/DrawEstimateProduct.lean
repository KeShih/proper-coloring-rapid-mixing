import Endpoint.ScoreParent

/-! # The product correction for eight masked terms -/

open Finset
open scoped Classical

namespace Endpoint.Masks

private lemma factor_bound {b z m V c q : ℝ} (hc : 0 < c) (hq : 0 < q)
    (hm : c * q / 2 ≤ m) (hz : |z - m| ≤ V) (hb : |b - m| ≤ V) :
    |1 - b / max z (c * q / 2)| ≤ (4/c) * V / q := by
  let Z := max z (c * q / 2)
  have hv : 0 ≤ V := (abs_nonneg _).trans hz
  have hZ : |Z - m| ≤ V := by
    rw [abs_le] at hz ⊢
    constructor
    · exact hz.1.trans (sub_le_sub (le_max_left z (c*q/2)) le_rfl)
    · rw [sub_le_iff_le_add]
      exact max_le (by linarith) (by linarith)
  have he : 0 < Z := lt_of_lt_of_le (by positivity : 0 < c * q / 2) (le_max_right _ _)
  calc
    _ = |Z - b| / Z := by
      have h : 1 - b / Z = (Z - b) / Z := by rw [sub_div, div_self he.ne']
      change |1 - b / Z| = _
      rw [h, abs_div, abs_of_pos he]
    _ ≤ (V + V) / (c * q / 2) := by
      refine div_le_div₀ (by positivity) ?_ (by positivity) (le_max_right _ _)
      exact (abs_sub_le _ m _).trans (add_le_add hZ ((abs_sub_comm _ _).le.trans hb))
    _ = _ := by field_simp; ring

/-- A bound that is valid pointwise, even with dependent masks. -/
theorem remainder_eight (B : ℕ → ℝ) {m c q : ℝ} (hc : 0 < c) (hq : 0 < q)
    (hm : c * q / 2 ≤ m) :
    remainder B (max (B 8) (c * q / 2)) 8 ^ 2 ≤
      (4/c)^16 * (∑ j ∈ range 9, |B j - m| ^ 16) / q^16 := by
  obtain ⟨i,hi,hmax⟩ := exists_max_image (range 9) (fun j => |B j - m|)
    ⟨8,by decide⟩
  let V := |B i - m|
  have hf (j : ℕ) (hj : j ∈ range 8) :
      |1 - B j / max (B 8) (c * q / 2)| ≤ (4/c) * V / q :=
    factor_bound hc hq hm (hmax 8 (by decide))
      (hmax j (range_mono (by decide : 8 ≤ 9) hj))
  have hprod : |remainder B (max (B 8) (c * q / 2)) 8| ≤ ((4/c) * V / q)^8 := by
    rw [remainder, Finset.abs_prod]
    simpa only [prod_const, card_range] using prod_le_prod₀
      (fun j _ => abs_nonneg _) hf
  calc
    _ ≤ (((4/c) * V / q)^8)^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hprod 2
    _ = (4/c)^16 * V ^ 16 / q^16 := by rw [← pow_mul, div_pow, mul_pow]
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left
        (single_le_sum (f := fun j => |B j - m| ^ 16) (fun j _ => by positivity) hi)
        (by positivity)

end Endpoint.Masks
