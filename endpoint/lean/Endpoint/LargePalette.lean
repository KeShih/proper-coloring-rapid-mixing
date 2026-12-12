import Endpoint.Statement
import Endpoint.Dobrushin

/-! # A polynomial worst-start bound independent of an unbounded palette -/

open ColoringFiveQuarters
namespace Endpoint

lemma exp_time {n ε : ℝ} (hn : 1 ≤ n) (hε : 0 < ε) (hε' : ε < 1)
    (t : ℕ) (ht : (n+1)^3 * (1 + Real.log (1/ε)) ≤ (t : ℝ)) :
    n * (1 - (1/n)/n)^t ≤ ε := by
  have hn' : 0 < n := by linarith
  have hz : 0 ≤ Real.log (1/ε) := Real.log_nonneg ((one_le_div hε).mpr hε'.le)
  have h0 : 0 ≤ 1 - (1/n)/n := sub_nonneg.mpr ((div_le_iff₀ hn').mpr
    (by rw [one_mul]; exact ((div_le_one hn').mpr hn).trans hn))
  have hb : (Real.log n + Real.log (1/ε)) * n^2 ≤ t := by
    apply le_trans _ ht
    have l := Real.log_le_sub_one_of_pos hn'
    calc
      _ ≤ ((n+1) * (1 + Real.log (1/ε))) * n^2 :=
        mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hn'.le hz]) (sq_nonneg _)
      _ = n^2 * (n+1) * (1 + Real.log (1/ε)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have hx : (t : ℝ) * (-((1/n)/n)) ≤ Real.log (ε/n) := by
    rw [Real.log_div hε.ne' hn'.ne']
    rw [one_div, Real.log_inv] at hb
    field_simp
    linarith
  calc
    n * (1 - (1/n)/n)^t ≤ n * (Real.exp (-((1/n)/n)))^t := by
      apply mul_le_mul_of_nonneg_left _ hn'.le
      apply pow_le_pow_left₀ h0
      linarith [Real.add_one_le_exp (-((1/n)/n))]
    _ ≤ ε := by
      rw [← Real.exp_nat_mul, mul_comm]
      exact (le_div_iff₀ hn').mp ((Real.exp_le_exp.mpr hx).trans_eq
        (Real.exp_log (div_pos hε hn')))

/-- Unconditional large-palette branch, including a single vertex. -/
theorem largePalette {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (hq : 2 * Fintype.card V < q) :
    guarantee G q (((Fintype.card V : ℝ) + 1) ^ 3) := by
  let n : ℝ := Fintype.card V
  have hn : 1 ≤ n := by
    unfold n
    exact_mod_cast (show 1 ≤ Fintype.card V from Fintype.card_pos)
  have hp : 0 < n := by linarith
  have hdeg : ∀ i, (G.degree i : ℝ) ≤ n - 1 := by
    intro i
    rw [le_sub_iff_add_le]
    unfold n
    exact_mod_cast (show G.degree i + 1 ≤ Fintype.card V from G.degree_lt_card_verts i)
  have hL : ∀ i, G.degree i + 2 ≤ (unifList q i).card := by
    intro i
    simp only [unifList, Finset.card_range]
    have := G.degree_lt_card_verts i
    omega
  have hsize : ∀ x ∈ Ω G (unifList q), ∀ i, n ≤ (availCard G (unifList q) x i : ℝ) := by
    intro x _ i
    have h := availCard_ge_sub_degree G (unifList q) x i
    simp only [unifList, Finset.card_range] at h
    have := G.degree_lt_card_verts i
    unfold n
    exact_mod_cast (by omega : Fintype.card V ≤ availCard G (unifList q) x i)
  have he : 1 - (n-1)/n = 1/n := by field_simp; ring
  have hu := dobrushin hL hdeg hp (by linarith) hsize
  rw [he] at hu
  refine ⟨heatBath_isRevPSD, ?_, ?_⟩
  · intro f
    apply le_trans _ (heatBath_gap hu f)
    apply mul_le_mul_of_nonneg_right _ (finVar_nonneg _ _)
    change 1 / (n+1)^3 ≤ 1/n/n
    field_simp
    nlinarith [show 0 ≤ n^3 by positivity]
  · intro ε hε hε' x hx t ht
    have h0 : 0 ≤ 1 - (1/n)/n := sub_nonneg.mpr ((div_le_iff₀ hp).mpr
      (by rw [one_mul]; exact ((div_le_one hp).mpr hn).trans hn))
    refine (tv_bound_of_contraction G (unifList q) h0 ?_ t hx).trans
      (exp_time hn hε hε' t ht)
    intro f K hK hf
    have h := heat_contraction G (unifList q) hf hK hp hdeg hsize
    rw [he] at h
    exact h

end Endpoint
