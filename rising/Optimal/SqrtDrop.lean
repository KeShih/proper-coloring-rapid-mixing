import Optimal.Cut

/-! # Entropy weights under deletion of a vertex -/

open Finset Real Endpoint.Pinning
noncomputable section
namespace Optimal

private lemma exp_drop {a b : ℝ} (h : b ≤ a) (h' : a - b ≤ 1) :
    ((a - b) / 2) * exp a ≤ exp a - exp b := by
  have h0 : 1 ≤ (1 - (a - b) / 2) * exp (a - b) := by
    refine le_trans (b := (1 - (a - b) / 2) * (a - b + 1)) ?_
      (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by linarith))
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h')]
  have he := mul_le_mul_of_nonneg_right h0 (exp_pos b).le
  rw [mul_assoc, ← exp_add, sub_add_cancel] at he
  linarith

private lemma sqrt_diff {d : ℝ} (hd : 1 ≤ d) :
    sqrt d - sqrt (d - 1) ≤ 1 ∧
    sqrt d ≤ 2 * d * (sqrt d - sqrt (d - 1)) := by
  have h1 := sq_sqrt (show 0 ≤ d by linarith)
  have h2 := sq_sqrt (sub_nonneg.mpr hd)
  constructor
  · nlinarith [sqrt_nonneg (d - 1)]
  · have h : 1 ≤ 2 * sqrt d * (sqrt d - sqrt (d - 1)) := by
      nlinarith [sq_nonneg (sqrt d - sqrt (d - 1))]
    calc
      _ = sqrt d * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h (sqrt_nonneg d)
      _ = _ := by linear_combination 2 * (sqrt d - sqrt (d - 1)) * h1

/-- The total drop from the `d` adjacent deletions, using their common
lower bound `c` on the entropy weights. -/
private lemma degree_drop {c S : ℝ} (hc : 0 < c) (hS : 0 < S)
    (hlarge : (32 / c) ^ 2 ≤ S) (d : ℕ) :
    8 * sqrt ((d : ℝ) / S) * exp (32 / c * sqrt ((d : ℝ) / S)) ≤
      (d : ℝ) * (c * (exp (32 / c * sqrt ((d : ℝ) / S)) -
        exp (32 / c * sqrt (((d : ℝ) - 1) / S)))) := by
  by_cases hd : d = 0
  · simp [hd]
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd
  obtain ⟨h1,h2⟩ := sqrt_diff hd'
  rw [sqrt_div (Nat.cast_nonneg d), sqrt_div (sub_nonneg.mpr hd')]
  let a := 32 / c * (sqrt d / sqrt S)
  let b := 32 / c * (sqrt ((d : ℝ) - 1) / sqrt S)
  have hab : b ≤ a := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (sqrt_le_sqrt (by linarith)) (sqrt_nonneg S)) (by positivity)
  have hdiff : a - b ≤ 1 := by
    unfold a b
    rw [← mul_sub, ← sub_div, ← mul_div_assoc, div_le_iff₀ (sqrt_pos.mpr hS), one_mul]
    exact (mul_le_of_le_one_right (by positivity) h1).trans (le_sqrt_of_sq_le hlarge)
  have hlow : 8 * (sqrt d / sqrt S) ≤ d * (c * ((a - b) / 2)) := by
    calc
      _ ≤ 8 * ((2 * d * (sqrt d - sqrt ((d : ℝ) - 1))) / sqrt S) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h2 (sqrt_nonneg S)) (by norm_num)
      _ = _ := by unfold a b; field_simp; ring
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right hlow (exp_pos a).le
    _ = d * (c * (((a - b) / 2) * exp a)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (exp_drop hab hdiff) hc.le) (Nat.cast_nonneg d)

variable {V : Type}

def sqrtCost (G : SimpleGraph V) [DecidableRel G.Adj] (c S : ℝ) (s : Finset V) (j : V) :=
  exp ((32 / c) * sqrt ((liveDeg G s j : ℝ) / S))

lemma one_le_sqrtCost (G : SimpleGraph V) [DecidableRel G.Adj] {c S : ℝ}
    (hc : 0 < c) (s : Finset V) (j : V) : 1 ≤ sqrtCost G c S s j :=
  one_le_exp_iff.mpr (mul_nonneg (by positivity) (sqrt_nonneg _))

lemma sqrtCost_mono (G : SimpleGraph V) [DecidableRel G.Adj] {c S : ℝ}
    {s t : Finset V} (hc : 0 < c) (hS : 0 < S) (hst : s ⊆ t) (j : V) :
    sqrtCost G c S s j ≤ sqrtCost G c S t j := by
  apply exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact sqrt_le_sqrt (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card (filter_subset_filter (G.Adj j) hst))) hS.le)

variable [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {c S : ℝ} {s : Finset V} {r : V → ℝ}

private lemma sqrtCost_drop (hc : 0 < c) (hS : 0 < S) (hlarge : (32 / c) ^ 2 ≤ S)
    (hr : ∀ i ∈ s, c ≤ r i) (j : V) :
    8 * sqrt ((liveDeg G s j : ℝ) / S) * sqrtCost G c S s j ≤
      ∑ i ∈ s.erase j, r i * (sqrtCost G c S s j - sqrtCost G c S (s.erase i) j) := by
  let B := exp (32 / c * sqrt (((liveDeg G s j : ℝ) - 1) / S))
  have hsub : s.filter (G.Adj j) ⊆ s.erase j := by
    intro i hi
    obtain ⟨his,hij⟩ := mem_filter.mp hi
    exact mem_erase.mpr ⟨hij.ne.symm, his⟩
  have hmono (i : V) : 0 ≤ sqrtCost G c S s j - sqrtCost G c S (s.erase i) j :=
    sub_nonneg.mpr (sqrtCost_mono G hc hS (erase_subset i s) j)
  calc
    _ ≤ liveDeg G s j * (c * (sqrtCost G c S s j - B)) := degree_drop hc hS hlarge _
    _ = ∑ _i ∈ s with G.Adj j _i, c * (sqrtCost G c S s j - B) := by
      rw [sum_const, nsmul_eq_mul]
      rfl
    _ ≤ ∑ i ∈ s with G.Adj j i,
        r i * (sqrtCost G c S s j - sqrtCost G c S (s.erase i) j) := by
      apply sum_le_sum
      intro i hi
      have hd : (liveDeg G (s.erase i) j : ℝ) = (liveDeg G s j : ℝ) - 1 := by
        rw [eq_sub_iff_add_eq, liveDeg, liveDeg, filter_erase]
        exact_mod_cast card_erase_add_one hi
      have hB : B = sqrtCost G c S (s.erase i) j := by rw [sqrtCost, hd]
      rw [hB]
      exact mul_le_mul_of_nonneg_right (hr i (mem_filter.mp hi).1) (hmono i)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun i hi _ =>
      mul_nonneg (hc.le.trans (hr i (mem_of_mem_erase hi))) (hmono i)

/-- The weighted cost after pinning fits the entropy induction. When there
are at least two vertices, the positive cost on the left gives `∑ r > 1`. -/
theorem sqrtCost_step (hc : 0 < c) (hS : 0 < S) (hlarge : (32 / c) ^ 2 ≤ S)
    (hs : 1 < s.card) (hr : ∀ i ∈ s, c ≤ r i)
    (hl : ∀ i ∈ s, 1 - r i ≤ 8 * sqrt ((liveDeg G s i : ℝ) / S)) :
    1 < ∑ i ∈ s, r i ∧ ∀ j ∈ s,
      ∑ i ∈ s.erase j, r i * sqrtCost G c S (s.erase i) j ≤
        ((∑ i ∈ s, r i) - 1) * sqrtCost G c S s j := by
  have hstep (j : V) (hj : j ∈ s) :
      ∑ i ∈ s.erase j, r i * sqrtCost G c S (s.erase i) j ≤
        ((∑ i ∈ s, r i) - 1) * sqrtCost G c S s j := by
    have h := (mul_le_mul_of_nonneg_right (hl j hj)
      (show 0 ≤ sqrtCost G c S s j from (exp_pos _).le)).trans
        (sqrtCost_drop hc hS hlarge hr j)
    simp only [mul_sub, sum_sub_distrib, ← sum_mul] at h
    rw [← sum_erase_add s r hj]
    linarith only [h]
  refine ⟨?_, hstep⟩
  obtain ⟨i,j,hi,hj,hij⟩ := one_lt_card_iff.mp hs
  have hpos : 0 < ∑ k ∈ s.erase j, r k * sqrtCost G c S (s.erase k) j :=
    sum_pos (fun k hk => mul_pos (hc.trans_le (hr k (mem_of_mem_erase hk))) (exp_pos _))
      ⟨i, mem_erase.mpr ⟨hij, hi⟩⟩
  exact sub_pos.mp (pos_of_mul_pos_left (hpos.trans_le (hstep j hj)) (exp_pos _).le)

end Optimal
