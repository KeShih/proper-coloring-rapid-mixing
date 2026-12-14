import Endpoint.Dobrushin

/-! # A common total variation bound from Hamming contraction -/

open ColoringFiveQuarters Endpoint

namespace Optimal

/-- Iterate a one-step Hamming bound on proper colourings and average over
the uniform stationary law. The estimate applies to both update kernels. -/
theorem tv_of_large_contraction {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (M : (V → ℕ) → (V → ℕ) → ℝ)
    (hM : IsRevPSDChain (Ω G (unifList q)) M)
    (h : ∀ (f : (V → ℕ) → ℝ) (K : ℝ), 0 ≤ K → HamBound G (unifList q) f K →
      HamBound G (unifList q) (markovApply (Ω G (unifList q)) M f)
        ((1 - 1 / (3 * (Fintype.card V : ℝ))) * K))
    (x : V → ℕ) (hx : x ∈ Ω G (unifList q)) (t : ℕ) :
    tvDist (Ω G (unifList q)) (markovPow (Ω G (unifList q)) M t x) ≤
      (Fintype.card V : ℝ) * Real.exp (-(t : ℝ) / (3 * Fintype.card V)) := by
  let S := Ω G (unifList q)
  let r := 1 - 1 / (3 * (Fintype.card V : ℝ))
  have hn : 1 ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast (show 1 ≤ Fintype.card V from Fintype.card_pos)
  have hn3 : (0 : ℝ) < 3 * Fintype.card V := by linarith
  have hr : 0 ≤ r := sub_nonneg.mpr ((div_le_one hn3).mpr (by linarith))
  obtain ⟨f, hf, ht⟩ := tv_test S (markovPow S M t x)
  have hall : ∀ k : ℕ,
      HamBound G (unifList q) (markovApply S (markovPow S M k) f) (r ^ k * 2) := by
    intro k
    induction k with
    | zero =>
      intro a ha b hb
      rw [markovApply_zero S M ha, markovApply_zero S M hb, pow_zero, one_mul]
      exact HamBound.of_bounded G (unifList q) hf a ha b hb
    | succ k ih =>
      rw [markovApply_succ, pow_succ', mul_assoc]
      exact h _ (r ^ k * 2) (by positivity) ih
  let F := markovApply S (markovPow S M t) f
  have hex : S.Nonempty := ⟨x, hx⟩
  have he : 2 * tvDist S (markovPow S M t x) = finE S (fun y => F x - F y) := by
    rw [ht, finE_sub, finE_const S hex, markovPow_stationary S M hM]
    rfl
  have hd : finE S (fun y => F x - F y) ≤ finE S (fun _ => r ^ t * 2 * Fintype.card V) :=
    finE_mono S fun y hy =>
      ((abs_le.mp (hall t x hx y hy)).2).trans
        (mul_le_mul_of_nonneg_left (ham_le x y) (by positivity))
  rw [finE_const S hex, ← he] at hd
  have hstep : r ≤ Real.exp (-(1 / (3 * (Fintype.card V : ℝ)))) := by
    unfold r
    linarith [Real.add_one_le_exp (-(1 / (3 * (Fintype.card V : ℝ))))]
  calc
    tvDist S (markovPow S M t x) ≤ (Fintype.card V : ℝ) * r ^ t := by linarith
    _ ≤ (Fintype.card V : ℝ) * Real.exp (-(1 / (3 * (Fintype.card V : ℝ)))) ^ t :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hstep t) (Nat.cast_nonneg _)
    _ = _ := by
      rw [← Real.exp_nat_mul]
      congr 2
      ring

end Optimal
