import Potts.Hardness.Ports.AsymDefs
import Potts.Hardness.Ports.AsymFarAux

/-! # Layer (ii), §5: separation of the marked edges

Statement moved verbatim from the original `Asymptotic.lean`.  The proof counts bad tuples
in `Ports/AsymFarAux.lean` (`AsymFar.card_not_good_le`: at most
`m² (2Δ + Δ² + 2Δ³) (nΔ)^{m-1}` bad tuples, for every configuration) and converts this
into the relative bound `C (nΔ)^m / n` with `C = m² (2 + Δ + 2Δ²)`. -/

open Finset Filter Topology
open scoped Classical

namespace Potts.Hardness.Ports

noncomputable section

variable {n Δ q d m : ℕ} {B : ℝ}

/-- **Separation** (01 line 96, PORTS §5): on a simple configuration, a uniform tuple of
`m` stubs has distinct, pairwise far-apart edges except with probability `O_{m,Δ}(1/n)`
(bounded degree). -/
theorem card_not_far_le (m Δ : ℕ) :
    ∃ C : ℝ, ∀ (n : ℕ) (σ : Cfg n Δ), IsSimpleCfg σ →
      (#{e : Fin m → Fin n × Fin Δ | ¬ (DistinctEnds σ e ∧ FarPorts σ e)} : ℝ) ≤
        C * ((n : ℝ) * Δ) ^ m / n := by
  refine ⟨(m : ℝ) * m * (2 + Δ + 2 * (Δ : ℝ) ^ 2), fun n σ _ => ?_⟩
  set N := (#{e : Fin m → Fin n × Fin Δ | ¬ (DistinctEnds σ e ∧ FarPorts σ e)} : ℝ)
  have hreal : N ≤ (m : ℝ) * m * (((Δ : ℝ) + Δ + Δ * Δ + Δ * Δ * Δ + Δ * Δ * Δ) *
      ((n : ℝ) * Δ) ^ (m - 1)) := by
    have := (Nat.cast_le (α := ℝ)).2 (AsymFar.card_not_good_le σ m)
    push_cast at this
    exact this
  have htot : N ≤ ((n : ℝ) * Δ) ^ m := by
    have : #{e : Fin m → Fin n × Fin Δ | ¬ (DistinctEnds σ e ∧ FarPorts σ e)} ≤ (n * Δ) ^ m :=
      (Finset.card_filter_le _ _).trans (by simp)
    have := (Nat.cast_le (α := ℝ)).2 this
    push_cast at this
    exact this
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, zero_mul] at hreal ⊢
    simpa using hreal
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, zero_mul, div_zero] at htot ⊢
    simpa [zero_pow hm.ne'] using htot
  rcases Nat.eq_zero_or_pos Δ with rfl | hΔ
  · simp only [Nat.cast_zero, mul_zero] at htot ⊢
    simpa [zero_pow hm.ne'] using htot
  have hpow : ((n : ℝ) * Δ) ^ m = ((n : ℝ) * Δ) ^ (m - 1) * ((n : ℝ) * Δ) := by
    rw [← pow_succ, Nat.sub_add_cancel hm]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [hpow, le_div_iff₀ hn']
  calc N * n ≤ (m : ℝ) * m * (((Δ : ℝ) + Δ + Δ * Δ + Δ * Δ * Δ + Δ * Δ * Δ) *
        ((n : ℝ) * Δ) ^ (m - 1)) * n := mul_le_mul_of_nonneg_right hreal hn'.le
    _ = (m : ℝ) * m * (2 + Δ + 2 * (Δ : ℝ) ^ 2) *
        (((n : ℝ) * Δ) ^ (m - 1) * ((n : ℝ) * Δ)) := by
      ring

end

end Potts.Hardness.Ports
