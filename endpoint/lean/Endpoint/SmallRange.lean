import Endpoint.SmallRangeDegree
import Endpoint.SmallRangeDense
import Endpoint.TwiceDegree

/-! # Three unconditional ranges for the ordinary heat bath -/

namespace Endpoint

universe u

/-- The degree and density tests use only the input graph and the palette size. -/
def KnownRange {W : Type u} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (q K : ℕ) : Prop :=
  (∀ v, (G.degree v : ℝ) ≤ K * Real.log ((Fintype.card W : ℝ) + 1)) ∨
  (∀ v, 2 * G.degree v < q) ∨
  (999 * q ≤ 1000 * Fintype.card W ∧ 1000 * Fintype.card W ≤ 1001 * q ∧
    ∀ v, 1000 * (Fintype.card W - 1 - G.degree v) ≤ q)

/-- One exponent covers all three ranges and all starting colorings. -/
theorem known_ranges (K : ℕ) :
    ∃ C : ℕ, 0 < C ∧
      ∀ (W : Type u) [Fintype W] [DecidableEq W] [Nonempty W]
        (G : SimpleGraph W) [DecidableRel G.Adj] (q : ℕ),
        (∀ v, G.degree v + 2 ≤ q) → KnownRange G q K →
        guarantee G q (((Fintype.card W : ℝ) + 1) ^ C) := by
  obtain ⟨D, _, hdense⟩ := dense_island_mixing.{u}
  refine ⟨max (K+4) D, by omega, ?_⟩
  intro W _ _ _ G _ q hdeg hr
  have hn : 1 ≤ (Fintype.card W : ℝ) + 1 := le_add_of_nonneg_left (by positivity)
  rcases hr with hlog | hlarge | ⟨hlo, hhi, hdef⟩
  · exact (log_degree_mixing hdeg hlog).mono (by positivity)
      (pow_le_pow_right₀ hn (le_max_left _ _))
  · exact (above_twice_degree G q hdeg hlarge).mono (by positivity)
      (pow_le_pow_right₀ hn (by omega))
  · exact (hdense W G q hdeg hlo hhi hdef).mono (by positivity)
      (pow_le_pow_right₀ hn (le_max_right _ _))

/-- A test estimate only on graphs outside these ranges suffices. -/
theorem statement_of_remaining_tests (K J : ℕ)
    (h : ∀ (W : Type u) [Fintype W] [DecidableEq W] [Nonempty W]
      (G : SimpleGraph W) [DecidableRel G.Adj] (q : ℕ),
      (∀ v, G.degree v + 2 ≤ q) → ¬ KnownRange G q K → q ≤ 2 * Fintype.card W →
      testBound G q (1 / (((Fintype.card W : ℝ) + 1) ^ J))) :
    Statement.{u} := by
  obtain ⟨C, _, hgood⟩ := known_ranges.{u} K
  refine ⟨max C (J+3), by omega, ?_⟩
  intro W _ _ _ G _ q hdeg
  have hn : 1 ≤ (Fintype.card W : ℝ) + 1 := le_add_of_nonneg_left (by positivity)
  by_cases hr : KnownRange G q K
  · exact (hgood W G q hdeg hr).mono (by positivity) (pow_le_pow_right₀ hn (le_max_left _ _))
  have hsmall : q ≤ 2 * Fintype.card W := by
    by_contra! hq
    apply hr
    refine Or.inr (Or.inl (fun v => ?_))
    have := G.degree_lt_card_verts v
    omega
  obtain ⟨v⟩ := ‹Nonempty W›
  have hq : 0 < q := lt_of_lt_of_le (by omega) (hdeg v)
  exact (guarantee_of_testBound hq hsmall (h W G q hdeg hr hsmall)).mono
    (by positivity) (pow_le_pow_right₀ hn (le_max_right _ _))

end Endpoint
