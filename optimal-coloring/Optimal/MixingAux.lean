import Optimal.Time
import Potts.Jerrum.HardMixing

/-! # The point-mass entropy bound for palettes of size at most six times the graph order -/

open Finset ColoringFiveQuarters Potts.Jerrum

namespace Optimal

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q t : ℕ} {C κ δ : ℝ}

/-- Use the product space to bound the initial entropy of a deterministic start. -/
theorem tv_of_small_entropy [Nonempty V] (hC : 1 ≤ C) (hk : 0 < κ) (hk1 : κ < 1)
    (hd : 0 < δ) (hd1 : δ ≤ 1 / 2) (hsmall : q ≤ 6 * Fintype.card V)
    (hX : (Ω G (unifList q)).Nonempty) {v : ℝ}
    (hv : v ^ 2 ≤ Real.exp (-(κ / (C * Fintype.card V) * t)) *
      Real.log ((Ω G (unifList q)).card : ℝ))
    (ht : 10 * (C / κ) * Fintype.card V * (1 + Real.log (Fintype.card V / δ)) ≤ t) :
    v ≤ δ := by
  have hn : 1 ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast (show 1 ≤ Fintype.card V from Fintype.card_pos)
  have hpos : (0 : ℝ) < (Ω G (unifList q)).card := Nat.cast_pos.mpr hX.card_pos
  apply time_sq hn hC hk hk1 hd hd1 hpos _ hv ht
  have hcard : ((Ω G (unifList q)).card : ℝ) ≤
      (6 * (Fintype.card V : ℝ)) ^ Fintype.card V := by
    exact_mod_cast (card_Ω_le G q).trans (Nat.pow_le_pow_left hsmall (Fintype.card V))
  simpa only [Real.log_pow] using Real.log_le_log hpos hcard

/-- Passing to the maximum over all proper starts preserves the common TV bound. -/
theorem worst_of_pointwise (hq : G.maxDegree + 2 ≤ q)
    (h : ∀ x ∈ Ω G (unifList q),
      let X := Ω G (unifList q)
      tvDist X (markovPow X (heatBathKernel G (unifList q)) t x) ≤ δ ∧
      tvDist X (markovPow X (jerrumKernel G q) t x) ≤ δ) :
    Endpoint.worstDistance G q hq t ≤ δ ∧ jerrumWorstDistance G q hq t ≤ δ := by
  rw [Endpoint.worstDistance_le_iff, jerrumWorstDistance, Finset.sup'_le_iff]
  exact ⟨fun x hx => (h x hx).1, fun x hx => (h x hx).2⟩

end Optimal
