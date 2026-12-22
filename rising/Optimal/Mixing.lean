import Optimal.Contract
import Optimal.Large
import Optimal.MixingAux
import Optimal.Time
import Optimal.TV

/-! # Worst-start mixing of heat bath and Jerrum's chain from approximate tensorization

For a palette of size at most six times the graph order, the point-mass entropy
costs only a logarithmic factor in the graph order. For larger palettes, Hamming
contraction makes the bound independent of the number of colors.
-/

open ColoringFiveQuarters Potts.Jerrum

namespace Optimal

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ} {C κ δ : ℝ}

/-- A common all-times estimate from every proper start for the two exact kernels. -/
theorem mixing_of_at (hAT : AT G q C) (hC : 1 ≤ C) (hq : G.maxDegree + 2 ≤ q)
    (hk : 0 < κ) (hk1 : κ < 1) (hκq : κ * q ≤ (q : ℝ) - G.maxDegree)
    (hd : 0 < δ) (hd1 : δ ≤ 1 / 2)
    (x : V → ℕ) (hx : x ∈ Ω G (unifList q)) (t : ℕ)
    (ht : 10 * (C / κ) * Fintype.card V * (1 + Real.log (Fintype.card V / δ)) ≤ t) :
    let X := Ω G (unifList q)
    tvDist X (markovPow X (heatBathKernel G (unifList q)) t x) ≤ δ ∧
    tvDist X (markovPow X (jerrumKernel G q) t x) ≤ δ := by
  have hn : 1 ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast (show 1 ≤ Fintype.card V from Fintype.card_pos)
  rcases le_or_gt q (6 * Fintype.card V) with hsmall | hlarge
  · have hnC := one_le_mul_of_one_le_of_one_le hC hn
    have hpos := zero_lt_one.trans_le hnC
    have ha := div_pos hk hpos
    have ha1 := (div_le_one hpos).mpr (hk1.le.trans hnC)
    have hq0 : 0 < q := by omega
    have hX : (Ω G (unifList q)).Nonempty := ⟨x, hx⟩
    have hH := tvDist_sq_le_of_ent (heatBath_isRevPSD (G := G) (L := unifList q))
      ha ha1 (heatBath_contract hAT hC hk hk1) x hx t
    have hJ := tvDist_sq_le_of_ent (jerrum_isRevPSD (G := G) hq0) ha ha1
      (jerrum_contract hAT hC hq hk hk1 hκq) x hx t
    exact ⟨tv_of_small_entropy hC hk hk1 hd hd1 hsmall hX hH ht,
      tv_of_small_entropy hC hk hk1 hd hd1 hsmall hX hJ ht⟩
  · obtain ⟨hH, hJ⟩ := large_tv G q hq hlarge x hx t
    exact ⟨time_large hn hC hk hk1 hd hd1 hH ht,
      time_large hn hC hk hk1 hd hd1 hJ ht⟩

/-- The same bound simultaneously controls the two worst-start distances. -/
theorem worst_mixing_of_at (hAT : AT G q C) (hC : 1 ≤ C) (hq : G.maxDegree + 2 ≤ q)
    (hk : 0 < κ) (hk1 : κ < 1) (hκq : κ * q ≤ (q : ℝ) - G.maxDegree)
    (hd : 0 < δ) (hd1 : δ ≤ 1 / 2) (t : ℕ)
    (ht : 10 * (C / κ) * Fintype.card V * (1 + Real.log (Fintype.card V / δ)) ≤ t) :
    Endpoint.worstDistance G q hq t ≤ δ ∧ jerrumWorstDistance G q hq t ≤ δ :=
  worst_of_pointwise hq fun x hx =>
    mixing_of_at hAT hC hq hk hk1 hκq hd hd1 x hx t ht

end Optimal
