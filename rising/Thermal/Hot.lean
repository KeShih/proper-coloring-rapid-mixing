import Thermal.Coupon
import Thermal.Clock
import Thermal.Reversible
import Thermal.Tensor
/-! Worst-start positive-temperature mixing with no dependence on the minimum atom. -/
open Finset Real
noncomputable section
namespace Thermal
variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ} {ε B A δ : ℝ} {t : ℕ}

lemma positive_mixing (he : 0 < ε) (hB : 0 < B) (h : Allowed ε G.maxDegree q B)
    (hAT : AT (law G hB) q A) (hA : 1 ≤ A) (hd : 0 < δ) (hd1 : δ ≤ 1/2)
    (ht : threshold A (ε/(1+ε))⁻¹ * Fintype.card V * log (Fintype.card V / δ) ≤ t)
    (x : V → ℕ) (hx : x ∈ states G q B) :
    distance G q B t x ≤ δ := by
  have hn : 1 ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast (show 1 ≤ Fintype.card V from Fintype.card_pos)
  have hk : 0 < ε/(1+ε) := by positivity
  have hq : 0 < (q : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) h.1)
  have hg : ε/(1+ε)*q ≤ spare G q B := surplus he h
  have hs := (mul_pos hk hq).trans_le hg
  obtain ⟨u,v,rfl,hu,hv⟩ :=
    split_clock hn hd hd1 (inv_pos.mpr hk) (zero_lt_one.trans_le hA) ht
  rw [states_positive hB] at hx
  rw [distance_eq G hB hx]
  apply (coupon h.2.2.1 hk hs hg hAT hA hx (half_pos hd) hv u
    (initial_density _ hx) (initial_warm _ hB _ _)).trans
  rw [card_univ]
  linarith

end Thermal
