import Endpoint.SpareTailCap
import Endpoint.SpareTailJensen

/-! # Retention on histories passing the spare test -/

open Finset ColoringFiveQuarters
open scoped Classical

noncomputable section
namespace Endpoint.History.Frame

variable {V C S : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  [Fintype S] [DecidableEq S] {n q : ℕ} (A : Frame V C) (d : C) (j : S ↪ V)
  (F : (V → C) → ℝ)

private theorem success_exponent {m n p x b : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n)
    (hp : x ≤ p) (hg : 2*b ≤ n * ((1 - Real.exp (-1)) * x / (8 * m))) :
    n * (-(1 - Real.exp (-1)) * p / (8 * m)) + b ≤ -b := by
  have hd : 0 ≤ 1 - Real.exp (-1) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))
  have h : 2*b ≤ n * ((1 - Real.exp (-1)) * p / (8 * m)) :=
    hg.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hp hd) (by positivity)) hn)
  rw [neg_mul,neg_div,mul_neg]
  linarith only [h]

/-- On each nonexceptional starting coloring, it suffices to bound the
probability that a tested site loses more than half of its available pool. -/
theorem rejection_of_pool (bad : (V → C) → Prop) [DecidablePred bad]
    (H : Finset V) (b ζ c : ℝ) (hq : ∀ v, A.graph.degree v ≤ q)
    {a : ℝ} (ha : 0 < a) (ht' : n ≤ Fintype.card S)
    (ht : (n : ℝ) ≤ Real.exp (-2 / a) * Fintype.card S)
    (hnear : ∀ v ∈ H, ζ * q ≤ (A.near j v).card)
    (hgain : 2 * b ≤ n * ((1 - Real.exp (-1)) * (ζ * q) / (8 * Fintype.card S)))
    (hpool : ∀ σ ∈ A.space, ¬ bad σ → ∀ v ∈ H, (∑ h : Record S V C n with
      Order.Small A.graph j (a * q) (Order.selected h.1) ∧
      2 * ((A.pool d j h v).card : ℝ) < (A.near j v).card, A.joint d j h σ) ≤
        Real.exp (-c * (ζ * q) / 4)) :
    A.varianceSeq d j F n ≤
      (∑ h : Record S V C n with A.accept d j (a * q) H b n h,
        A.ord d j h * (A.endFrame d j h).spread (A.endMean d j F h)) +
        (finE A.space (Order.exception bad F) +
          (Fintype.card V * Real.exp (-(q : ℝ)) +
            H.card * (Real.exp (-c * (ζ * q) / 4) + Real.exp (-b))) *
              finNormSq A.space F) := by
  refine A.rejection_variance d j F bad (A.accept d j (a * q) H b n) ht' (by positivity) ?_
  intro σ hσ hb
  refine A.reject_bound d j σ (a * q) H b (A.cap_tail d j σ hσ hq ha ht' ht)
    (hpool σ hσ hb) ?_
  intro v hv
  exact (A.success_tail d j σ v ht' hσ b).trans
    (Real.exp_le_exp.mpr (success_exponent (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (hnear v hv) hgain))

end Endpoint.History.Frame
