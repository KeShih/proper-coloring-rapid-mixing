import Potts.Sampling.EstimateProduct
import Potts.Sampling.EstimateTape

/-! # The telescoping estimator from block samplers

Abstract setting: `r` factors `P i ≥ p₀ > 0` and a constant `c ≥ 0`; the
target is `c / ∏ P i`. Row `i` has a block sampler `S i` and an event `E i`
whose probability under `S i` is within `ψ` of `P i` (bias). One batch draws
`N` independent samples per row from consecutive blocks of a fair-bit tape
and outputs `invProd c` of the empirical frequencies (fallback one when a
frequency vanishes). The final estimate is the median of `2s+1` batches.

* `tapeEstimate_success`: Chebyshev's inequality summed over the rows (a union
  bound) gives success probability `3/4` when `4 r ≤ N ψ²` and `4 r ψ ≤ ε p₀`:
  each frequency is then within `ψ` of its mean, hence within `2ψ` of `P i`,
  and `invProd_accuracy` applies.
* `medianEstimate_success`: `s ≥ 4 log(1/δ)` gives success probability `1 - δ`.
-/

open Finset
open scoped Classical

namespace Potts

noncomputable section

variable {α : Type*} {r : ℕ}

/-- Frequency of the event `E i` among the `N` samples of row `i`. -/
def freq {N : ℕ} (E : Fin r → α → Prop) (ω : Fin r × Fin N → α) (i : Fin r) : ℝ :=
  SpareOne.empirical (fun i x => if E i x then 1 else 0) ω i

/-- The telescoping estimate `c / ∏ (frequencies)` from a table of samples. -/
def batchEstimate {N : ℕ} (E : Fin r → α → Prop) (c : ℝ) (ω : Fin r × Fin N → α) : ℝ :=
  invProd c (freq E ω)

/-- One batch read from a tape of `r N B` fair bits: sample `(i, j)` is the
output of `S i` on the block `(i, j)`. -/
def tapeEstimate {B : ℕ} (N : ℕ) (S : Fin r → (Fin B → Bool) → α) (E : Fin r → α → Prop)
    (c : ℝ) (w : Fin (r * N * B) → Bool) : ℝ :=
  batchEstimate E c fun j => S j.1 (splitTable r N B w j)

/-- The median of `2s+1` independent batches read from one flat tape. -/
def medianEstimate {B : ℕ} (N : ℕ) (S : Fin r → (Fin B → Bool) → α) (E : Fin r → α → Prop)
    (c : ℝ) (s : ℕ) (w : Fin ((2 * s + 1) * (r * N * B)) → Bool) : ℝ :=
  SpareOne.median fun i => tapeEstimate N S E c (splitBlocks (2 * s + 1) (r * N * B) w i)

variable {B N : ℕ} {S : Fin r → (Fin B → Bool) → α} {E : Fin r → α → Prop}
  {P : Fin r → ℝ} {p₀ ψ ε c : ℝ}

/-- One batch succeeds with probability at least `3/4`. -/
theorem tapeEstimate_success (hp : 0 < p₀) (hP : ∀ i, p₀ ≤ P i) (hc : 0 ≤ c)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hψ : 0 < ψ) (hψε : 4 * r * ψ ≤ ε * p₀)
    (hN : 4 * r ≤ N * ψ ^ 2) (hS : ∀ i, |blockProb (S i) (E i) - P i| ≤ ψ) :
    3 / 4 ≤ tapeProb fun w : Fin (r * N * B) → Bool =>
      |tapeEstimate N S E c w - c / ∏ i, P i| ≤ ε * (c / ∏ i, P i) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · refine le_of_le_of_eq (by norm_num) (tapeProb_of_forall fun w => ?_).symm
    exact (invProd_accuracy hp hε hε1 hc P _ hP fun i => i.elim0).2
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  let G : (Fin r × Fin N → α) → Prop := fun ω =>
    |batchEstimate E c ω - c / ∏ i, P i| ≤ ε * (c / ∏ i, P i)
  change 3 / 4 ≤ tapeProb fun w => G fun j => S j.1 (splitTable r N B w j)
  rw [tapeProb_table S G]
  refine SpareOne.concentration_of (fun i => univ.image (S i)) (fun i => blockLaw (S i))
    (fun i x => if E i x then 1 else 0) hr (ε := 32 * r * ψ) (by positivity) ?_
    (fun i x _ => blockLaw_nonneg _ _) (fun i => blockLaw_sum _)
    (fun i x _ => by split <;> simp) G fun ω _ hω => ?_
  · rw [div_le_iff₀ (by positivity)]
    have h := mul_le_mul_of_nonneg_left hN (show (0 : ℝ) ≤ 1024 * r ^ 2 by positivity)
    nlinarith
  · refine (invProd_accuracy hp hε hε1 hc P _ hP fun i => ?_).2
    have h1 := hω i
    rw [blockLaw_mean, show 32 * (r : ℝ) * ψ / (32 * r) = ψ by field_simp] at h1
    have h2 : |freq E ω i - P i| ≤ 2 * ψ :=
      (abs_sub_le _ (blockProb (S i) (E i)) _).trans (by
        have h1' : |freq E ω i - blockProb (S i) (E i)| ≤ ψ := h1
        linarith [hS i])
    refine h2.trans ?_
    rw [le_div_iff₀ (by positivity)]
    linarith

/-- The median of `2s+1` batches succeeds with probability at least `1 - δ`. -/
theorem medianEstimate_success (hp : 0 < p₀) (hP : ∀ i, p₀ ≤ P i) (hc : 0 ≤ c)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hψ : 0 < ψ) (hψε : 4 * r * ψ ≤ ε * p₀)
    (hN : 4 * r ≤ N * ψ ^ 2) (hS : ∀ i, |blockProb (S i) (E i) - P i| ≤ ψ)
    {s : ℕ} {δ : ℝ} (hd : 0 < δ) (hs : 4 * Real.log (1 / δ) ≤ s) :
    1 - δ ≤ tapeProb fun w : Fin ((2 * s + 1) * (r * N * B)) → Bool =>
      |medianEstimate N S E c s w - c / ∏ i, P i| ≤ ε * (c / ∏ i, P i) :=
  tapeProb_median _ _ _ (tapeEstimate_success hp hP hc hε hε1 hψ hψε hN hS) hd hs

end

end Potts
