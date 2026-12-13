import NoSpare.Estimate

/-! # Counting list colorings under bounded blank proliferation

For lists with `|A v| ≥ deg v` and proliferation ratio `K ≥ 1`, run the
estimator of the weighted partition function at activity `1/M` with
`M = ⌈8K/ε⌉` and relative accuracy `ε/2`. The median of `2r+1` batches
is a relative `ε` approximation of the number of proper list colorings
with probability at least `1 - δ`.
-/

open Finset ColoringFiveQuarters SpareOne
open scoped Classical

namespace NoSpare.Estimate

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (O : EdgeOrder G) (A : V → Finset ℕ) (p : ℕ) (rank : V → ℕ)

noncomputable section

/-- The inverse activity used for counting. -/
def activity (K ε : ℝ) : ℕ := ⌈8 * K / ε⌉₊

/-- Probability that the median estimate is within relative error `ε` of the count. -/
def countSuccess (K ε : ℝ) (r : ℕ) : ℝ :=
  let M := activity K ε
  let m := G.edgeFinset.card
  ∑ ω ∈ Fintype.piFinset (fun _ : Fin (2 * r + 1) => trials (spaces O A p) (samples M m (ε / 2))),
    if |median (fun j => estimate O A M (ω j)) - (Ω G A).card| ≤ ε * (Ω G A).card then
      ∏ j, weight (run O A p rank M (steps p M (Fintype.card V) m (ε / 2))) (ω j) else 0

variable {O A p rank}

theorem activity_pos {K ε : ℝ} (hK : 1 ≤ K) (hε : 0 < ε) : 0 < activity K ε :=
  Nat.ceil_pos.mpr (div_pos (by linarith) hε)

theorem activity_bound {K ε : ℝ} (hK : 1 ≤ K) (hε : 0 < ε) :
    8 * ((1 / (activity K ε : ℝ)) * K) ≤ ε := by
  have hM : (0 : ℝ) < activity K ε := by exact_mod_cast activity_pos hK hε
  have hc : 8 * K / ε ≤ activity K ε := Nat.le_ceil _
  rw [div_le_iff₀ hε] at hc
  rw [one_div_mul_eq_div, ← mul_div_assoc, div_le_iff₀ hM]
  linarith

/-- The general list theorem: an FPRAS for proper list colorings with
`|A v| ≥ deg v`, assuming proliferation ratio `K`. -/
theorem list_count [Nonempty V] (hA : ∀ v, A v ⊆ range p)
    (hd : ∀ v, G.degree v ≤ (A v).card) (hr : Function.Injective rank)
    {K : ℝ} (hK : Proliferation G A p K) (hK1 : 1 ≤ K)
    {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ) {r : ℕ}
    (hrδ : 4 * Real.log (1 / δ) ≤ r) :
    1 - δ ≤ countSuccess O A p rank K ε r := by
  have hM := activity_pos hK1 hε
  have hmed := median_success (O := O) (rank := rank) (M := activity K ε) hA hd hr hM
    (half_pos hε) (by linarith) hδ hrδ
  have hL := law (O := O) hA hr hM
    (steps p (activity K ε) (Fintype.card V) G.edgeFinset.card (ε / 2))
    (samples (activity K ε) G.edgeFinset.card (ε / 2))
  refine hmed.trans (sum_le_sum fun ω hω => ?_)
  have hw : 0 ≤ ∏ j, weight (run O A p rank (activity K ε)
      (steps p (activity K ε) (Fintype.card V) G.edgeFinset.card (ε / 2))) (ω j) :=
    prod_nonneg fun j _ => hL.1 _ (Fintype.mem_piFinset.mp hω j)
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (count_of_Z hA hK (by linarith) (by positivity) (activity_bound hK1 hε)
      hε hε1 h1) h2
  · exact hw
  · exact le_rfl

end
end NoSpare.Estimate
