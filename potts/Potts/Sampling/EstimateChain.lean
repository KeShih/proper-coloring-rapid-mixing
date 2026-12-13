import Potts.Sampling.Estimate
import Potts.Sampling.Main

/-! # Plugging the fair-bit chain sampler into the estimator

The chain workstream (`Potts.Sampling.Main`) provides, for any instance
satisfying its hypotheses, a fair-bit sampler `Sampling.sampler` that is within
total variation `ψ` of the normalized weight (`Sampling.sampler_event`). This file
checks that every residual instance of the blank-pin telescope satisfies those
hypotheses (lists, blank activities and the unit-mass spare condition with
`a = l₀ = λ`), so that the residual chain samplers form a `ResidualSampler`
(`residualSampler_chain`), and states the resulting end-to-end estimate of `Z_λ`
with the chain workstream's explicit parameters (`potts_estimate_chain`).

The estimation layer itself (`Potts.Sampling.Estimate`) does not import
`Potts.Sampling.Main`; this file connects the two.
-/

open Finset

namespace Potts

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
  {G : SimpleGraph V} [DecidableRel G.Adj] {β : Sym2 V → ℝ} {A : V → Finset ℕ} {p : ℕ}

variable (G β A p) in
/-- The `t`-step chain sampler of the residual instance `k` (common activity `l`). -/
def chainSampler (ord : Fin n ≃ V) (l : ℝ) (r D t : ℕ) (k : Fin n) :
    (Fin (t * Sampling.bitsPerStep V r D) → Bool) → V → ℕ :=
  Sampling.sampler G β (pinLam (fun _ => l) ord k) (pinList A ord k) p r D t

/-- The residual chain samplers meet the sampler interface of the estimator,
assuming nonnegative effective spares at the movable sites. -/
theorem residualSampler_chain (hA : ∀ v, A v ⊆ range p)
    (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1) {Q : ℕ} (hQ : ∀ v, (A v).card ≤ Q)
    {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) (ord : Fin n ≃ V)
    (hs : ∀ i, Movable A (fun _ => l) i → 0 ≤ effSpare G β A i)
    {r : ℕ} (hr : p + Fintype.card V ≤ 2 ^ r) {ψ : ℝ} (hψ : 0 < ψ) {t D : ℕ}
    (ht : 2 * 4 ^ r / l * (Fintype.card V * Real.log ((Q + 1) / l) +
      2 * Real.log (2 / ψ)) ≤ t)
    (hD : (t : ℝ) * (G.edgeFinset.card + 2 * Fintype.card V + 1) ≤ ψ / 2 * 2 ^ D) :
    ResidualSampler G β (fun _ => l) A p ord (chainSampler G β A p ord l r D t) ψ := by
  intro k
  apply tvClose_of_event
  intro E _
  exact Sampling.sampler_event (pinList_subset ord hA k) hβ
    (pinLam_bounds ord k fun _ => ⟨hl, hl1⟩) hl (le_pinLam ord k hl1 fun _ => le_rfl)
    (pinList_card_le ord k hQ) hr hl hl1
    (spare_condition_pin_unit G β ord fun i hi => by simpa using hs i hi) hψ ht hD E

/-- **End-to-end estimate of `Z_λ`** with the chain workstream's explicit
parameters: `r` label bits, `t` steps and precision `D` at accuracy
`ψ = samplerAcc n Q λ ε`, so each sample reads `B = t · bitsPerStep` fair bits. -/
theorem potts_estimate_chain (hA : ∀ v, A v ⊆ range p)
    (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1) {Q : ℕ} (hQ : ∀ v, (A v).card ≤ Q)
    {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) (ord : Fin n ≃ V) (hn : 0 < n)
    (hs : ∀ i, Movable A (fun _ => l) i → 0 ≤ effSpare G β A i)
    {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hd : 0 < δ) (hd1 : δ ≤ 1) :
    let ψ := samplerAcc n Q l ε
    let r := Sampling.labelBits p (Fintype.card V)
    let t := Sampling.numSteps (Fintype.card V) Q r l l ψ
    let D := Sampling.precision t G.edgeFinset.card (Fintype.card V) ψ
    let B := t * Sampling.bitsPerStep V r D
    (tapeLength n Q l ε δ B : ℝ) ≤
      65 * (8 * Real.log (1 / δ) + 3) * (n : ℝ) ^ 4 * ((Q : ℝ) + 1) ^ 2 *
        (1 / l) ^ 2 * (1 / ε) ^ 2 * B ∧
    1 - δ ≤ tapeProb fun w : Fin (tapeLength n Q l ε δ B) → Bool =>
      |pottsEstimate p ord l (batchCount δ) (sampleCount n Q l ε)
          (chainSampler G β A p ord l r D t) w - partZ G β (fun _ => l) A p| ≤
        ε * partZ G β (fun _ => l) A p := by
  intro ψ r t D B
  have hψ : 0 < ψ := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [ψ, samplerAcc, pinFloor]
    positivity
  exact potts_estimate hA hβ hQ hl hl1 ord hn hε hε1 hd hd1 _
    (residualSampler_chain hA hβ hQ hl hl1 ord hs (Sampling.le_two_pow_labelBits p _) hψ
      (Nat.le_ceil _) (Sampling.precision_spec _ _ _ hψ))

end

end Potts
