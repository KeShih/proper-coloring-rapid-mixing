import Potts.Sampling.EstimatePin
import Potts.Sampling.EstimateBatch

/-! # Estimating the extended partition function from approximate samples

This file assembles the estimation layer of the heterogeneous List Potts
FPRAS (COUNT.md §4, FLAGS.md §4) for one instance with a common blank
activity `0 < λ ≤ 1`. The target is
`Z_λ = partZ G β (fun _ => λ) A p = ∑ₓ weight x`.

**Sampler interface (supplied by the chain workstream).** For an ordering
`ord : Fin n ≃ V` of the sites and every `k : Fin n`, a block sampler
`samp k : (Fin B → Bool) → (V → ℕ)` reads `B` fair bits and returns a state
whose law is within total variation `ψ` of the normalized weight of the
residual instance `k` (sites `ord 0, …, ord (k-1)` pinned blank). This is
`ResidualSampler`. The required accuracy is `ψ = samplerAcc n Q λ ε`, where
`Q` bounds the sizes of the public lists. `tvClose_of_sum_abs` converts an
`ℓ¹` bound and `tvClose_of_event` an event bound into this form;
`Potts.Sampling.EstimateChain` plugs in the chain workstream's sampler.

**Estimator.** Batch: `N = sampleCount n Q λ ε` samples per factor, each from
its own block; output `λⁿ / ∏ₖ (frequency of a blank at ord k)`, or one if a
frequency vanishes. Final estimate: median of `2s+1` batches with
`s = batchCount δ`. Everything is a function of a single flat tape of
`tapeLength n Q λ ε δ B = (2s+1) · n · N · B` fair bits.

**Guarantee** (`potts_estimate`): with probability at least `1 - δ` over the
tape, `|Ẑ - Z_λ| ≤ ε Z_λ`, and
`tapeLength ≤ 65 (8 log(1/δ) + 3) n⁴ (Q+1)² λ⁻² ε⁻² B`.

Parameters: `p₀ = λ/(λ+Q)` bounds every telescoping factor from below
(`pinProb_ge`), `ψ = p₀ ε/(4n)`, `N = ⌈4n/ψ²⌉`, `s = ⌈4 log(1/δ)⌉`.
Concentration is Chebyshev summed over the factors with a median of batches
(as in `SpareOne`), rather than the Hoeffding schedule of COUNT.md §4; the
sample count is still polynomial and only logarithmic in `1/δ`.
-/

open Finset

namespace Potts

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}

/-- Lower bound `p₀ = λ/(λ+Q)` on every telescoping factor. -/
def pinFloor (Q : ℕ) (l : ℝ) : ℝ := l / (l + Q)

/-- Required total-variation accuracy of each sample: `ψ = p₀ ε/(4n)`. -/
def samplerAcc (n Q : ℕ) (l ε : ℝ) : ℝ := pinFloor Q l * ε / (4 * n)

/-- Samples per factor and batch: `N = ⌈4n/ψ²⌉`. -/
def sampleCount (n Q : ℕ) (l ε : ℝ) : ℕ := ⌈4 * n / samplerAcc n Q l ε ^ 2⌉₊

/-- Median parameter: `2s+1` batches with `s = ⌈4 log(1/δ)⌉`. -/
def batchCount (δ : ℝ) : ℕ := ⌈4 * Real.log (1 / δ)⌉₊

/-- Total number of fair bits read by the estimator. -/
def tapeLength (n Q : ℕ) (l ε δ : ℝ) (B : ℕ) : ℕ :=
  (2 * batchCount δ + 1) * (n * sampleCount n Q l ε * B)

/-- **Sampler interface.** `samp k` is within total variation `ψ` of the
normalized weight of the residual instance `k`. -/
def ResidualSampler (G : SimpleGraph V) [DecidableRel G.Adj] (β : Sym2 V → ℝ) (lam : V → ℝ)
    (A : V → Finset ℕ) (p : ℕ) (ord : Fin n ≃ V) {B : ℕ}
    (samp : Fin n → (Fin B → Bool) → V → ℕ) (ψ : ℝ) : Prop :=
  ∀ k : Fin n, TVClose (samp k) (states (pinList A ord k) p)
    (weight G β (pinLam lam ord k) (pinList A ord k) p) ψ

/-- The event "the site `ord k` carries its blank". -/
def blankAt (p : ℕ) (ord : Fin n ≃ V) (k : Fin n) (x : V → ℕ) : Prop :=
  x (ord k) = blank p (ord k)

/-- The estimator of `Z_λ` with explicit parameters `s, N`, on a flat tape. -/
def pottsEstimate (p : ℕ) (ord : Fin n ≃ V) (l : ℝ) (s N : ℕ) {B : ℕ}
    (samp : Fin n → (Fin B → Bool) → V → ℕ) (w : Fin ((2 * s + 1) * (n * N * B)) → Bool) : ℝ :=
  medianEstimate N samp (blankAt p ord) (l ^ n) s w

variable {G : SimpleGraph V} [DecidableRel G.Adj] {β : Sym2 V → ℝ} {A : V → Finset ℕ} {p : ℕ}

/-- Accuracy with general sample and batch counts. -/
theorem pottsEstimate_success (hA : ∀ v, A v ⊆ range p)
    (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1) {Q : ℕ} (hQ : ∀ v, (A v).card ≤ Q)
    {l : ℝ} (hl : 0 < l) (ord : Fin n ≃ V) {ε δ ψ : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hψ : 0 < ψ) (hψε : 4 * n * ψ ≤ ε * pinFloor Q l) {N s B : ℕ} (hN : 4 * n ≤ N * ψ ^ 2)
    (hd : 0 < δ) (hs : 4 * Real.log (1 / δ) ≤ s)
    (samp : Fin n → (Fin B → Bool) → V → ℕ)
    (hsamp : ResidualSampler G β (fun _ => l) A p ord samp ψ) :
    1 - δ ≤ tapeProb fun w : Fin ((2 * s + 1) * (n * N * B)) → Bool =>
      |pottsEstimate p ord l s N samp w - partZ G β (fun _ => l) A p| ≤
        ε * partZ G β (fun _ => l) A p := by
  have hp0 : 0 < pinFloor Q l := div_pos hl (by positivity)
  have hP : ∀ k, pinFloor Q l ≤ pinProb G β (fun _ => l) A p ord k :=
    fun k => pinProb_ge ord hA hβ (fun _ => hl) hQ k
  have hβ0 : ∀ e ∈ G.edgeFinset, 0 ≤ β e := fun e he => (hβ e he).1
  have hS : ∀ k, |blockProb (samp k) (blankAt p ord k) -
      pinProb G β (fun _ => l) A p ord k| ≤ ψ := fun k => hsamp k (blankAt p ord k)
  rw [partZ_const ord hA hβ0 hl]
  exact medianEstimate_success hp0 hP (pow_nonneg hl.le n) hε hε1 hψ hψε hN hS hd hs

/-- Explicit bound on the number of fair bits. -/
theorem tapeLength_le {Q : ℕ} {l ε δ : ℝ} (hn : 0 < n) (hl : 0 < l) (hl1 : l ≤ 1)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hd : 0 < δ) (hd1 : δ ≤ 1) (B : ℕ) :
    (tapeLength n Q l ε δ B : ℝ) ≤
      65 * (8 * Real.log (1 / δ) + 3) * (n : ℝ) ^ 4 * ((Q : ℝ) + 1) ^ 2 *
        (1 / l) ^ 2 * (1 / ε) ^ 2 * B := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hl' : 1 ≤ 1 / l := by rw [le_div_iff₀ hl]; linarith
  have he' : 1 ≤ 1 / ε := by rw [le_div_iff₀ hε]; linarith
  have hlog : 0 ≤ Real.log (1 / δ) :=
    Real.log_nonneg (by rw [le_div_iff₀ hd]; linarith)
  have hs : 2 * (batchCount δ : ℝ) + 1 ≤ 8 * Real.log (1 / δ) + 3 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 4 * Real.log (1 / δ) by positivity)
    unfold batchCount; linarith
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hkey : 4 * (n : ℝ) / samplerAcc n Q l ε ^ 2 =
      64 * (n : ℝ) ^ 3 * (l + Q) ^ 2 * (1 / l) ^ 2 * (1 / ε) ^ 2 := by
    unfold samplerAcc pinFloor
    field_simp
    ring
  have hN : (sampleCount n Q l ε : ℝ) ≤
      65 * (n : ℝ) ^ 3 * ((Q : ℝ) + 1) ^ 2 * (1 / l) ^ 2 * (1 / ε) ^ 2 := by
    unfold sampleCount
    refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    rw [hkey]
    have h1 : (l + Q) ^ 2 ≤ ((Q : ℝ) + 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h2 : (1 : ℝ) ≤ (n : ℝ) ^ 3 * ((Q : ℝ) + 1) ^ 2 * (1 / l) ^ 2 * (1 / ε) ^ 2 := by
      have a1 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ hn'
      have a2 : (1 : ℝ) ≤ ((Q : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith)
      have a3 : (1 : ℝ) ≤ (1 / l) ^ 2 := one_le_pow₀ hl'
      have a4 : (1 : ℝ) ≤ (1 / ε) ^ 2 := one_le_pow₀ he'
      calc (1 : ℝ) = 1 * 1 * 1 * 1 := by ring
        _ ≤ _ := by gcongr
    have h3 : 64 * (n : ℝ) ^ 3 * (l + Q) ^ 2 * (1 / l) ^ 2 * (1 / ε) ^ 2 ≤
        64 * (n : ℝ) ^ 3 * ((Q : ℝ) + 1) ^ 2 * (1 / l) ^ 2 * (1 / ε) ^ 2 := by gcongr
    linarith
  unfold tapeLength
  push_cast
  calc (2 * (batchCount δ : ℝ) + 1) * (n * (sampleCount n Q l ε : ℝ) * B)
      ≤ (8 * Real.log (1 / δ) + 3) *
          (n * (65 * (n : ℝ) ^ 3 * ((Q : ℝ) + 1) ^ 2 * (1 / l) ^ 2 * (1 / ε) ^ 2) * B) := by
        gcongr
    _ = _ := by ring

/-- **Estimation layer of the FPRAS.** Given residual samplers of accuracy
`samplerAcc n Q λ ε`, the median telescoping estimator on a tape of
`tapeLength n Q λ ε δ B` fair bits is within relative error `ε` of `Z_λ`
with probability at least `1 - δ`, and the tape length is polynomial. -/
theorem potts_estimate (hA : ∀ v, A v ⊆ range p)
    (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1) {Q : ℕ} (hQ : ∀ v, (A v).card ≤ Q)
    {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) (ord : Fin n ≃ V) (hn : 0 < n)
    {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hd : 0 < δ) (hd1 : δ ≤ 1) {B : ℕ}
    (samp : Fin n → (Fin B → Bool) → V → ℕ)
    (hsamp : ResidualSampler G β (fun _ => l) A p ord samp (samplerAcc n Q l ε)) :
    (tapeLength n Q l ε δ B : ℝ) ≤
      65 * (8 * Real.log (1 / δ) + 3) * (n : ℝ) ^ 4 * ((Q : ℝ) + 1) ^ 2 *
        (1 / l) ^ 2 * (1 / ε) ^ 2 * B ∧
    1 - δ ≤ tapeProb fun w : Fin (tapeLength n Q l ε δ B) → Bool =>
      |pottsEstimate p ord l (batchCount δ) (sampleCount n Q l ε) samp w -
          partZ G β (fun _ => l) A p| ≤ ε * partZ G β (fun _ => l) A p := by
  refine ⟨tapeLength_le hn hl hl1 hε hε1 hd hd1 B, ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hψ : 0 < samplerAcc n Q l ε := by
    unfold samplerAcc pinFloor; positivity
  have hψε : 4 * n * samplerAcc n Q l ε ≤ ε * pinFloor Q l := by
    unfold samplerAcc
    rw [show 4 * (n : ℝ) * (pinFloor Q l * ε / (4 * n)) = ε * pinFloor Q l by
      field_simp]
  have hN : 4 * (n : ℝ) ≤ sampleCount n Q l ε * samplerAcc n Q l ε ^ 2 := by
    have h := Nat.le_ceil (4 * (n : ℝ) / samplerAcc n Q l ε ^ 2)
    rw [div_le_iff₀ (by positivity)] at h
    exact h
  exact pottsEstimate_success hA hβ hQ hl ord hε.le hε1 hψ hψε hN hd (Nat.le_ceil _) samp hsamp

end

end Potts
