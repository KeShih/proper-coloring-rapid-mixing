import Potts.Sampling.EstimateChain
import Potts.Counting.FinalLog
import Potts.Counting.FinalTape

/-! # One blank-model estimate on an arbitrary finite instance

Every sub-estimate of the final algorithm is the telescoping blank-pin
estimator of `Potts.Sampling.EstimateChain` on some finite instance
`(W, H, γ, L)` with common blank activity `l`, relative accuracy `ε'` and
failure probability `δ'`, with the chain workstream's explicit parameters and
the label bound `Q = p` (all lists lie in `range p`). The sites are ordered by
`(Fintype.equivFin W).symm`. The estimate reads `estLen W H p l ε' δ'` fair
bits.

* `estimate_pos`: the estimate is positive on every tape (median of
  `invProd` values, which fall back to one when a frequency vanishes).
* `estimate_accuracy`: `potts_estimate_chain` (and the exact value one when
  `W` is empty).
* `estimate_logClose`: combined with partition bounds
  `Z₀ ≤ Z_l ≤ Z₀ / (1 - θ)` it gives `LogClose τ Ẑ Z₀` with probability
  `≥ 1 - δ'` when `θ, ε' ≤ τ/8`.
* `estLen_le`: an explicit polynomial bound on the number of fair bits.
-/

open Finset

namespace Potts.Final

noncomputable section

section Params

variable (W : Type*) [Fintype W] [DecidableEq W]

/-- Sampler accuracy `ψ = samplerAcc n p l ε'`. -/
def estAcc (p : ℕ) (l ε' : ℝ) : ℝ := samplerAcc (Fintype.card W) p l ε'

/-- Label bits `r = ⌈log₂ (p + n)⌉`. -/
def estLabelBits (p : ℕ) : ℕ := Sampling.labelBits p (Fintype.card W)

/-- Chain steps per sample (common activity `l` is both `a` and `l₀`). -/
def estSteps (p : ℕ) (l ε' : ℝ) : ℕ :=
  Sampling.numSteps (Fintype.card W) p (estLabelBits W p) l l (estAcc W p l ε')

/-- Dyadic precision of one step. -/
def estPrec (H : SimpleGraph W) [DecidableRel H.Adj] (p : ℕ) (l ε' : ℝ) : ℕ :=
  Sampling.precision (estSteps W p l ε') H.edgeFinset.card (Fintype.card W) (estAcc W p l ε')

/-- Fair bits read by one sample. -/
def estBlock (H : SimpleGraph W) [DecidableRel H.Adj] (p : ℕ) (l ε' : ℝ) : ℕ :=
  estSteps W p l ε' * Sampling.bitsPerStep W (estLabelBits W p) (estPrec W H p l ε')

/-- Fair bits read by one blank-model estimate. -/
def estLen (H : SimpleGraph W) [DecidableRel H.Adj] (p : ℕ) (l ε' δ' : ℝ) : ℕ :=
  tapeLength (Fintype.card W) p l ε' δ' (estBlock W H p l ε')

end Params

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- **One blank-model estimate** of `Z_l = partZ H γ (fun _ => l) L p`. -/
def estimate (H : SimpleGraph W) [DecidableRel H.Adj] (γ : Sym2 W → ℝ) (L : W → Finset ℕ)
    (p : ℕ) (l ε' δ' : ℝ) (w : Fin (estLen W H p l ε' δ') → Bool) : ℝ :=
  pottsEstimate p (Fintype.equivFin W).symm l (batchCount δ')
    (sampleCount (Fintype.card W) p l ε')
    (chainSampler H γ L p (Fintype.equivFin W).symm l (estLabelBits W p) (estPrec W H p l ε')
      (estSteps W p l ε')) w

variable {H : SimpleGraph W} [DecidableRel H.Adj] {γ : Sym2 W → ℝ} {L : W → Finset ℕ} {p : ℕ}

/-- The estimate is positive on every tape.
Proof: `pottsEstimate = medianEstimate`, and `SpareOne.median y = y (Tuple.sort y ⟨s, _⟩)`
is one of the batch values. Each batch value is `invProd (l ^ n) (freq …)`:
either the fallback `1`, or `l ^ n / ∏ freq` with every `freq` nonzero; a
frequency is `SpareOne.empirical` of `0/1` indicators, hence `≥ 0`, so then
all are `> 0`. (M) -/
theorem estimate_pos {l ε' δ' : ℝ} (hl : 0 < l) (w : Fin (estLen W H p l ε' δ') → Bool) :
    0 < estimate H γ L p l ε' δ' w := by
  have hc : 0 < l ^ Fintype.card W := pow_pos hl _
  unfold estimate pottsEstimate medianEstimate SpareOne.median
  dsimp only
  unfold tapeEstimate batchEstimate invProd
  split_ifs with h
  · exact one_pos
  · push Not at h
    refine div_pos hc (prod_pos fun i _ => lt_of_le_of_ne ?_ (h i).symm)
    unfold freq SpareOne.empirical
    exact div_nonneg (sum_nonneg fun j _ => by dsimp only; split_ifs <;> norm_num)
      (Nat.cast_nonneg _)

/-- On an empty vertex type the partition function is one.
Proof: `states A p = {elim}` (`Fintype.piFinset` over an empty type), and
`weight x = Σ_F prior F · 1 = 1` (`sum_prior`; every instance contains the
unique state; `flags` is `{(∅, ∅)}`). (S) -/
theorem partZ_eq_one_of_card_eq_zero (hW : Fintype.card W = 0) (l : ℝ) :
    partZ H γ (fun _ => l) L p = 1 := by
  have : IsEmpty W := Fintype.card_eq_zero_iff.1 hW
  have hA : ∀ v : W, L v ⊆ range p := fun v => isEmptyElim v
  unfold partZ
  rw [sum_congr rfl fun x _ => weight_eq_potts H γ _ L p hA x]
  have hst : states L p = {fun w => isEmptyElim w} := by
    ext x
    simp only [mem_singleton]
    constructor
    · intro _
      funext w
      exact isEmptyElim w
    · intro hx
      rw [hx]
      simp only [states, Fintype.mem_piFinset]
      intro w
      exact isEmptyElim w
  rw [hst, sum_singleton]
  have hE : H.edgeFinset = ∅ := by
    ext e
    induction e using Sym2.ind with
    | _ u v => exact isEmptyElim u
  have hdef : (fun w : W => (isEmptyElim w : ℕ)) = default := Subsingleton.elim _ _
  simp [potts, states, blanks, mono, hE, hdef]
  exact Subsingleton.elim _ _

/-- On an empty vertex type the estimate is exactly one.
Proof: `n = 0` rows, so every batch is `invProd (l ^ 0) (fun i : Fin 0 => _) = 1 / 1`
(the fallback condition `∃ i : Fin 0, _` is false), and the median of
constant batches is that constant. (S) -/
theorem estimate_eq_one_of_card_eq_zero (hW : Fintype.card W = 0) {l ε' δ' : ℝ}
    (w : Fin (estLen W H p l ε' δ') → Bool) : estimate H γ L p l ε' δ' w = 1 := by
  have hE : IsEmpty (Fin (Fintype.card W)) := by rw [hW]; infer_instance
  unfold estimate pottsEstimate medianEstimate SpareOne.median
  dsimp only
  unfold tapeEstimate batchEstimate invProd
  rw [if_neg (fun ⟨i, _⟩ => hE.elim i), Finset.univ_eq_empty, prod_empty, div_one, hW, pow_zero]

/-- **Accuracy of one estimate.**
Proof: if `Fintype.card W = 0`, both sides are one
(`estimate_eq_one_of_card_eq_zero`, `partZ_eq_one_of_card_eq_zero`) and
`tapeProb_of_forall`. Otherwise apply `potts_estimate_chain` with `Q = p`
(`card_le_card (hL v)`, `card_range`), `ord = (Fintype.equivFin W).symm`,
`hn : 0 < Fintype.card W`, the spare hypothesis restricted to movable sites,
and take its second component (the `let`s unfold to `estAcc`, `estSteps`,
`estPrec`, `estBlock`). (S) -/
theorem estimate_accuracy (hL : ∀ v, L v ⊆ range p)
    (hγ : ∀ e ∈ H.edgeFinset, 0 ≤ γ e ∧ γ e ≤ 1) (hs : ∀ v, 0 ≤ effSpare H γ L v)
    {l ε' δ' : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) (hε : 0 < ε') (hε1 : ε' ≤ 1) (hδ : 0 < δ')
    (hδ1 : δ' ≤ 1) :
    1 - δ' ≤ tapeProb fun w : Fin (estLen W H p l ε' δ') → Bool =>
      |estimate H γ L p l ε' δ' w - partZ H γ (fun _ => l) L p| ≤
        ε' * partZ H γ (fun _ => l) L p := by
  by_cases hW : Fintype.card W = 0
  · refine le_of_le_of_eq (by linarith) (tapeProb_of_forall fun w => ?_).symm
    rw [estimate_eq_one_of_card_eq_zero hW, partZ_eq_one_of_card_eq_zero hW, sub_self,
      abs_zero, mul_one]
    exact hε.le
  · have hn : 0 < Fintype.card W := Nat.pos_of_ne_zero hW
    have hQ : ∀ v, (L v).card ≤ p := fun v => (card_le_card (hL v)).trans (card_range p).le
    exact (potts_estimate_chain hL hγ hQ hl hl1 (Fintype.equivFin W).symm hn
      (fun i _ => hs i) hε hε1 hδ hδ1).2

/-- **Accuracy in log form, including the blank bias.** If the public
partition function `Z₀ > 0` satisfies `Z₀ ≤ Z_l ≤ Z₀ / (1 - θ)` with
`θ ≤ τ/8` and the estimator accuracy is `ε' ≤ τ/8`, then the estimate is
`τ`-log-close to `Z₀` with probability at least `1 - δ'`.
Proof: `tapeProb_mono` on `estimate_accuracy`: on the event,
`logClose_of_abs_sub_le` gives `LogClose (2ε') Ẑ Z_l`, `logClose_of_le_div` gives
`LogClose (2θ) Z_l Z₀`, and `LogClose.trans`, `LogClose.mono` with
`2ε' + 2θ ≤ τ/2 ≤ τ`. (S) -/
theorem estimate_logClose (hL : ∀ v, L v ⊆ range p)
    (hγ : ∀ e ∈ H.edgeFinset, 0 ≤ γ e ∧ γ e ≤ 1) (hs : ∀ v, 0 ≤ effSpare H γ L v)
    {l ε' δ' τ θ Z₀ : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) (hε : 0 < ε') (hδ : 0 < δ')
    (hδ1 : δ' ≤ 1) (hτ1 : τ ≤ 1) (hετ : ε' ≤ τ / 8) (hθ : 0 ≤ θ) (hθτ : θ ≤ τ / 8)
    (hZ : 0 < Z₀) (hlow : Z₀ ≤ partZ H γ (fun _ => l) L p)
    (hupp : partZ H γ (fun _ => l) L p ≤ Z₀ / (1 - θ)) :
    1 - δ' ≤ tapeProb fun w : Fin (estLen W H p l ε' δ') → Bool =>
      LogClose τ (estimate H γ L p l ε' δ' w) Z₀ := by
  have hε1 : ε' ≤ 1 := by linarith
  refine (estimate_accuracy hL hγ hs hl hl1 hε hε1 hδ hδ1).trans (tapeProb_mono fun w hw => ?_)
  have hZl : 0 < partZ H γ (fun _ => l) L p := lt_of_lt_of_le hZ hlow
  have h1 := logClose_of_abs_sub_le hZl hε.le (by linarith) hw
  have h2 := logClose_of_le_div hZ hlow hupp hθ (by linarith)
  exact (h1.trans h2).mono (by linarith)

/-! ### Arithmetic for `estLen_le`

For `n = |W| ≥ 1`, with `Λ = 1/l`, `E = 1/ε'` and any real `N` dominating
`n`, `p + n` and `m + 2n + 1` (resp. `2N`), the parameters of one estimate
satisfy `1/ψ ≤ 4 N² Λ E`, `1 ≤ t ≤ 137 N⁴ Λ² E`, `D ≤ 34 N³ Λ E t` and
`bitsPerStep ≤ 108 N⁵ Λ E t`. -/

omit [DecidableEq W] in
/-- The sampler accuracy `ψ = estAcc`: `ψ > 0`, `4ψ ≤ 1` and `1/ψ ≤ 4 N² Λ E`. -/
private theorem estLenAux_acc {l ε' N Λ E : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) (hε : 0 < ε')
    (hε1 : ε' ≤ 1) (hn : 0 < Fintype.card W) (hnN : (Fintype.card W : ℝ) ≤ N)
    (hpN : (p : ℝ) + 1 ≤ N) (hΛ : Λ = 1 / l) (hE : E = 1 / ε') :
    0 < estAcc W p l ε' ∧ 4 * estAcc W p l ε' ≤ 1 ∧
      1 / estAcc W p l ε' ≤ 4 * N ^ 2 * Λ * E := by
  have hn1 : (1 : ℝ) ≤ Fintype.card W := by exact_mod_cast hn
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have hΛ1 : 1 ≤ Λ := by rw [hΛ, le_div_iff₀ hl]; linarith
  have hE1 : 1 ≤ E := by rw [hE, le_div_iff₀ hε]; linarith
  have hΛ0 : 0 < Λ := by linarith
  have hE0 : 0 < E := by linarith
  have hψpos : 0 < estAcc W p l ε' := by
    unfold estAcc samplerAcc pinFloor; positivity
  have hψinv : 1 / estAcc W p l ε' = 4 * (Fintype.card W : ℝ) * (l + p) * Λ * E := by
    rw [hΛ, hE]
    unfold estAcc samplerAcc pinFloor
    have : (Fintype.card W : ℝ) ≠ 0 := by positivity
    have : l + p ≠ 0 := by positivity
    field_simp
  have hψ4 : 4 ≤ 1 / estAcc W p l ε' := by
    rw [hψinv]
    have h1 : 1 ≤ (l + p) * Λ := by
      rw [hΛ, ← div_eq_mul_one_div, le_div_iff₀ hl]; linarith
    calc (4 : ℝ) = 4 * 1 * 1 * 1 := by ring
      _ ≤ 4 * (Fintype.card W : ℝ) * ((l + p) * Λ) * E := by gcongr
      _ = 4 * (Fintype.card W : ℝ) * (l + p) * Λ * E := by ring
  refine ⟨hψpos, (le_div_iff₀ hψpos).1 hψ4, ?_⟩
  rw [hψinv]
  have hlp : l + p ≤ N := by linarith
  have hN0 : 0 ≤ N := by linarith
  calc 4 * (Fintype.card W : ℝ) * (l + p) * Λ * E ≤ 4 * N * N * Λ * E := by gcongr
    _ = 4 * N ^ 2 * Λ * E := by ring

omit [DecidableEq W] in
/-- The step count `t = estSteps`: `1 ≤ t ≤ 137 N⁴ Λ² E`
(`Sampling.numSteps_lt`, `Real.log_le_sub_one_of_pos`, `4^r ≤ 4 (p+n)²`). -/
private theorem estLenAux_steps {l ε' N Λ E : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) (hε : 0 < ε')
    (hε1 : ε' ≤ 1) (hn : 0 < Fintype.card W) (hnN : (Fintype.card W : ℝ) ≤ N)
    (hpN : (p : ℝ) + Fintype.card W ≤ N) (hΛ : Λ = 1 / l) (hE : E = 1 / ε') :
    1 ≤ (estSteps W p l ε' : ℝ) ∧ (estSteps W p l ε' : ℝ) ≤ 137 * N ^ 4 * Λ ^ 2 * E := by
  have hn0 : (0 : ℝ) ≤ Fintype.card W := Nat.cast_nonneg _
  have hn1 : (1 : ℝ) ≤ Fintype.card W := by exact_mod_cast hn
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have hp1N : (p : ℝ) + 1 ≤ N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  have hΛ1 : 1 ≤ Λ := by rw [hΛ, le_div_iff₀ hl]; linarith
  have hE1 : 1 ≤ E := by rw [hE, le_div_iff₀ hε]; linarith
  have hΛ0 : 0 < Λ := by linarith
  have hE0 : 0 < E := by linarith
  obtain ⟨hψpos, hψ14, hψinvN⟩ :=
    estLenAux_acc hl hl1 hε hε1 hn hnN hp1N hΛ hE
  have hψ2 : estAcc W p l ε' ≤ 2 := by linarith
  have hr4 : (4 : ℝ) ^ estLabelBits W p ≤ 4 * N ^ 2 := by
    have h := Sampling.four_pow_labelBits_le (p := p) (n := Fintype.card W) (by omega)
    have h' : (4 : ℝ) ^ estLabelBits W p ≤ 4 * ((p : ℝ) + Fintype.card W) ^ 2 := by
      exact_mod_cast h
    calc (4 : ℝ) ^ estLabelBits W p ≤ 4 * ((p : ℝ) + Fintype.card W) ^ 2 := h'
      _ ≤ 4 * N ^ 2 := by gcongr
  have hlog1 : Real.log (((p : ℝ) + 1) / l) ≤ N * Λ := by
    have hx : 0 < ((p : ℝ) + 1) / l := by positivity
    have h1 := Real.log_le_sub_one_of_pos hx
    have heq : ((p : ℝ) + 1) / l = ((p : ℝ) + 1) * Λ := by rw [hΛ]; ring
    have h2 : ((p : ℝ) + 1) * Λ ≤ N * Λ := by gcongr
    linarith
  have hlog1nn : 0 ≤ Real.log (((p : ℝ) + 1) / l) :=
    Real.log_nonneg (by rw [le_div_iff₀ hl]; linarith)
  have hlog2 : Real.log (2 / estAcc W p l ε') ≤ 8 * N ^ 2 * Λ * E := by
    have hx : 0 < 2 / estAcc W p l ε' := div_pos two_pos hψpos
    have h1 := Real.log_le_sub_one_of_pos hx
    have heq : 2 / estAcc W p l ε' = 2 * (1 / estAcc W p l ε') := by ring
    linarith
  have hlog2pos : 0 < Real.log (2 / estAcc W p l ε') :=
    Real.log_pos (by rw [lt_div_iff₀ hψpos]; linarith)
  have hS : (Fintype.card W : ℝ) * Real.log (((p : ℝ) + 1) / l) +
      2 * Real.log (2 / estAcc W p l ε') ≤ 17 * N ^ 2 * Λ * E := by
    have h1 : (Fintype.card W : ℝ) * Real.log (((p : ℝ) + 1) / l) ≤ N * (N * Λ) :=
      mul_le_mul hnN hlog1 hlog1nn hN0.le
    have h2 : N * (N * Λ) ≤ N ^ 2 * Λ * E := by
      calc N * (N * Λ) = N ^ 2 * Λ * 1 := by ring
        _ ≤ N ^ 2 * Λ * E := by gcongr
    linarith
  have hS0 : 0 < (Fintype.card W : ℝ) * Real.log (((p : ℝ) + 1) / l) +
      2 * Real.log (2 / estAcc W p l ε') := by
    have := mul_nonneg hn0 hlog1nn
    linarith
  have hF : 2 * (4 : ℝ) ^ estLabelBits W p / l ≤ 8 * N ^ 2 * Λ := by
    have heq : 2 * (4 : ℝ) ^ estLabelBits W p / l = 2 * (4 : ℝ) ^ estLabelBits W p * Λ := by
      rw [hΛ]; ring
    rw [heq]
    calc 2 * (4 : ℝ) ^ estLabelBits W p * Λ ≤ 2 * (4 * N ^ 2) * Λ := by gcongr
      _ = 8 * N ^ 2 * Λ := by ring
  have hF0 : 0 < 2 * (4 : ℝ) ^ estLabelBits W p / l := by positivity
  refine ⟨?_, ?_⟩
  · have h : 0 < estSteps W p l ε' := by
      unfold estSteps Sampling.numSteps
      exact Nat.ceil_pos.2 (mul_pos hF0 hS0)
    exact_mod_cast h
  · have ht_lt := Sampling.numSteps_lt (n := Fintype.card W) (Q := p) (r := estLabelBits W p)
      hl hl hl1 hψpos hψ2
    have hprod : 2 * (4 : ℝ) ^ estLabelBits W p / l *
        ((Fintype.card W : ℝ) * Real.log (((p : ℝ) + 1) / l) +
          2 * Real.log (2 / estAcc W p l ε')) ≤ 8 * N ^ 2 * Λ * (17 * N ^ 2 * Λ * E) :=
      mul_le_mul hF hS hS0.le (by positivity)
    have hone : 1 ≤ N ^ 4 * Λ ^ 2 * E := by
      have a1 : 1 ≤ N ^ 4 := one_le_pow₀ hN1
      have a2 : 1 ≤ Λ ^ 2 := one_le_pow₀ hΛ1
      calc (1 : ℝ) = 1 * 1 * 1 := by ring
        _ ≤ N ^ 4 * Λ ^ 2 * E := by gcongr
    have h3 : (estSteps W p l ε' : ℝ) < 8 * N ^ 2 * Λ * (17 * N ^ 2 * Λ * E) + 1 :=
      lt_of_lt_of_le ht_lt (by linarith)
    linarith

omit [DecidableEq W] in
/-- The precision `D = estPrec`: `D < 2^D ≤ 2 (2 t (m+2n+1)/ψ + 1)`
(`Sampling.two_pow_precision_le`), so `D ≤ 34 K` with `K = N³ Λ E t ≥ 1`. -/
private theorem estLenAux_prec {l ε' N Λ E K : ℝ} (hψpos : 0 < estAcc W p l ε')
    (hψinvN : 1 / estAcc W p l ε' ≤ 4 * N ^ 2 * Λ * E)
    (hmN : (H.edgeFinset.card : ℝ) + 2 * Fintype.card W + 1 ≤ 2 * N) (hN0 : 0 ≤ N)
    (hK : K = N ^ 3 * Λ * E * estSteps W p l ε') (hK1 : 1 ≤ K) :
    (estPrec W H p l ε' : ℝ) ≤ 34 * K := by
  have h2D := Sampling.two_pow_precision_le (estSteps W p l ε') H.edgeFinset.card
    (Fintype.card W) hψpos
  have hlt : (estPrec W H p l ε' : ℝ) < 2 ^ estPrec W H p l ε' := by
    exact_mod_cast Nat.lt_two_pow_self
  have ht0 : (0 : ℝ) ≤ estSteps W p l ε' := Nat.cast_nonneg _
  have hX : 2 * (estSteps W p l ε' : ℝ) * ((H.edgeFinset.card : ℝ) + 2 * Fintype.card W + 1) /
      estAcc W p l ε' ≤ 16 * K := by
    have heq : 2 * (estSteps W p l ε' : ℝ) *
        ((H.edgeFinset.card : ℝ) + 2 * Fintype.card W + 1) / estAcc W p l ε' =
        2 * (estSteps W p l ε' : ℝ) * ((H.edgeFinset.card : ℝ) + 2 * Fintype.card W + 1) *
          (1 / estAcc W p l ε') := by ring
    rw [heq, hK]
    calc _ ≤ 2 * (estSteps W p l ε' : ℝ) * (2 * N) * (4 * N ^ 2 * Λ * E) := by gcongr
      _ = 16 * (N ^ 3 * Λ * E * estSteps W p l ε') := by ring
  have h2 : (2 : ℝ) ^ estPrec W H p l ε' ≤ 2 * (16 * K + 1) := by
    refine h2D.trans ?_
    gcongr
  linarith

omit [DecidableEq W] in
/-- The bits per step: `|Sym2 W| ≤ n²`, `r < 2^r ≤ 2 (p+n)`, so
`bitsPerStep ≤ 3 N² D + 5N + 1 ≤ 108 N² K` when `D ≤ 34 K`, `K ≥ 1`. -/
private theorem estLenAux_bps {N K : ℝ} {D : ℕ} (hn : 0 < Fintype.card W)
    (hnN : (Fintype.card W : ℝ) ≤ N) (hpN : (p : ℝ) + Fintype.card W ≤ N) (hN1 : 1 ≤ N)
    (hK1 : 1 ≤ K) (hD : (D : ℝ) ≤ 34 * K) :
    (Sampling.bitsPerStep W (estLabelBits W p) D : ℝ) ≤ 108 * N ^ 2 * K := by
  have hn0 : (0 : ℝ) ≤ Fintype.card W := Nat.cast_nonneg _
  have hN0 : 0 < N := by linarith
  have hcard : (Fintype.card (Sym2 W) : ℝ) ≤ N ^ 2 := by
    have h := Fintype.card_le_of_surjective _ (Sym2.mk_surjective (α := W))
    rw [Fintype.card_prod] at h
    have h' : (Fintype.card (Sym2 W) : ℝ) ≤ (Fintype.card W : ℝ) * Fintype.card W := by
      exact_mod_cast h
    have h'' : (Fintype.card W : ℝ) * Fintype.card W ≤ N * N := mul_le_mul hnN hnN hn0 hN0.le
    have h3 : N * N = N ^ 2 := by ring
    linarith
  have hr : (estLabelBits W p : ℝ) ≤ 2 * N := by
    have h1 := Sampling.two_pow_labelBits_le (p := p) (n := Fintype.card W) (by omega)
    have h2 : estLabelBits W p < 2 ^ estLabelBits W p := Nat.lt_two_pow_self
    have h3 : estLabelBits W p ≤ 2 * (p + Fintype.card W) := (h2.trans_le h1).le
    have h4 : (estLabelBits W p : ℝ) ≤ 2 * ((p : ℝ) + Fintype.card W) := by exact_mod_cast h3
    linarith
  unfold Sampling.bitsPerStep
  push_cast
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hNN : N ≤ N ^ 2 := le_self_pow₀ hN1 (by norm_num)
  have hA1 : (Fintype.card (Sym2 W) : ℝ) * D ≤ N ^ 2 * D := mul_le_mul_of_nonneg_right hcard hD0
  have hA2 : (Fintype.card W : ℝ) * D ≤ N ^ 2 * D := mul_le_mul_of_nonneg_right (hnN.trans hNN) hD0
  have hA3 : (D : ℝ) ≤ N ^ 2 * D := le_mul_of_one_le_left hD0 (one_le_pow₀ hN1)
  have hA4 : N ^ 2 * (D : ℝ) ≤ N ^ 2 * (34 * K) := mul_le_mul_of_nonneg_left hD (by positivity)
  have hA5 : N ≤ N ^ 2 * K := hNN.trans (le_mul_of_one_le_right (by positivity) hK1)
  linarith

/-- **Bit budget of one estimate**, with `N = n + m + p + 2`
(`n = |W|`, `m = |E(H)|`):
`estLen ≤ 2³⁰ (8 log(1/δ') + 3) N²⁰ l⁻⁷ ε'⁻⁵`.
Proof (all bounds below hold for `n ≥ 1`; for `n = 0`, `estLen = 0`
since `tapeLength 0 … = 0`). Write `Λ = 1/l ≥ 1`, `E = 1/ε' ≥ 1`, `N ≥ 3`.
* `Potts.tapeLength_le`: `estLen ≤ 65 (8 log(1/δ') + 3) n⁴ (p+1)² Λ² E² B`
  with `B = estBlock`.
* `ψ = estAcc = l/(l+p) · ε'/(4n)` gives `1/ψ ≤ 4 N² Λ E` and `ψ ≤ 1/4`.
* `Sampling.four_pow_labelBits_le`: `4^r ≤ 4 N²`; `r ≤ p + n ≤ N`
  (`Nat.clog` below the argument).
* `Sampling.numSteps_lt` and `Real.log_le_sub_one_of_pos`
  (`log((p+1)/l) ≤ N Λ`, `log(2/ψ) ≤ 8 N² Λ E`): `t < 136 N⁴ Λ² E + 1`, and
  `t ≥ 1` (ceiling of a positive number), so `t ≤ 137 N⁴ Λ² E`.
* `Sampling.two_pow_precision_le` and `D < 2^D`: `D ≤ 34 N³ Λ E t`.
* `Sampling.bitsPerStep = |Sym2 W| D + n D + 1 + 2r + D + n` with
  `|Sym2 W| ≤ |W × W| = n²` (`Sym2.mk_surjective`) and `r < 2^r ≤ 2 (p+n)`:
  `bitsPerStep ≤ 108 N⁵ Λ E t` (`estLenAux_bps`).
* `B = t · bitsPerStep ≤ 108 · 137² N¹³ Λ⁵ E³ ≤ 2²¹ N¹³ Λ⁵ E³`.
* Total: `65 · 108 · 137² < 2²⁷ ≤ 2³⁰`, `n⁴ (p+1)² ≤ N⁶`, `N¹⁹ ≤ N²⁰`.
  (The bounds on `ψ`, `t`, `D` are `estLenAux_acc`, `estLenAux_steps`,
  `estLenAux_prec`.) -/
theorem estLen_le {l ε' δ' : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) (hε : 0 < ε') (hε1 : ε' ≤ 1)
    (hδ : 0 < δ') (hδ1 : δ' ≤ 1) :
    (estLen W H p l ε' δ' : ℝ) ≤
      2 ^ 30 * (8 * Real.log (1 / δ') + 3) *
        ((Fintype.card W : ℝ) + H.edgeFinset.card + p + 2) ^ 20 * (1 / l) ^ 7 *
          (1 / ε') ^ 5 := by
  have hL : 0 ≤ Real.log (1 / δ') := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  obtain ⟨c, hc_def⟩ : ∃ c : ℝ, c = 8 * Real.log (1 / δ') + 3 := ⟨_, rfl⟩
  have hc : 0 ≤ c := by rw [hc_def]; linarith
  obtain ⟨N, hN_def⟩ : ∃ N : ℝ, N = (Fintype.card W : ℝ) + H.edgeFinset.card + p + 2 :=
    ⟨_, rfl⟩
  obtain ⟨Λ, hΛ_def⟩ : ∃ Λ : ℝ, Λ = 1 / l := ⟨_, rfl⟩
  obtain ⟨E, hE_def⟩ : ∃ E : ℝ, E = 1 / ε' := ⟨_, rfl⟩
  rw [← hc_def, ← hN_def, ← hΛ_def, ← hE_def]
  have hn0 : (0 : ℝ) ≤ Fintype.card W := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ H.edgeFinset.card := Nat.cast_nonneg _
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have hN1 : 1 ≤ N := by rw [hN_def]; linarith
  have hN0 : 0 < N := by linarith
  have hΛ1 : 1 ≤ Λ := by rw [hΛ_def, le_div_iff₀ hl]; linarith
  have hE1 : 1 ≤ E := by rw [hE_def, le_div_iff₀ hε]; linarith
  have hΛ0 : 0 < Λ := by linarith
  have hE0 : 0 < E := by linarith
  rcases Nat.eq_zero_or_pos (Fintype.card W) with hn | hn
  · -- No sites: the tape is empty.
    have h0 : estLen W H p l ε' δ' = 0 := by
      simp [estLen, tapeLength, hn]
    rw [h0, Nat.cast_zero]
    positivity
  have hnN : (Fintype.card W : ℝ) ≤ N := by rw [hN_def]; linarith
  have hpN : (p : ℝ) + Fintype.card W ≤ N := by rw [hN_def]; linarith
  have hp1N : (p : ℝ) + 1 ≤ N := by rw [hN_def]; linarith
  have hmN : (H.edgeFinset.card : ℝ) + 2 * Fintype.card W + 1 ≤ 2 * N := by
    rw [hN_def]; linarith
  obtain ⟨hψpos, -, hψinvN⟩ := estLenAux_acc hl hl1 hε hε1 hn hnN hp1N hΛ_def hE_def
  obtain ⟨ht1, ht⟩ := estLenAux_steps hl hl1 hε hε1 hn hnN hpN hΛ_def hE_def
  obtain ⟨K, hK_def⟩ : ∃ K : ℝ, K = N ^ 3 * Λ * E * estSteps W p l ε' := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by
    have a1 : 1 ≤ N ^ 3 := one_le_pow₀ hN1
    rw [hK_def]
    calc (1 : ℝ) = 1 * 1 * 1 * 1 := by ring
      _ ≤ N ^ 3 * Λ * E * estSteps W p l ε' := by gcongr
  have hD := estLenAux_prec (H := H) hψpos hψinvN hmN hN0.le hK_def hK1
  have hbps := estLenAux_bps (p := p) hn hnN hpN hN1 hK1 hD
  -- The block length `B = t · bitsPerStep`.
  have hB : (estBlock W H p l ε' : ℝ) ≤ 108 * 137 ^ 2 * N ^ 13 * Λ ^ 5 * E ^ 3 := by
    unfold estBlock
    push_cast
    have ht0 : (0 : ℝ) ≤ estSteps W p l ε' := Nat.cast_nonneg _
    calc (estSteps W p l ε' : ℝ) *
          (Sampling.bitsPerStep W (estLabelBits W p) (estPrec W H p l ε') : ℝ)
        ≤ (estSteps W p l ε' : ℝ) * (108 * N ^ 2 * K) := by gcongr
      _ = 108 * N ^ 5 * Λ * E * (estSteps W p l ε' : ℝ) ^ 2 := by rw [hK_def]; ring
      _ ≤ 108 * N ^ 5 * Λ * E * (137 * N ^ 4 * Λ ^ 2 * E) ^ 2 := by gcongr
      _ = 108 * 137 ^ 2 * N ^ 13 * Λ ^ 5 * E ^ 3 := by ring
  -- The tape length in terms of the block length (`Potts.tapeLength_le`).
  have hT := Potts.tapeLength_le (n := Fintype.card W) (Q := p) hn hl hl1 hε hε1 hδ hδ1
    (estBlock W H p l ε')
  rw [← hc_def, ← hΛ_def, ← hE_def] at hT
  have hN19 : N ^ 19 ≤ N ^ 20 := pow_le_pow_right₀ hN1 (by norm_num)
  calc (estLen W H p l ε' δ' : ℝ)
      ≤ 65 * c * (Fintype.card W : ℝ) ^ 4 * ((p : ℝ) + 1) ^ 2 * Λ ^ 2 * E ^ 2 *
          (estBlock W H p l ε' : ℝ) := hT
    _ ≤ 65 * c * N ^ 4 * N ^ 2 * Λ ^ 2 * E ^ 2 *
          (108 * 137 ^ 2 * N ^ 13 * Λ ^ 5 * E ^ 3) := by gcongr
    _ = (65 * 108 * 137 ^ 2) * c * N ^ 19 * Λ ^ 7 * E ^ 5 := by ring
    _ ≤ 2 ^ 30 * c * N ^ 20 * Λ ^ 7 * E ^ 5 := by gcongr; norm_num

end

end Potts.Final
