import SpareOne.TapeMedian
import SpareOne.TapeProduct
import SpareOne.Schedule
import SpareOne.ConcentrationBoost

/-! # Approximate counting of proper colorings with one spare color -/

open Finset ColoringFiveQuarters
open scoped Classical
noncomputable section
namespace SpareOne

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (O : EdgeOrder G)
  {L : V → Finset ℕ} {q : ℕ} {σ : V → ℕ} {ε δ : ℝ}

/-- The probability mass of successful outcomes of the median estimator.
A single batch consists of independently started walks, one group per edge. -/
def confidence (L : V → Finset ℕ) (q : ℕ) (σ : V → ℕ) (ε : ℝ) (r : ℕ) : ℝ :=
  let m := G.edgeFinset.card
  let t := steps (Fintype.card V) q m ε
  let A := trials (O.spaces L) (samples m ε)
  ∑ ω ∈ Fintype.piFinset (fun _ : Fin (2*r+1) => A),
    if |median (fun i => O.estimate L (ω i)) - (Ω G L).card| ≤ ε * (Ω G L).card then
      ∏ i, weight (O.run L q t σ) (ω i) else 0

/-- Sampling and multiplicative approximation for arbitrary explicit lists. -/
theorem list_count_confidence (hL : ∀ i, G.degree i + 1 ≤ (L i).card)
    (hs : ∀ i, L i ⊆ range q) (hq : 0 < q) (hσ : σ ∈ Ω G L)
    (he : 0 < ε) (he' : ε < 1) (hd : 0 < δ) {r : ℕ} (hr : 4 * Real.log (1 / δ) ≤ r) :
    1 - δ ≤ confidence O L q σ ε r := by
  let m := G.edgeFinset.card
  let t := steps (Fintype.card V) q m ε
  obtain ⟨hp, hn⟩ := O.law hs hq hσ t (samples m ε)
  exact median_confidence _ _ (O.estimate L) _ _ r hp hn
    (list_count O hL hs hq hσ he he') hd hr

/-- Ordinary q = Δ + 1. No assumptions on large degree, regularity or absence of triangles. -/
theorem delta_plus_one_confidence (he : 0 < ε) (he' : ε < 1)
    (hd : 0 < δ) {r : ℕ} (hr : 4 * Real.log (1 / δ) ≤ r) :
    let k := G.maxDegree + 1
    (Ω G (unifList k)).Nonempty ∧
      ∀ x ∈ Ω G (unifList k), 1 - δ ≤ confidence O (unifList k) k x ε r := by
  have hL : ∀ i, G.degree i + 1 ≤ (unifList (G.maxDegree + 1) i).card := by
    intro i
    simp only [unifList, card_range]
    exact Nat.add_le_add_right (G.degree_le_maxDegree i) 1
  exact ⟨nonempty hL, fun _ hx =>
    list_count_confidence O hL (fun _ => Subset.rfl) (Nat.succ_pos _) hx he he' hd hr⟩

end SpareOne

namespace SpareOne

/-- Fixed-length block for each ticket. The ceiling is over a rational
when the failure tolerance is given as a rational. -/
def blockBits (T D : ℕ) (δ : ℝ) : ℕ :=
  Nat.clog 2 ⌈(T : ℝ) * D / (δ/2)⌉₊

theorem blockBits_bound (T D : ℕ) {δ : ℝ} (hd : 0 < δ) :
    (T : ℝ) * D / (2^blockBits T D δ : ℕ) ≤ δ/2 := by
  have h : (T : ℝ) * D / (δ/2) ≤ ((2^blockBits T D δ : ℕ) : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_pow_clog (by decide : 1 < 2) _))
  rw [div_le_iff₀ (by positivity)] at h ⊢
  exact h.trans_eq (mul_comm _ _)

end SpareOne

namespace SpareOne

/-- Finite random-bit guarantee and proposal bound for the ordinary endpoint.
Every edge order, injective ordering of vertices and proper initial coloring work.
Each of T independent blocks consists of B fair bits. A rejection of a block
counts as a failure. The theorem also treats an empty edge set (T = 0). -/
theorem delta_plus_one_fpras {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (O : EdgeOrder G)
    (rank : V → ℕ) (hrank : Function.Injective rank)
    {ε δ : ℝ} (he : 0 < ε) (he' : ε < 1) (hd : 0 < δ) (hd' : δ < 1) :
    let n := Fintype.card V
    let q := G.maxDegree + 1
    let L : V → Finset ℕ := unifList q
    let r := ⌈4 * Real.log (1/(δ/2))⌉₊
    let T := totalSteps n q G.edgeFinset.card r ε
    let D := 2 * n * q
    let B := blockBits T D δ
    (Ω G L).Nonempty ∧
    (T : ℝ) ≤ 274499 * (8 * Real.log (1/(δ/2)) + 3) * (n : ℝ)^12 * (1/ε)^3 ∧
    ∀ σ ∈ Ω G L, 1 - δ ≤ ticketProb
      (ticketSuccess (M := 2^B) (show 0 < D by dsimp [D, n, q]; positivity)
        (fun w => |tapeMedian O L q rank σ ε r w - (Ω G L).card| ≤ ε * (Ω G L).card)) := by
  intro n q L r T D B
  have hL : ∀ i, G.degree i + 1 ≤ (L i).card := by
    intro i
    simp only [L, unifList, card_range]
    exact Nat.add_le_add_right (G.degree_le_maxDegree i) 1
  refine ⟨nonempty hL, amplified_cost G he he' (half_pos hd) (by linarith), ?_⟩
  intro σ hσ
  exact tapeMedian_fair O rank hL (fun _ => Subset.rfl) (Nat.succ_pos _)
    hrank hσ he he' hd (Nat.le_ceil _) (blockBits_bound T D hd)

end SpareOne
