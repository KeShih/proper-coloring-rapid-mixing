import Optimal

/-! # Statement check with explicit kernels, distributions and starting states

This file is a downstream consumer of the result. It defines the two transitions
and the total variation criterion directly, without using the project's wrappers.
-/

noncomputable section
open Finset
namespace Plain

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (q : ℕ)

def states : Finset (V → ℕ) :=
  (Fintype.piFinset (fun _ : V => range q)).filter
    fun x => ∀ i j, G.Adj i j → x i ≠ x j

def heat (x y : V → ℕ) : ℝ :=
  (∑ i : V,
    let colors := (range q).filter fun c => ∀ j, G.Adj i j → x j ≠ c
    if y i ∈ colors ∧ Function.update x i (y i) = y then 1 / (colors.card : ℝ) else 0) /
    (Fintype.card V : ℝ)

def reject (x y : V → ℕ) : ℝ :=
  (∑ i : V, (((range q).filter fun c =>
    (if Function.update x i c ∈ states G q then Function.update x i c else x) = y).card : ℝ)
    / (q : ℝ)) / (Fintype.card V : ℝ)

def steps (P : (V → ℕ) → (V → ℕ) → ℝ) : ℕ → (V → ℕ) → (V → ℕ) → ℝ
  | 0, x, y => if x = y then 1 else 0
  | t + 1, x, y => ∑ z ∈ states G q, P x z * steps P t z y

def distance (P : (V → ℕ) → (V → ℕ) → ℝ) (t : ℕ) (x : V → ℕ) : ℝ :=
  (1 / 2 : ℝ) * ∑ y ∈ states G q, |steps G q P t x y - 1 / ((states G q).card : ℝ)|

private lemma agree (P : (V → ℕ) → (V → ℕ) → ℝ) (t : ℕ) (x : V → ℕ) :
    distance G q P t x = ColoringFiveQuarters.tvDist (states G q)
      (ColoringFiveQuarters.markovPow (states G q) P t x) := by
  have h (n : ℕ) (u v : V → ℕ) : steps G q P n u v =
      ColoringFiveQuarters.markovPow (states G q) P n u v := by
    induction n generalizing u with
    | zero => rfl
    | succ n ih => simp only [steps, ColoringFiveQuarters.markovPow, ih]
  simp only [distance, ColoringFiveQuarters.tvDist, h]

theorem pointwise (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (W : Type) [Fintype W] [DecidableEq W] [Nonempty W]
      (F : SimpleGraph W) [DecidableRel F.Adj] (k : ℕ),
      F.maxDegree + 2 ≤ k → (1 + ε) * F.maxDegree ≤ k →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
      ∀ (t : ℕ), C * Fintype.card W * Real.log (Fintype.card W / δ) ≤ t →
      ∀ x : W → ℕ, (∀ i, x i < k) → (∀ i j, F.Adj i j → x i ≠ x j) →
        distance F k (heat F k) t x ≤ δ ∧ distance F k (reject F k) t x ≤ δ := by
  obtain ⟨C, hc, h⟩ := Optimal.optimal_mixing ε hε
  refine ⟨C, hc, ?_⟩
  intro W _ _ _ F _ k hk hgap δ hd hd1 t ht x hx hp
  have hm : x ∈ states F k :=
    mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i => mem_range.mpr (hx i)), hp⟩
  obtain ⟨hh, hj⟩ := h W F k hk hgap δ hd hd1 t ht
  rw [Endpoint.worstDistance_le_iff] at hh
  rw [Potts.Jerrum.jerrumWorstDistance, Finset.sup'_le_iff] at hj
  rw [agree, agree]
  exact ⟨hh x hm, hj x hm⟩

end Plain
#print axioms Plain.pointwise
