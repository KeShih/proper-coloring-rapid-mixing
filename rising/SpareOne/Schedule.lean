import SpareOne.Counting

/-! # Polynomial budgets and the ordinary coloring specialization -/

open Finset ColoringFiveQuarters
open scoped Classical
noncomputable section
namespace SpareOne

/-- A conservative budget. Evaluating the ceiling requires only rational
arithmetic when the desired relative accuracy is rational. -/
def steps (n q m : ℕ) (ε : ℝ) : ℕ :=
  ⌈2 * (n : ℝ) * q * (n * (q : ℝ) + 32 * m / ε)⌉₊

def samples (m : ℕ) (ε : ℝ) : ℕ := ⌈4096 * (m : ℝ)^3 / ε^2⌉₊

theorem steps_bound {n m q : ℕ} {ε : ℝ} (hm : 0 < m) (hq : 0 < q) (he : 0 < ε) :
    2 * (n : ℝ) * q * (n * Real.log q + Real.log (1 / (ε / (32 * m)))) ≤
      (steps n q m ε : ℝ) := by
  refine le_trans ?_ (Nat.le_ceil _)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) (by positivity)
  · rw [one_div, inv_div]
    exact Real.log_le_self (by positivity)

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (O : EdgeOrder G)
  {L : V → Finset ℕ} {q : ℕ} {σ : V → ℕ} {ε : ℝ}

/-- Probability of relative error at most ε in one complete batch. -/
def success (L : V → Finset ℕ) (q : ℕ) (σ : V → ℕ) (ε : ℝ) : ℝ :=
  let m := G.edgeFinset.card
  let t := steps (Fintype.card V) q m ε
  ∑ ω ∈ trials (O.spaces L) (samples m ε),
    if |O.estimate L ω - (Ω G L).card| ≤ ε * (Ω G L).card then
      weight (O.run L q t σ) ω else 0

/-- Uniform list-coloring guarantee. The same proper start can be reused
on every edge prefix. -/
theorem list_count (hL : ∀ i, G.degree i + 1 ≤ (L i).card)
    (hs : ∀ i, L i ⊆ range q) (hq : 0 < q) (hσ : σ ∈ Ω G L)
    (he : 0 < ε) (he' : ε < 1) :
    3/4 ≤ success O L q σ ε := by
  by_cases hm : 0 < G.edgeFinset.card
  · exact O.count_success hL hs hq hσ hm he he' (steps_bound hm hq he) (Nat.le_ceil _)
  · have hm' := Nat.eq_zero_of_not_pos hm
    have hgood (ω : Fin G.edgeFinset.card × Fin (samples G.edgeFinset.card ε) → V → ℕ) :
        |O.estimate L ω - (Ω G L).card| ≤ ε * (Ω G L).card :=
      O.accuracy hL he he' (empirical O.hit ω) (fun i => by have := i.isLt; omega)
    unfold success
    dsimp only
    simp only [if_pos (hgood _)]
    rw [(O.law hs hq hσ _ _).2]
    norm_num

/-- Exact threshold, arbitrary finite nonempty simple graphs, including edgeless graphs.
The initial coloring exists by the spare-one greedy lemma. -/
theorem delta_plus_one (he : 0 < ε) (he' : ε < 1) :
    let k := G.maxDegree + 1
    (Ω G (unifList k)).Nonempty ∧
      ∀ x ∈ Ω G (unifList k), 3/4 ≤ success O (unifList k) k x ε := by
  have hL : ∀ i, G.degree i + 1 ≤ (unifList (G.maxDegree + 1) i).card := by
    intro i
    simp only [unifList, card_range]
    exact Nat.add_le_add_right (G.degree_le_maxDegree i) 1
  exact ⟨nonempty hL, fun _ hx => list_count O hL (fun _ => Subset.rfl) (Nat.succ_pos _) hx he he'⟩

end SpareOne
