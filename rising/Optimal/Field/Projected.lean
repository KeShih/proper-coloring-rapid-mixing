import Optimal.Field.Cost
import Optimal.Field.Active
import Optimal.Field.EnergyAvg
import Optimal.Field.Gap

/-! # The weighted projection estimate in the presence of fixed leaves -/

open Finset ColoringFiveQuarters Potts Potts.Sampling

noncomputable section
namespace Optimal.Field

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {β : Sym2 V → ℝ} {A : V → Finset ℕ} {q : ℕ} {w r : V → ℝ} {u : V → ℕ → ℝ}

/-- Each site carries either the zero observable or one fixed neighbor
of each list color, with the edge factor equal to its activity. -/
def HasLeaves (G : SimpleGraph V) (β : Sym2 V → ℝ) (A : V → Finset ℕ)
    (w r : V → ℝ) (u : V → ℕ → ℝ) : Prop :=
  ∀ i, u i = 0 ∨ ∃ h : ℕ → ℝ,
    0 < r i ∧ w i = r i * (∑ a ∈ A i, h a) ∧
    (∀ a ∈ A i, 0 < h a) ∧
    (∀ a ∈ A i, ∃ v, G.Adj i v ∧ A v = {a} ∧ β s(i,v) = h a)

private theorem cost_le_moment (hA : ∀ i, A i ⊆ range q)
    (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hw : ∀ i, 0 < w i) (hl : HasLeaves G β A w r u) (i : V) :
    (∑ a ∈ A i, ∑ b ∈ A i, if a < b then activity G β A i a b *
      (u i a - u i b)^2 / w i else 0) ≤
      2 * ∑ x ∈ supp G β 0 A q, weight G β 0 A q x * (u i (x i) ^ 2 / r i) := by
  rcases hl i with hu | ⟨h, hr, he, hh, hleaf⟩
  · simp [hu]
  have hi : ∀ x ∈ supp G β 0 A q, ∀ j, x j ∈ A j := by
    rw [supp_eq_zeroEdges hA hβ]
    exact fun _ hx => (mem_Ω_iff'.mp hx).1
  rw [← marg_moment hi]
  refine pair_cost _ _ h _ _ hr (hw i) he ?_ hh ?_
  · intro a _
    exact sum_nonneg fun _ hx => (mem_filter.mp (mem_filter.mp hx).1).2.le
  · exact fun _ ha _ hb hab => activity_le hA hβ h hleaf ha hb hab

/-- Weighted covariance inequality on the positive support of the Potts model. -/
theorem projected (hA : ∀ i, A i ⊆ range q)
    (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hw : ∀ i, 0 < w i) (hs : ∀ i, w i ≤ effSpare G β A i)
    (hl : HasLeaves G β A w r u) :
    let T := supp G β 0 A q
    let W := weight G β 0 A q
    let g := fun x : V → ℕ => ∑ i, u i (x i)
    (∑ x ∈ T, W x * g x ^ 2) - (∑ x ∈ T, W x * g x)^2 / (∑ x ∈ T, W x) ≤
      ∑ x ∈ T, W x * ∑ i, (u i (x i)) ^ 2 / r i := by
  intro T W g
  refine (poincare_supp hA hβ hw (fun i => (hw i).trans_le (hs i))
    (fun i _ => hs i) g).trans ?_
  have h := (dirichlet_additive_le G β A q hβ hw u).trans
    (sum_le_sum (s := univ) fun i _ => cost_le_moment hA hβ hw hl i)
  rw [← mul_sum, sum_comm] at h
  simp only [← mul_sum] at h
  rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_assoc] at h
  exact le_of_mul_le_mul_left h (by norm_num : (0 : ℝ) < 2)

end Optimal.Field
