import SpareOne.EdgeSequence
import SpareOne.Product

/-! # Exact and approximate counts from the edge probabilities

The initial normalizing factor is the product of the list sizes.
For ordinary colorings this is the number of unrestricted assignments.
-/

open Finset ColoringFiveQuarters
open scoped Classical

namespace SpareOne

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Edgeless instances have an explicit count even on an empty vertex set. -/
theorem edgeless_count (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
    (h : G = ⊥) : (Ω G L).card = ∏ v, (L v).card := by
  have he : Ω G L = Fintype.piFinset L := by
    ext σ
    simp [mem_Ω_iff, IsProper, h, Fintype.mem_piFinset]
  rw [he, Fintype.card_piFinset]

/-- There is exactly one coloring of the graph with no vertices. -/
theorem empty_count [IsEmpty V] (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ) :
    (Ω G L).card = 1 := by
  have h : G = ⊥ := by
    ext v
    exact isEmptyElim v
  rw [edgeless_count G L h]
  simp

/-- An edge ordering represented by the graph after each insertion. -/
structure EdgeOrder (G : SimpleGraph V) [DecidableRel G.Adj] where
  F : ℕ → SimpleGraph V
  x : ℕ → V
  y : ℕ → V
  h0 : F 0 = ⊥
  hlast : F G.edgeFinset.card = G
  le : ∀ i, F i ≤ G
  step : ∀ i < G.edgeFinset.card, EdgeStep (F i) (F (i + 1)) (x i) (y i)
  fresh : ∀ i < G.edgeFinset.card, ¬(F i).Adj (x i) (y i)

namespace EdgeOrder

theorem exists_order [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Nonempty (EdgeOrder G) := by
  obtain ⟨F, x, y, h0, hm, hle, hstep⟩ := edge_sequence_strict G
  exact ⟨⟨F, x, y, h0, hm, hle, fun i hi => (hstep i hi).1, fun i hi => (hstep i hi).2⟩⟩

variable {G : SimpleGraph V} [DecidableRel G.Adj] (O : EdgeOrder G) {L : V → Finset ℕ}

/-- Unnormalized count at step `j`. -/
noncomputable def Z (L : V → Finset ℕ) (j : ℕ) : ℝ :=
  (Ω (O.F j) L).card

/-- Exact success probability under the uniform law before the indicated insertion. -/
noncomputable def p (L : V → Finset ℕ) (i : Fin G.edgeFinset.card) : ℝ :=
  finE (Ω (O.F i.val) L) (fun σ => if σ (O.x i.val) ≠ σ (O.y i.val) then 1 else 0)

omit [DecidableEq V] in
theorem spare (hL : ∀ v, G.degree v + 1 ≤ (L v).card) (i : ℕ) (v : V) :
    (O.F i).degree v + 1 ≤ (L v).card :=
  (Nat.add_le_add_right (SimpleGraph.degree_le_of_le (O.le i)) 1).trans (hL v)

theorem Z_pos (hL : ∀ v, G.degree v + 1 ≤ (L v).card) (j : ℕ) :
    0 < O.Z L j :=
  Nat.cast_pos.mpr (card_pos.mpr (SpareOne.nonempty (O.spare hL j)))

theorem Z_zero (L : V → Finset ℕ) : O.Z L 0 = ∏ v, ((L v).card : ℝ) := by
  rw [Z, edgeless_count _ _ O.h0, Nat.cast_prod]

theorem Z_last (L : V → Finset ℕ) : O.Z L G.edgeFinset.card = (Ω G L).card := by
  have he : Ω (O.F G.edgeFinset.card) L = Ω G L := by
    ext σ
    simp only [mem_Ω_iff, O.hlast]
  rw [Z, he]

theorem ratio (L : V → Finset ℕ) (i : Fin G.edgeFinset.card) :
    O.p L i = O.Z L (i.val + 1) / O.Z L i.val :=
  (O.step i i.isLt).ratio L

theorem half_le (hL : ∀ v, G.degree v + 1 ≤ (L v).card) (i : Fin G.edgeFinset.card) :
    1 / 2 ≤ O.p L i :=
  (O.step i i.isLt).half_le (O.spare hL (i.val + 1))

/-- Edge telescoping for arbitrary spare-one lists, including zero edges. -/
theorem exact_count (hL : ∀ v, G.degree v + 1 ≤ (L v).card) :
    (∏ v, ((L v).card : ℝ)) * (∏ i, O.p L i) = (Ω G L).card := by
  rw [← O.Z_zero L, ← O.Z_last L, funext (O.ratio L)]
  exact product_ratios _ (O.Z L) (fun j _ => O.Z_pos hL j)

/-- Simultaneous additive accuracy on the edge probabilities gives relative
accuracy of the final estimate. The conclusion also covers the empty product. -/
theorem accuracy {ε : ℝ} (hL : ∀ v, G.degree v + 1 ≤ (L v).card)
    (hε : 0 < ε) (hε' : ε < 1) (a : Fin G.edgeFinset.card → ℝ)
    (ha : ∀ i, |a i - O.p L i| ≤ ε / (16 * G.edgeFinset.card)) :
    |(∏ v, ((L v).card : ℝ)) * (∏ i, a i) - (Ω G L).card| ≤ ε * (Ω G L).card := by
  rw [← O.Z_zero L, ← O.Z_last L]
  exact count_accuracy hε hε' (O.Z L) (fun j _ => O.Z_pos hL j)
    (O.p L) a (O.ratio L) (O.half_le hL) ha

/-- The ordinary chromatic count starts from the explicit power `q^n`. -/
theorem ordinary_exact_count {q : ℕ} (hq : G.maxDegree + 1 ≤ q) :
    (q : ℝ) ^ Fintype.card V * (∏ i, O.p (unifList q) i) = (Ω G (unifList q)).card := by
  have hL : ∀ i : V, G.degree i + 1 ≤ (unifList q i).card := by
    intro i
    rw [unifList, card_range]
    exact (Nat.add_le_add_right (G.degree_le_maxDegree i) 1).trans hq
  simpa only [unifList, card_range, prod_const, card_univ] using O.exact_count hL

/-- The ordinary coloring estimator, with a single relative error bound. -/
theorem ordinary_accuracy {q : ℕ} {ε : ℝ} (hq : G.maxDegree + 1 ≤ q)
    (hε : 0 < ε) (hε' : ε < 1) (a : Fin G.edgeFinset.card → ℝ)
    (ha : ∀ i, |a i - O.p (unifList q) i| ≤ ε / (16 * G.edgeFinset.card)) :
    |(q : ℝ) ^ Fintype.card V * (∏ i, a i) - (Ω G (unifList q)).card| ≤
      ε * (Ω G (unifList q)).card := by
  have hL : ∀ i : V, G.degree i + 1 ≤ (unifList q i).card := by
    intro i
    rw [unifList, card_range]
    exact (Nat.add_le_add_right (G.degree_le_maxDegree i) 1).trans hq
  simpa only [unifList, card_range, prod_const, card_univ] using O.accuracy hL hε hε' a ha

end EdgeOrder
end SpareOne

#print axioms SpareOne.edgeless_count
#print axioms SpareOne.empty_count
#print axioms SpareOne.EdgeStep.card_le
#print axioms SpareOne.EdgeStep.ratio
#print axioms SpareOne.EdgeStep.half_le
#print axioms SpareOne.EdgeOrder.exists_order
#print axioms SpareOne.EdgeOrder.exact_count
#print axioms SpareOne.EdgeOrder.accuracy
#print axioms SpareOne.EdgeOrder.ordinary_exact_count
#print axioms SpareOne.EdgeOrder.ordinary_accuracy
