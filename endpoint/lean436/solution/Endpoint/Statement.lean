import ColoringFiveQuarters.Consequences

/-! # Uniform polynomial mixing at two spare colours

The constants precede the graph, the palette and the initial colouring. We
give an all-times TV bound, so the integer round-up never enters a proof.
The finite state space is the set of proper maps into {0,...,q-1}.
-/

open ColoringFiveQuarters

namespace Endpoint

universe u

noncomputable section

variable {V : Type u} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ)

/-- Worst-start total variation at time t for a specified start x. -/
def distance (t : ℕ) (x : V → ℕ) : ℝ :=
  tvDist (Ω G (unifList q))
    (fun y => markovPow (Ω G (unifList q)) (heatBathKernel G (unifList q)) t x y)

/-- The polynomial uses the number of vertices alone. -/
def guarantee (B : ℝ) : Prop :=
  IsRevPSDChain (Ω G (unifList q)) (heatBathKernel G (unifList q)) ∧
  HasChainGap (Ω G (unifList q)) (heatBathKernel G (unifList q)) (1 / B) ∧
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ x ∈ Ω G (unifList q), ∀ t : ℕ,
    B * (1 + Real.log (1 / ε)) ≤ (t : ℝ) → distance G q t x ≤ ε

/-- Main assertion. Allowing the same polynomial for relaxation and mixing
only strengthens the bound, since its exponent can be increased. -/
def Statement : Prop :=
  ∃ C : ℕ, 0 < C ∧
    ∀ (W : Type u) [Fintype W] [DecidableEq W] [Nonempty W]
      (F : SimpleGraph W) [DecidableRel F.Adj] (k : ℕ),
      (∀ v, F.degree v + 2 ≤ k) →
      guarantee F k (((Fintype.card W : ℝ) + 1) ^ C)

/-- Normalized test inequality, used in the intermediate-palette regime. -/
def testBound (b : ℝ) : Prop :=
  ∀ f : (V → ℕ) → ℝ, finE (Ω G (unifList q)) f = 0 →
    finNormSq (Ω G (unifList q)) f = 1 →
    b ≤ finInner (Ω G (unifList q)) f (Lop G (unifList q) f)

lemma guarantee.mono {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ} {A B : ℝ}
    (h : guarantee G q A) (hA : 0 < A) (hAB : A ≤ B) : guarantee G q B := by
  refine ⟨h.1, fun f => le_trans ?_ (h.2.1 f), ?_⟩
  · exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hA hAB) (finVar_nonneg _ _)
  · intro ε he he' x hx t ht
    apply h.2.2 ε he he' x hx t
    have : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div he).mpr he'.le)
    exact (mul_le_mul_of_nonneg_right hAB (by positivity : 0 ≤ 1 + Real.log (1 / ε))).trans ht

end

end Endpoint
