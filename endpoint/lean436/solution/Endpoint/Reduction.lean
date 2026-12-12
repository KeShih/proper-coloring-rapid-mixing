import Endpoint.Assembly
import Endpoint.Recurrence
import Endpoint.Tree

/-! # Reduction to the pinned tree inequality and reveal estimates

For logarithmic palettes the tree bound is needed on each pinned fibre
of the ordinary colouring problem. For intermediate palettes the input
consists of the one-step estimates and the terminal comparison for the
same accepted histories. The exponents in the conclusion are uniform.
-/

open ColoringFiveQuarters

namespace Endpoint

universe u

/-- Inequality (4) at all feasible pins of ordinary two-spare instances. -/
def OrdinaryTreeBound : Prop :=
  ∀ (W : Type u) [Fintype W] [DecidableEq W] [Nonempty W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (q : ℕ),
    (∀ v, G.degree v + 2 ≤ q) → Pinning.TreeBound G (unifList q)

theorem OrdinaryTreeBound.hereditarySI (h : OrdinaryTreeBound.{u}) :
    OrdinaryHereditarySI.{u} := by
  intro W _ _ _ G _ q hdeg
  have hL : ∀ v, G.degree v + 2 ≤ (unifList q v).card := by
    simpa only [unifList, Finset.card_range] using hdeg
  exact Pinning.hereditarySI_of_pairBound hL
    (Pinning.pairBound_of_treeBound hL (h W G q hdeg))

/-- Scalar data for the two stages. `V t` is the variance after `t` reveals.
At an accepted history `h`, ordinary pins start with `count h` live sites.
`W h k` is the variance at `k` remaining sites, and `loss h` is the final
mean squared projection error. The weights include acceptance. -/
structure RevealProfile (H : Type*) where
  T : ℕ
  V : ℕ → ℝ
  μ : H → ℝ
  count : H → ℕ
  W : H → ℕ → ℝ
  loss : H → ℝ

variable {H : Type*} [Fintype H]

noncomputable def RevealProfile.variance (p : RevealProfile H) (k₀ : ℕ) : ℝ :=
  ∑ h, p.μ h * p.W h (min (p.count h) k₀)

noncomputable def RevealProfile.projectionLoss (p : RevealProfile H) : ℝ :=
  ∑ h, p.μ h * p.loss h

/-- Local estimates for a single normalized test of energy `D`. The terminal
comparison (64) uses the same weighted variance and loss as the pinning stage. -/
structure RevealBounds (p : RevealProfile H) (n C k₀ d A r : ℕ) (c D E : ℝ) : Prop where
  length_le : p.T ≤ n
  energy_le : D ≤ E
  error_le : E ≤ 1 / ((n : ℝ) + 1) ^ r
  initial : p.V 0 = 1
  variance_nonneg : ∀ t ≤ p.T, 0 ≤ p.V t
  step : ∀ t < p.T, p.V t ≤ (1 + C / ((t : ℝ) + 1)) * p.V (t+1) + C * E
  rejection : p.V p.T ≤ (∑ h, p.μ h * p.W h (p.count h)) + C * E
  weight_nonneg : ∀ h, 0 ≤ p.μ h
  count_le : ∀ h, p.count h ≤ n
  pin_nonneg : ∀ h k, k ≤ p.count h → 0 ≤ p.W h k
  pin : ∀ h k, k₀ ≤ k → k < p.count h →
    (1 - 1 / (c * ((k : ℝ) + 1))) * p.W h (k+1) ≤ p.W h k
  loss_nonneg : ∀ h, 0 ≤ p.loss h
  projection : p.projectionLoss ≤ C * E
  terminal : p.variance k₀ ≤ ((n : ℝ) + 1) ^ A * (D + p.projectionLoss) +
    1 / ((n : ℝ) + 1) ^ d

/-- Summing the two recurrences gives the hypotheses for the scalar
contradiction. The polynomial cost depends only on the reveal constants. -/
theorem RevealBounds.estimates {p : RevealProfile H} {n C P k₀ d A r : ℕ} {c D E : ℝ}
    (h : RevealBounds p n C k₀ d A r c D E) (hn : 1 ≤ n) (hD : 0 ≤ D)
    (hc : 0 < c) (hstart : 2 ≤ c * ((k₀ : ℝ) + 1)) (hP : 2 ≤ c * P) :
    EstimateBounds ((n : ℝ) + 1) D E (p.variance k₀) p.projectionLoss
      (C + (C + P + 1)) d A r := by
  have hE := hD.trans h.energy_le
  obtain ⟨hproj, hreveal⟩ := Recurrence.reveal p.V p.μ p.count p.W
    hn h.length_le hE h.projection h.initial h.variance_nonneg h.step h.rejection
    hc hstart hP h.weight_nonneg h.count_le h.pin_nonneg h.pin
    (rfl : p.variance k₀ = ∑ i, p.μ i * p.W i (min (p.count i) k₀))
  refine ⟨hE, ?_, ?_, h.energy_le, h.error_le, hreveal, hproj, h.terminal⟩
  · exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (h.weight_nonneg i) (h.pin_nonneg i _ (min_le_left _ _))
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (h.weight_nonneg i) (h.loss_nonneg i)

/-- The remaining intermediate-palette input. First fix the constants of
the two local recurrences. For each accuracy `d` choose the exponent of (64)
before the error power `r` and the thresholds in (46). -/
def RevealEstimates : Prop :=
  ∃ (C k₀ : ℕ) (c : ℝ), 0 < c ∧ 2 ≤ c * ((k₀ : ℝ) + 1) ∧
    ∀ d : ℕ, ∃ A : ℕ, ∀ r : ℕ, ∃ K J : ℕ,
      ∀ (W : Type u) [Fintype W] [DecidableEq W] [Nonempty W]
        (G : SimpleGraph W) [DecidableRel G.Adj] (q : ℕ),
        (∀ v, G.degree v + 2 ≤ q) →
        (K : ℝ) * Real.log ((Fintype.card W : ℝ) + 1) ≤ q →
        q ≤ 2 * Fintype.card W →
        ∀ f : (W → ℕ) → ℝ, finE (Ω G (unifList q)) f = 0 →
          finNormSq (Ω G (unifList q)) f = 1 →
          let D := finInner (Ω G (unifList q)) f (Lop G (unifList q) f)
          D ≤ 1 / (((Fintype.card W : ℝ) + 1) ^ J) →
          ∃ (E : ℝ) (H : Type u) (hH : Fintype H) (p : RevealProfile H),
            @RevealBounds H hH p (Fintype.card W) C k₀ d A r c D E

/-- Choose the ordinary pinning exponent uniformly, before either accuracy. -/
theorem RevealEstimates.medium (h : RevealEstimates.{u}) : MediumEstimates.{u} := by
  obtain ⟨C, k₀, c, hc, hstart, hC⟩ := h
  obtain ⟨P, hP⟩ := exists_nat_ge (2 / c)
  have hpin : 2 ≤ c * P := (div_le_iff₀' hc).mp hP
  refine ⟨C + (C + P + 1), ?_⟩
  intro d
  obtain ⟨A, hA⟩ := hC d
  refine ⟨A, ?_⟩
  intro r
  obtain ⟨K, J, hK⟩ := hA r
  refine ⟨K, J, ?_⟩
  intro W _ _ _ G _ q hdeg hlow hhigh f hmean hnorm D hD
  obtain ⟨E, H, hH, p, hp⟩ := hK W G q hdeg hlow hhigh f hmean hnorm hD
  exact ⟨E, p.variance k₀, p.projectionLoss,
    hp.estimates Fintype.card_pos (finInner_Lop_nonneg _ _ _) hc hstart hpin⟩

/-- Conditional endpoint theorem for the genuine random-site chain. -/
theorem endpoint_of_tree_and_reveal (htree : OrdinaryTreeBound.{u})
    (hreveal : RevealEstimates.{u}) : Statement.{u} :=
  statement_of_estimates htree.hereditarySI hreveal.medium

end Endpoint
