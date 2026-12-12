import Endpoint.Reduction
import Endpoint.OneStep
import Endpoint.Terminal

/-! # Local inputs for the endpoint reduction

The order and mask data supply the reveal recurrence. The comparison
paths use the same test and the same history weights as the ordinary pins.
Both inputs are chosen after the palette and energy thresholds.
-/

open ColoringFiveQuarters

namespace Endpoint

universe u

/-- The Walsh mode and curvature conditions at all feasible pins. -/
def OrdinaryWalshCurvature : Prop :=
  ∀ (W : Type u) [Fintype W] [DecidableEq W] [Nonempty W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (q : ℕ),
    (∀ v, G.degree v + 2 ≤ q) → Pinning.WalshCurvature G (unifList q)

theorem OrdinaryWalshCurvature.tree (h : OrdinaryWalshCurvature.{u}) :
    OrdinaryTreeBound.{u} := by
  intro W _ _ _ G _ q hdeg
  have hL : ∀ v, G.degree v + 2 ≤ (unifList q v).card := by
    simpa only [unifList, Finset.card_range] using hdeg
  exact Pinning.treeBound_of_walshCurvature hL (h W G q hdeg)

section Profile

variable {W : Type u} [Fintype W] [DecidableEq W]

/-- Local witnesses for a single low-energy test. The order data use the
same error budget as the projection and rejection bounds. -/
structure LocalBounds (G : SimpleGraph W) [DecidableRel G.Adj] (q : ℕ)
    (f : (W → ℕ) → ℝ) {H : Type u} [Fintype H] (p : RevealProfile H)
    (C k₀ d A r : ℕ) (c E : ℝ) : Prop where
  error_le : E ≤ 1 / ((Fintype.card W : ℝ) + 1) ^ r
  initial : p.V 0 = 1
  orders : ∃ (m : ℕ) (bad decay : ℝ), 0 ≤ bad ∧ 0 < decay ∧
    finInner (Ω G (unifList q)) f (Lop G (unifList q) f) + bad +
      Fintype.card W * Real.exp (-decay * q) ≤ E ∧
    ∀ t < p.T, ∃ s : OneStepData.{u} p.V t C (Fintype.card W) E,
      s.m = m ∧ s.q = q ∧
      s.energy = finInner (Ω G (unifList q)) f (Lop G (unifList q) f) ∧
      s.bad = bad ∧ s.decay = decay
  rejection : p.V p.T ≤ (∑ h, p.μ h * p.W h (p.count h)) + C * E
  count_le : ∀ h, p.count h ≤ Fintype.card W
  pin_nonneg : ∀ h k, k ≤ p.count h → 0 ≤ p.W h k
  pin : ∀ h k, k₀ ≤ k → k < p.count h →
    (1 - 1 / (c * ((k : ℝ) + 1))) * p.W h (k+1) ≤ p.W h k
  loss_nonneg : ∀ h, 0 ≤ p.loss h
  projection : p.projectionLoss ≤ C * E
  paths : Nonempty (TerminalData G q f p k₀ d A)

theorem LocalBounds.reveal {G : SimpleGraph W} [DecidableRel G.Adj] {q : ℕ}
    {f : (W → ℕ) → ℝ} {H : Type u} [Fintype H] {p : RevealProfile H}
    {C k₀ d A r : ℕ} {c E : ℝ} (h : LocalBounds G q f p C k₀ d A r c E) :
    RevealBounds p (Fintype.card W) C k₀ d A r c
      (finInner (Ω G (unifList q)) f (Lop G (unifList q) f)) E := by
  obtain ⟨paths⟩ := h.paths
  obtain ⟨m, bad, decay, hb, _, hbudget, horders⟩ := h.orders
  refine ⟨?_, ?_, h.error_le, h.initial, ?_, ?_,
    h.rejection, ?_, h.count_le, h.pin_nonneg, h.pin, h.loss_nonneg,
    h.projection, paths.terminal⟩
  · by_cases ht : p.T = 0
    · omega
    obtain ⟨s, _⟩ := horders (p.T - 1) (by omega)
    have := s.m_pos
    have := s.m_le
    have := s.half
    omega
  · exact ((le_add_of_nonneg_right hb).trans (le_add_of_nonneg_right (by positivity))).trans
      hbudget
  · rintro (_ | t) ht
    · rw [h.initial]
      exact zero_le_one
    obtain ⟨s, _⟩ := horders t ht
    exact s.next_nonneg
  · intro t ht
    obtain ⟨s, _⟩ := horders t ht
    exact s.step
  · intro i
    rw [← paths.law.marginal]
    exact Finset.sum_nonneg fun j _ => paths.law.nonneg (i, j)

end Profile

/-- Local data uniformly over intermediate palettes. The constants `C`, `k₀`,
and `c` are fixed before any accuracy is chosen. -/
def LocalEstimates : Prop :=
  ∃ (C k₀ : ℕ) (c : ℝ), 0 < c ∧ 2 ≤ c * ((k₀ : ℝ) + 1) ∧
    ∀ d : ℕ, ∃ A : ℕ, ∀ r : ℕ, ∃ K J : ℕ,
      ∀ (W : Type u) [Fintype W] [DecidableEq W] [Nonempty W]
        (G : SimpleGraph W) [DecidableRel G.Adj] (q : ℕ),
        (∀ v, G.degree v + 2 ≤ q) →
        (K : ℝ) * Real.log ((Fintype.card W : ℝ) + 1) ≤ q →
        q ≤ 2 * Fintype.card W →
        ∀ f : (W → ℕ) → ℝ, finE (Ω G (unifList q)) f = 0 →
          finNormSq (Ω G (unifList q)) f = 1 →
          finInner (Ω G (unifList q)) f (Lop G (unifList q) f) ≤
            1 / (((Fintype.card W : ℝ) + 1) ^ J) →
          ∃ (E : ℝ) (H : Type u) (_ : Fintype H) (p : RevealProfile H),
            LocalBounds G q f p C k₀ d A r c E

theorem LocalEstimates.reveal (h : LocalEstimates.{u}) : RevealEstimates.{u} := by
  obtain ⟨C, k₀, c, hc, hstart, hC⟩ := h
  refine ⟨C, k₀, c, hc, hstart, ?_⟩
  intro d
  obtain ⟨A, hA⟩ := hC d
  refine ⟨A, ?_⟩
  intro r
  obtain ⟨K, J, hK⟩ := hA r
  refine ⟨K, J, ?_⟩
  intro W _ _ _ G _ q hdeg hlow hhigh f hmean hnorm D hD
  obtain ⟨E, H, hH, p, hp⟩ := hK W G q hdeg hlow hhigh f hmean hnorm hD
  exact ⟨E, H, hH, p, hp.reveal⟩

/-- The two remaining inputs suffice for the uniform endpoint assertion. -/
theorem endpoint_of_local_estimates (hw : OrdinaryWalshCurvature.{u})
    (hl : LocalEstimates.{u}) : Statement.{u} :=
  endpoint_of_tree_and_reveal hw.tree hl.reveal

end Endpoint
