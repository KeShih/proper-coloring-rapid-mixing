import Endpoint.Reduction
import Endpoint.Routing

/-! # Terminal data for the reveal profile

A history in the profile can have many outcomes of the subsequent true
pins. We sum their residual variances and the joint projection losses on
the original colourings. Equation (64) follows from the routing data.
-/

namespace Endpoint

open ColoringFiveQuarters Finset Routing
open scoped Classical

noncomputable section

universe u

variable {W H : Type u} [Fintype W] [DecidableEq W] [Fintype H]

/-- A terminal history consists of an accepted reveal history and one
outcome of the remaining pins. Zero weights allow common finite index
sets across different histories. -/
structure TerminalLaw (G : SimpleGraph W) [DecidableRel G.Adj] (q : ℕ)
    (f : (W → ℕ) → ℝ) (p : RevealProfile H) (k₀ : ℕ) where
  pins : ℕ
  labels : ℕ
  lifts : ℕ
  probability : H × Fin pins → ℝ
  nonneg : ∀ t, 0 ≤ probability t
  marginal : ∀ h, ∑ i, probability (h, i) = p.μ h
  space : H × Fin pins → Finset (Fin labels)
  value : H × Fin pins → Fin labels → ℝ
  variance : ∀ h, p.μ h * p.W h (min (p.count h) k₀) =
    ∑ i, probability (h, i) * finVar (space (h, i)) (value (h, i))
  joint : Routing.Lift ↥(Ω G (unifList q)) (Fin lifts)
  history : Fin lifts → H × Fin pins
  label : Fin lifts → Fin labels
  mem : ∀ u, label u ∈ space (history u)
  projected : ∀ u, joint.F u = value (history u) (label u)
  loss : ∀ h, p.μ h * p.loss h =
    ∑ u with (history u).1 = h, joint.joint u * (f (joint.base u) - joint.F u) ^ 2

variable {G : SimpleGraph W} [DecidableRel G.Adj] {q : ℕ}
    {f : (W → ℕ) → ℝ} {p : RevealProfile H} {k₀ d A : ℕ}

namespace TerminalLaw

variable (t : TerminalLaw G q f p k₀)

lemma variance_eq :
    p.variance k₀ = ∑ z, t.probability z * finVar (t.space z) (t.value z) := by
  rw [RevealProfile.variance, Fintype.sum_prod_type]
  exact sum_congr rfl fun h _ => t.variance h

lemma loss_eq :
    p.projectionLoss = Routing.loss t.joint (fun x => f x) := by
  unfold RevealProfile.projectionLoss Routing.loss
  simp_rw [t.loss]
  exact sum_fiberwise_of_maps_to (fun u _ => mem_univ (t.history u).1) _

end TerminalLaw

/-- The residual edges, with their history probabilities and curvature
coefficients included in the weights. -/
structure TerminalEdges (t : TerminalLaw G q f p k₀) where
  count : ℕ
  history : Fin count → H × Fin t.pins
  left : Fin count → Fin t.labels
  right : Fin count → Fin t.labels
  left_mem : ∀ e, left e ∈ t.space (history e)
  right_mem : ∀ e, right e ∈ t.space (history e)
  weight : Fin count → ℝ
  nonneg : ∀ e, 0 ≤ weight e
  curvature : ∀ z, t.probability z * finVar (t.space z) (t.value z) ≤
    ∑ e with history e = z, weight e *
      (t.value (history e) (left e) - t.value (history e) (right e)) ^ 2

def TerminalEdges.delta {t : TerminalLaw G q f p k₀} (E : TerminalEdges t)
    (e : Fin E.count) : ℝ :=
  t.value (E.history e) (E.left e) - t.value (E.history e) (E.right e)

/-- Finite witnesses for the original-space comparison. The budgets
bound block departures, visits to original states, the two endpoint
loads and the weighted bad lifts, separately. -/
structure TerminalData (G : SimpleGraph W) [DecidableRel G.Adj] (q : ℕ)
    (f : (W → ℕ) → ℝ) (p : RevealProfile H) (k₀ d A : ℕ) where
  law : TerminalLaw G q f p k₀
  edges : TerminalEdges law
  blocks : ℕ
  pathCount : ℕ
  discarded : ℕ
  length : ℕ
  mean : Fin blocks → ↥(Ω G (unifList q)) → ℝ
  routes : Routing.Paths ↥(Ω G (unifList q)) (Fin law.lifts) (Fin blocks)
    (Fin pathCount) length law.joint mean
  failed : Routing.Discard ↥(Ω G (unifList q)) (Fin law.lifts) (Fin discarded) law.joint
  goodEdge : Fin pathCount → Fin edges.count
  badEdge : Fin discarded → Fin edges.count
  cover : ∀ e, edges.weight e ≤
    load routes.weight goodEdge e + load failed.weight badEdge e
  goodEnds : ∀ r, edges.delta (goodEdge r) ^ 2 =
    (law.joint.F (routes.src r) - law.joint.F (routes.dst r)) ^ 2
  badEnds : ∀ j, edges.delta (badEdge j) ^ 2 =
    (failed.endpoint j false - failed.endpoint j true) ^ 2
  visitFactor : ℝ
  endpointFactor : ℝ
  badFactor : ℝ
  blockFactor : ℝ
  exceptional : ℝ
  visit_nonneg : 0 ≤ visitFactor
  visits : ∀ x, routes.visits x ≤ visitFactor * (1 / (Ω G (unifList q)).card)
  sources : ∀ u, load routes.weight routes.src u ≤ endpointFactor * law.joint.joint u
  destinations : ∀ u, load routes.weight routes.dst u ≤ endpointFactor * law.joint.joint u
  bad_load : ∀ u, failed.mass u ≤ badFactor * law.joint.joint u
  bad_cost : ∑ u, failed.mass u * f (law.joint.base u) ^ 2 ≤ exceptional
  block : ∑ x : ↥(Ω G (unifList q)), (1 / ((Ω G (unifList q)).card : ℝ)) *
      departure (fun y : ↥(Ω G (unifList q)) => f y) mean x ≤
    blockFactor * finInner (Ω G (unifList q)) f (Lop G (unifList q) f)
  energy_budget : 12 * (length : ℝ) * visitFactor * blockFactor ≤
    ((Fintype.card W : ℝ) + 1) ^ A
  loss_budget : 6 * endpointFactor + 8 * badFactor ≤ ((Fintype.card W : ℝ) + 1) ^ A
  error_budget : 8 * exceptional ≤ 1 / ((Fintype.card W : ℝ) + 1) ^ d

/-- The terminal field of the reveal reduction, derived from the path data. -/
theorem TerminalData.terminal (t : TerminalData G q f p k₀ d A) :
    p.variance k₀ ≤ ((Fintype.card W : ℝ) + 1) ^ A *
      (finInner (Ω G (unifList q)) f (Lop G (unifList q) f) + p.projectionLoss) +
      1 / ((Fintype.card W : ℝ) + 1) ^ d := by
  rw [t.law.variance_eq, t.law.loss_eq]
  refine le_trans ?_ (add_le_add_right t.error_budget _)
  exact Routing.comparison64 G (unifList q) f t.law.probability t.law.space t.law.value
    t.law.joint t.mean t.routes t.failed t.edges.history t.edges.weight t.edges.delta
    t.goodEdge t.badEdge t.edges.curvature t.cover t.goodEnds t.badEnds
    t.visit_nonneg t.visits t.sources t.destinations t.bad_load t.bad_cost t.block
    t.energy_budget t.loss_budget

end

end Endpoint

