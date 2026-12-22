import Endpoint.OrderProjection
import Endpoint.Routing

/-! # Averaging block variances over exteriors

For pairwise disjoint blocks, the uniform average of the block departure
`∑_b (f - E[f | exterior of b])²` is the sum over blocks of the average
conditional variance (`Order.project_variance`). If each conditional
variance is at most `K` times the conditional single-site energy of its
block, averaging over exteriors (`Order.average_fiber`) turns the right
side into the global single-site energies of the block sites, and
disjointness bounds their sum by the full energy: no factor of the
number of blocks or sites appears.
-/

open Finset ColoringFiveQuarters Endpoint.Pinning

namespace Endpoint.External

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
  {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset C}

/-- One block: the average squared departure from the exterior projection
is at most `K` times the global energy of the block sites. -/
private lemma sum_one_block (s : Finset V) {K : ℝ} (f : (V → C) → ℝ)
    (hb : ∀ y ∈ Ω G L, finVar (pinned G L s y) f ≤
      K * ∑ i ∈ s, finNormSq (pinned G L s y) (Qv G L i f)) :
    finE (Ω G L) (fun y => (f y - Order.project G L s f y) ^ 2) ≤
      K * ∑ i ∈ s, finNormSq (Ω G L) (Qv G L i f) := by
  rw [Order.project_variance]
  refine (finE_mono _ hb).trans_eq ?_
  rw [finE_smul]
  congr 1
  unfold finE
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun i _ => ?_
  have h := Order.average_fiber G L s (fun y => Qv G L i f y * Qv G L i f y)
  unfold finE at h
  unfold finNormSq finInner
  exact h

/-- Summing per-block fiber bounds over disjoint blocks. The left side has
exactly the shape of `Endpoint.TerminalData.block`. -/
theorem block_sum {B : Type*} [Fintype B] (part : B → Finset V)
    (hdis : ∀ b b', b ≠ b' → Disjoint (part b) (part b')) {K : ℝ} (hK : 0 ≤ K)
    (f : (V → C) → ℝ)
    (hb : ∀ b, ∀ y ∈ Ω G L, finVar (pinned G L (part b) y) f ≤
      K * ∑ i ∈ part b, finNormSq (pinned G L (part b) y) (Qv G L i f)) :
    ∑ x : ↥(Ω G L), (1 / ((Ω G L).card : ℝ)) *
        Routing.departure (fun y : ↥(Ω G L) => f y)
          (fun b (x : ↥(Ω G L)) => Order.project G L (part b) f x) x ≤
      K * finInner (Ω G L) f (Lop G L f) := by
  have hl : ∑ x : ↥(Ω G L), (1 / ((Ω G L).card : ℝ)) *
        Routing.departure (fun y : ↥(Ω G L) => f y)
          (fun b (x : ↥(Ω G L)) => Order.project G L (part b) f x) x =
      ∑ b, finE (Ω G L) (fun y => (f y - Order.project G L (part b) f y) ^ 2) := by
    simp only [Routing.departure]
    rw [Finset.sum_coe_sort (Ω G L)
      (fun x => (1 / ((Ω G L).card : ℝ)) *
        ∑ b, (f x - Order.project G L (part b) f x) ^ 2)]
    unfold finE
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_div]
    refine sum_congr rfl fun x _ => ?_
    ring
  rw [hl]
  refine (sum_le_sum fun b _ => sum_one_block (part b) f (hb b)).trans ?_
  rw [← mul_sum, finInner_Lop_eq_sum_normSq]
  refine mul_le_mul_of_nonneg_left ?_ hK
  rw [← sum_biUnion (s := univ) (t := part) (fun b _ b' _ hbb' => hdis b b' hbb')]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => finNormSq_nonneg _ _)

end Endpoint.External
