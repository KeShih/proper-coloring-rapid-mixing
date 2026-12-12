import Endpoint.Pair
import Endpoint.Perturb

/-! # Passing to tied spare weights

At a perturbed weight, the original mass of each chosen tree dominates
the original minimum. This comparison leaves just the continuous minimum
mass in the denominators. No convergence of the chosen trees is required.
-/

open Finset Filter Topology Endpoint.Pinning Endpoint.Forest

namespace Endpoint.Palette

private theorem limit_cost {K S U : Type*} [Fintype K] [Fintype S] [TopologicalSpace U]
    (A : K → S → ℝ) (a : K → ℝ) (b : U → K → ℝ) (u : U)
    (ha : ∀ k, 0 < a k) (hb : ∀ k, Tendsto (fun w => b w k) (𝓝 u) (𝓝 (a k)))
    (h : ∀ f : S → ℝ, ∃ᶠ w in 𝓝 u,
      cost a (slow A (b w) f) ≤ 2 * ∑ x, (total A (slow A (b w) f) x) ^ 2) :
    SpareCurvature A a := by
  intro f
  have hs (k : K) : Tendsto (fun w => slow A (b w) f k) (𝓝 u) (𝓝 (slow A a f k)) :=
    tendsto_const_nhds.div (hb k) (ha k).ne'
  have ht (x : S) :
      Tendsto (fun w => total A (slow A (b w) f) x) (𝓝 u) (𝓝 (total A (slow A a f) x)) := by
    unfold total
    exact tendsto_finsetSum _ fun k _ => tendsto_const_nhds.mul (hs k)
  refine le_of_tendsto_of_tendsto_of_frequently ?_ ?_ (h f)
  · unfold cost
    exact tendsto_finsetSum _ fun k _ => tendsto_const_nhds.mul ((hs k).pow 2)
  · exact tendsto_const_nhds.mul (tendsto_finsetSum _ fun x _ => (ht x).pow 2)

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ) (s : Finset V) (σ : V → ℕ)

private theorem continuous_mass (k : Walsh.Mode (B G L s σ)) :
    Continuous (fun w => mass G L s σ w k) := by
  let g := fun (d : Finset V) (w : V → ℝ) => ∑ i ∈ d, w i
  have hg : ∀ d, Continuous (g d) := fun d =>
    continuous_finsetSum d fun i _ => continuous_apply i
  have hc := Continuous.finset_inf' (f := g) (Walsh.trees_nonempty (B G L s σ) k)
    (fun d _ => hg d)
  have he : (fun w => mass G L s σ w k) =
      (Walsh.trees (B G L s σ) k).inf' (Walsh.trees_nonempty _ k) g := by
    ext w
    rw [Finset.inf'_apply]
    rfl
  exact he.symm ▸ hc

/-- Generic positive vertex weights suffice for spare curvature at every
feasible tie pattern. The spare weights need only be positive at live vertices. -/
theorem spare_limit (hpos : ∀ i ∈ s, 0 < spare G L s σ i)
    (h : ∀ w : V → ℝ, (∀ i, 0 < w i) → Generic w →
      ∀ c : Walsh.Mode (B G L s σ) → Finset V,
      Wins (Walsh.trees (B G L s σ)) (fun d => ∑ i ∈ d, w i) c →
      ∀ f, cost (fun k => ∑ i ∈ c k, spare G L s σ i)
          (slow (Walsh.rows (B G L s σ)) (mass G L s σ w) f) ≤
        2 * ∑ x, (total (Walsh.rows (B G L s σ))
          (slow (Walsh.rows (B G L s σ)) (mass G L s σ w) f) x) ^ 2) :
    SpareCurvature (Walsh.rows (B G L s σ)) (Walsh.weight (B G L s σ)) := by
  let u := fun i => if i ∈ s then spare G L s σ i else 1
  have hu : ∀ i, 0 < u i := by
    intro i
    unfold u
    split
    · exact hpos i ‹_›
    · exact zero_lt_one
  have he : mass G L s σ u = Walsh.weight (B G L s σ) := by
    funext k
    unfold mass Walsh.weight
    apply inf'_congr _ rfl
    intro d hd
    obtain ⟨j, _, rfl⟩ := mem_map.mp hd
    exact sum_congr rfl fun i hi => if_pos ((Cube.act j).1 hi)
  apply limit_cost _ _ (mass G L s σ) u
  · intro k
    rw [← he]
    apply (lt_inf'_iff _).mpr
    intro d hd
    obtain ⟨j, _, rfl⟩ := mem_map.mp hd
    exact sum_pos (fun i _ => hu i) ((B G L s σ).nonempty k.1 j)
  · intro k
    rw [← he]
    exact (continuous_mass G L s σ k).continuousAt
  · intro f
    refine (frequently_generic_pos u hu).mono ?_
    rintro w ⟨hgen, hw⟩
    choose c hc using fun k => exists_min_image (Walsh.trees (B G L s σ) k)
      (fun d => ∑ i ∈ d, w i) (Walsh.trees_nonempty _ k)
    refine le_trans ?_ (h w hw hgen c hc f)
    exact sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_right (inf'_le _ (hc k).1) (sq_nonneg _)

end Endpoint.Palette
