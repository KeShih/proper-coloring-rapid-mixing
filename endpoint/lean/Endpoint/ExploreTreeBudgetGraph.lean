import Endpoint.ExploreTreeBudget
import Endpoint.ExploreTreeGeometryGraph

/-! # Charging the discovery tests in the graph

Only direct contacts need the actual prices of adjacent positions.
The island boundary estimate controls the large test, and the threshold
of a dyadic test pays for all its positions at the largest price.
-/

namespace Endpoint.Explore.GraphTests

open Finset Real Geometry

variable {V A : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
  (h : GraphTests V A q) (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A tested position adjacent to several parent users is counted once
in the test, and once for each of them in the row bound. -/
theorem direct_price (a : A) (r L : V → ℝ) (hr : ∀ x ∈ h.core, 0 ≤ r x / q)
    (hL : ∀ v ∈ h.users a,
      ∑ x ∈ G.neighborFinset v ∩ (h.core \ h.block a), r x / q ≤ L v) :
    ∑ x ∈ h.tested G (a,none), r x / q ≤ ∑ v ∈ h.users a, L v := by
  let P := h.tested G (a,none)
  calc
    _ ≤ ∑ x ∈ P, ∑ v ∈ h.users a, if x ∈ G.neighborFinset v then r x / q else 0 := by
      apply sum_le_sum
      intro x hx
      obtain ⟨hv,hU⟩ := mem_inter.mp hx
      obtain ⟨v,hv',hvx⟩ := mem_biUnion.mp hU
      have hp (w : V) (_ : w ∈ h.users a) :
          0 ≤ if x ∈ G.neighborFinset w then r x / q else 0 :=
        ite_nonneg (hr _ (mem_sdiff.mp hv).1) le_rfl
      simpa only [if_pos hvx] using single_le_sum hp hv'
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun v hv => le_trans ?_ (hL v hv)
      rw [← sum_filter]
      refine sum_le_sum_of_subset_of_nonneg ?_ fun x hx _ =>
        hr _ (mem_sdiff.mp (mem_inter.mp hx).2).1
      intro x hx
      obtain ⟨ht,hn⟩ := mem_filter.mp hx
      exact mem_inter.mpr ⟨hn,h.tested_sub G (a,none) ht⟩

variable [Fintype A] [DecidableEq A]

/-- The summed price of all stages for a parent is bounded by its
direct contacts and two additional units in the exponent. -/
theorem rations (α : A → ℝ) (r L : V → ℝ) (R lam : ℝ)
    (hq : 0 < q) (hξ : 0 < h.ξ) (hR : 0 ≤ R) (hQ : R ≤ h.Q)
    (hlam : lam * R ≤ h.ξ)
    (hsub : ∀ a, h.island a ⊆ h.block a)
    (hbd : ∀ a, edges G (h.island a) (h.island a)ᶜ ≤ lam * (q : ℝ)^2)
    (hα : ∀ i, 0 ≤ α i)
    (hh : ∀ x ∈ h.core, ∑ i with x ∈ h.users i, α i * exp (h.users i).card ≤ r x / q)
    (hr : ∀ x ∈ h.core, r x ≤ R)
    (hL : ∀ a, ∀ v ∈ h.users a,
      ∑ x ∈ G.neighborFinset v ∩ (h.core \ h.block a), r x / q ≤ L v) :
    ∃ b : A × GraphStage q → ℝ, (∀ p, 0 < b p) ∧
      (∀ p, ∑ D ∈ (h.search G).choices p, ∏ i ∈ D, α i ≤ b p) ∧
      (∀ a, ∏ t : GraphStage q, b (a,t) ≤ exp ((∑ v ∈ h.users a, L v) + 2)) := by
  have hp (x : V) (hx : x ∈ h.core) : 0 ≤ r x / q :=
    (sum_nonneg fun i _ => mul_nonneg (hα i) (exp_pos _).le).trans (hh x hx)
  have hc (p) : h.tested G p ⊆ h.core := (h.tested_sub G p).trans sdiff_subset
  refine (h.search G).rations_of_positions α (fun a => ∑ v ∈ h.users a, L v)
    h.users (h.tested G) r R h.Q hα ?_
    (fun p x hx => hh x (hc p hx)) (fun p x hx => hr x (hc p hx)) hQ h.hQ
    (fun a => h.direct_price G a r L hp (hL a)) ?_ (fun _ _ => le_rfl)
  · intro p i hi
    obtain ⟨x,hx⟩ := (mem_filter.mp hi).2
    exact ⟨x,mem_inter.mp hx⟩
  · intro a
    apply large_budget _ _ R h.ξ lam hq hξ hR hlam
    refine large_test_charge G (h.island a) (h.core \ h.block a) h.ξ (hbd a) ?_
    exact fun x hx => mem_compl.mpr fun hx' => (mem_sdiff.mp hx).2 (hsub a hx')

end Endpoint.Explore.GraphTests
