import Endpoint.ExploreTreeAtom

/-! # Extending the singleton alphabet to all vertices

A graph search uses the same vertex type for positions and singleton
labels. The sweep only needs to prescribe true singleton sites. Dropping
every other singleton constraint extends its bound with price one.
-/

namespace Endpoint.Explore

open Finset

variable {X I V C : Type*} {U : I → Type*} [DecidableEq V]
  [∀ i, DecidableEq (U i)] [DecidableEq C]
  {Ω : Finset X} {μ : X → ℝ} {Z : ∀ i, X → U i} {label : V → X → C}
  {w : ∀ i, U i → ℝ} {p : V → ℝ}

theorem SupportBound.of_sites (S : Finset V) (hμ : ∀ y ∈ Ω, 0 ≤ μ y)
    (h : ∀ (J : Finset I) (F : Finset V), F ⊆ S → ∀ (z : ∀ i, U i) (x : V → C),
      (∑ y ∈ Ω with (∀ i ∈ J, Z i y = z i) ∧ ∀ s ∈ F, label s y = x s, μ y) ≤
        (∏ i ∈ J, w i (z i)) * ∏ s ∈ F, p s) :
    SupportBound Ω μ Z label w (fun s => if s ∈ S then p s else 1) := by
  intro J F z x
  rw [← prod_filter, filter_mem_eq_inter]
  refine le_trans ?_ (h J (F ∩ S) inter_subset_right z x)
  refine sum_le_sum_of_subset_of_nonneg ?_ fun y hy _ => hμ y (mem_filter.mp hy).1
  intro y hy
  obtain ⟨ho, hz, hx⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨ho, hz, fun s hs => hx s (inter_subset_left hs)⟩

end Endpoint.Explore
