import Endpoint.ExploreTreeColoring

/-! # Transferring a prescribing sweep to the graph search

The sweep runs on the subtype of legal colorings. Its singleton labels
are natural numbers. The search uses the original finset and labels
in the finite palette. The two descriptions give identical events.
-/

namespace Endpoint.Explore.BlockLayout

open Finset ColoringFiveQuarters
open scoped Classical
noncomputable section

variable {X : Type*} {Ω₀ : Finset X}

/-- Extend a subprobability on the legal state space by zero. -/
def extendMass (m : ↥Ω₀ → ℝ) (x : X) : ℝ :=
  if hx : x ∈ Ω₀ then m ⟨x,hx⟩ else 0

@[simp] theorem extendMass_apply (m : ↥Ω₀ → ℝ) (x : ↥Ω₀) :
    extendMass m x.val = m x := dif_pos x.property

theorem extendMass_nonneg {m : ↥Ω₀ → ℝ} (hm : ∀ x, 0 ≤ m x) :
    ∀ x ∈ Ω₀, 0 ≤ extendMass m x :=
  fun x hx => (extendMass_apply m ⟨x,hx⟩).symm ▸ hm ⟨x,hx⟩

/-- A single error payment for any event, including a union of failures. -/
theorem extendMass_bound (m : ↥Ω₀ → ℝ) (ν : X → ℝ) {ε : ℝ}
    (he : ∑ x, |m x - ν x.val| ≤ ε) :
    ∀ E ⊆ Ω₀, ∑ x ∈ E, ν x ≤ (∑ x ∈ E, extendMass m x) + ε := by
  intro E hE
  rw [add_comm, ← sub_le_iff_le_add, ← sum_sub_distrib]
  calc
    _ ≤ ∑ x ∈ E, |extendMass m x - ν x| := by
      refine sum_le_sum fun x _ => ?_
      rw [abs_sub_comm]
      exact le_abs_self _
    _ ≤ ∑ x ∈ Ω₀, |extendMass m x - ν x| :=
      sum_le_sum_of_subset_of_nonneg hE fun _ _ _ => abs_nonneg _
    _ ≤ ε := by
      rw [← sum_attach, attach_eq_univ]
      simpa only [extendMass_apply] using he

variable {V I : Type*} {U : I → Type*}
  [DecidableEq V] [Fintype V] [∀ i, DecidableEq (U i)]
  (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ}

local notation "colors" => (Ω G (unifList q))

/-- The singleton prescriptions need only cover the true singleton set.
Unused singleton prices on islands default to one. -/
theorem support_of_prescriptions [NeZero q] (S : Finset V)
    (Z : ∀ i, (V → ℕ) → U i) (w : ∀ i, U i → ℝ) (p : V → ℝ)
    (m : ↥colors → ℝ) (hm : ∀ x, 0 ≤ m x)
    (h : ∀ (J : Finset I) (z : ∀ i, U i) (F : Finset V), F ⊆ S → ∀ c : V → ℕ,
      (∑ x ∈ (univ.filter fun x : ↥colors => ∀ i ∈ J, Z i x.val = z i)
        with ∀ v ∈ F, x.val v = c v, m x) ≤
        (∏ i ∈ J, w i (z i)) * ∏ v ∈ F, p v) :
    SupportBound colors (extendMass m) Z (naturalLabel q) w
      (fun v => if v ∈ S then p v else 1) := by
  apply SupportBound.of_sites S (extendMass_nonneg hm)
  intro J F hF z c
  refine le_trans (le_of_eq ?_) (h J z F hF fun v => (c v).val)
  rw [filter_filter, sum_filter, ← sum_attach, attach_eq_univ, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  have hc (v : V) : naturalLabel q v x.val = c v ↔ x.val v = (c v).val := by
    rw [← Fin.val_inj, naturalLabel_val G x.property]
  simp only [hc, extendMass_apply]

/-- Convert the sweep's normalized squared-density error into the
event comparison needed by `coloring_tail`. -/
theorem weighted_transfer (f : (V → ℕ) → ℝ) (m : ↥colors → ℝ) {ε : ℝ}
    (he : ∑ x, |m x - f x.val ^ 2 / Fintype.card ↥colors| ≤ ε) :
    ∀ E ⊆ colors, ∑ x ∈ E, weighted G q f x ≤ (∑ x ∈ E, extendMass m x) + ε := by
  apply extendMass_bound
  simpa only [weighted, Fintype.card_coe] using he

end
end Endpoint.Explore.BlockLayout
