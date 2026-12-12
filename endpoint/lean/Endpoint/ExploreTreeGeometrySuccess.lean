import Endpoint.ExploreTreeGeometryGraph

/-! # Charging successful tests in a discovery log

Each successful test adds new atoms with at least its threshold of users.
Both large-incidence and dyadic tests can therefore share one bound. Direct
tests use the neighborhoods of the discovered users.
-/

namespace Endpoint.Explore

open Finset Geometry

noncomputable section

namespace Search

variable {A T : Type*} [DecidableEq A] [DecidableEq T]
  {M : Search A T} {D : Finset A} {root : A} {r : Log A T}

theorem Reached.success_subset_seen (hr : M.Reached D root r) :
    r.success ⊆ r.seen := by
  induction hr with
  | root _ => exact Subset.rfl
  | @step r _ p _ ih =>
    simp only [advance]
    split
    · exact ih.trans (subset_insert _ _)
    · exact insert_subset_insert _ ih

/-- Successful tests are paid for by disjoint sets of newly discovered atoms. -/
theorem Reached.success_threshold (hr : M.Reached D root r) :
    ∑ p ∈ r.success, M.threshold p ≤ ∑ i ∈ r.found, M.users i := by
  induction hr with
  | root _ => simp [start]
  | @step r hr p hp ih =>
    have hd : Disjoint r.found (M.reply D r p) := by
      exact disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp (M.reply_sub D r p hj)).2 hi
    have hn : p ∉ r.success := fun hs => hp.2 (hr.success_subset_seen hs)
    simp only [advance, sum_union hd]
    split
    · exact ih.trans (Nat.le_add_right _ _)
    · rename_i hne
      rw [sum_insert hn, add_comm]
      exact Nat.add_le_add ih ((mem_filter.mp (M.reply_mem D r p)).2.resolve_left hne)

end Search

namespace GraphTests

variable {V A : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
  (h : GraphTests V A q) (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Both kinds of incidence test cost at most q times their threshold. -/
theorem incidence_test_size (p : A × GraphStage q) (hinc : p.2 ≠ none)
    (hq : 0 < q) (hξ : 0 < h.ξ) (hY : h.island p.1 ⊆ h.block p.1)
    (hbd : edges G (h.island p.1) (h.island p.1)ᶜ ≤ h.ξ * (q:ℝ)^2) :
    (h.tested G p).card ≤ q * h.threshold G p := by
  rcases p with ⟨i, _ | (_ | ℓ)⟩
  · exact (hinc rfl).elim
  · rw [threshold_large, mul_one, tested_large]
    refine large_card G _ _ hq hξ le_rfl hbd ?_
    exact fun _ hv => mem_compl.mpr fun hm => (mem_sdiff.mp hv).2 (hY hm)
  · let p : A × GraphStage q := (i,some (some ℓ))
    have hs : (h.tested G p).card / (q : ℝ) ≤ h.threshold G p := by
      calc
        _ ≤ (h.tested G p).card / (q : ℝ) + ℓ.val + 1 := by
          rw [add_assoc]
          exact le_add_of_nonneg_right (by positivity)
        _ ≤ h.Q * ((h.tested G p).card / (q : ℝ) + ℓ.val + 1) :=
          le_mul_of_one_le_left (by positivity) h.hQ
        _ ≤ _ := Nat.le_ceil _
    rw [Nat.mul_comm]
    exact_mod_cast (div_le_iff₀ (by positivity : (0:ℝ) < q)).mp hs

variable [Fintype A] [DecidableEq A] {D : Finset A} {root : A}
  {r : Log A (GraphStage q)}

/-- A single budget for all successful incidence tests and a second one
for direct tests suffice, even at intermediate stages of the search. -/
theorem success_size_two (hr : (h.search G).Reached D root r)
    (hq : 0 < q) (hξ : 0 < h.ξ) (hd : Bounded G q)
    (hY : ∀ i ∈ D, h.island i ⊆ h.block i)
    (hbd : ∀ i ∈ D, edges G (h.island i) (h.island i)ᶜ ≤ h.ξ * (q:ℝ)^2) :
    (r.success.biUnion (h.tested G)).card ≤ 2*q*∑ i ∈ r.found, (h.users i).card := by
  let direct (i : A) := h.tested G (i,none)
  let T := r.success.filter fun p => p.2 ≠ none
  let W := ∑ i ∈ r.found, (h.users i).card
  have parent (p) (hp : p ∈ r.success) : p.1 ∈ r.found :=
    hr.seen_sub _ p (hr.success_subset_seen hp)
  have hcover : r.success.biUnion (h.tested G) ⊆
      r.found.biUnion direct ∪ T.biUnion (h.tested G) := by
    intro v hv
    obtain ⟨⟨i,t⟩,hp,hv⟩ := mem_biUnion.mp hv
    cases t with
    | none => exact mem_union_left _ (mem_biUnion.mpr ⟨i,parent _ hp,hv⟩)
    | some t =>
      exact mem_union_right _ (mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨hp,by simp⟩,hv⟩)
  have hdir : (r.found.biUnion direct).card ≤ q * W := by
    unfold W
    rw [mul_sum]
    refine card_biUnion_le.trans (sum_le_sum fun i _ => ?_)
    exact (card_le_card inter_subset_right).trans (direct_card G _ hd)
  have hinc : (T.biUnion (h.tested G)).card ≤ q * W := by
    have hs : ∑ p ∈ T, h.threshold G p ≤ W :=
      (sum_le_sum_of_subset (filter_subset _ _)).trans hr.success_threshold
    refine le_trans ?_ (Nat.mul_le_mul_left q hs)
    rw [mul_sum]
    refine card_biUnion_le.trans (sum_le_sum fun p hp => ?_)
    have hi := (hr.included _).2 (parent p (mem_filter.mp hp).1)
    exact h.incidence_test_size G p (mem_filter.mp hp).2 hq hξ (hY _ hi) (hbd _ hi)
  refine (card_le_card hcover).trans ((card_union_le _ _).trans ?_)
  rw [mul_assoc, two_mul]
  exact Nat.add_le_add hdir hinc

end GraphTests

end

end Endpoint.Explore
