import Endpoint.ExploreTreeGeometry
import Endpoint.ExploreTreeSearch

/-! # Geometry of the final search log

Only closure of the processed tests is needed. The estimate counts individual
users in the unseen blocks and allows many hits within one block.
-/

namespace Endpoint.Explore

open Finset Geometry

noncomputable section

variable {V A T : Type*} [DecidableEq V] [DecidableEq A] [DecidableEq T]

/-- Every hit in an undiscovered atom is eligible and charged in full. -/
def Search.Tests (M : Search A T) (D : Finset A) (u : A → Finset V)
    (p : A × T) (P : Finset V) : Prop :=
  ∀ i ∈ D, (P ∩ u i).Nonempty → i ∈ M.eligible p ∧ (P ∩ u i).card ≤ M.hit p i

variable {M : Search A T} {D : Finset A} {r : Log A T} {root i : A}
  {u : A → Finset V} {t : T} {P : Finset V}

/-- Once the process has stopped, residual users count strictly below the
threshold of every test at a discovered atom. -/
theorem Search.Reached.remaining (h : M.Reached D root r) (hd : Search.Done r)
    (hi : i ∈ r.found) (ht : M.Tests (D \ r.found) u (i,t) P) :
    (P ∩ (D \ r.found).biUnion u).card < M.threshold (i,t) := by
  have hp : (i,t) ∈ r.seen := by
    by_contra hnot
    exact hd (i,t) ⟨hi, hnot⟩
  have hsub : P ∩ (D \ r.found).biUnion u ⊆
      (M.fresh D r (i,t)).biUnion fun a => P ∩ u a := by
    intro v hv
    obtain ⟨hvP,hvu⟩ := mem_inter.mp hv
    obtain ⟨a,ha,hva⟩ := mem_biUnion.mp hvu
    have hv' := mem_inter.mpr ⟨hvP,hva⟩
    have he := (ht a ha ⟨v,hv'⟩).1
    obtain ⟨haD,han⟩ := mem_sdiff.mp ha
    exact mem_biUnion.mpr ⟨a, mem_sdiff.mpr ⟨mem_inter.mpr ⟨he,haD⟩,han⟩,hv'⟩
  refine lt_of_le_of_lt ((card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum ?_)))
    (h.closed M _ hp)
  intro a ha
  obtain ⟨ham,han⟩ := mem_sdiff.mp ha
  have ha' := mem_sdiff.mpr ⟨(mem_inter.mp ham).2,han⟩
  rcases (P ∩ u a).eq_empty_or_nonempty with he | hn
  · simp [he]
  exact (ht a ha' hn).2

theorem Search.Reached.remaining_empty (h : M.Reached D root r) (hd : Search.Done r)
    (hi : i ∈ r.found) (ht : M.Tests (D \ r.found) u (i,t) P)
    (hone : M.threshold (i,t) = 1) :
    Disjoint P ((D \ r.found).biUnion u) := by
  have hs := h.remaining hd hi ht
  rw [hone] at hs
  exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (Nat.lt_one_iff.mp hs))

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {q ℓ₀ : ℕ} {b Q ξ : ℝ}

/-- The sharper large-test bound also covers weighted prices. -/
theorem large_test_charge (Y P : Finset V) (ξ : ℝ)
    (hbd : edges G Y Yᶜ ≤ b * (q : ℝ)^2) (hP : P ⊆ Yᶜ) :
    ((P.filter fun v => ξ*q < degreeIn G Y v).card : ℝ) * (ξ*q) ≤ b*q*q := by
  let L := P.filter fun v => ξ*q < degreeIn G Y v
  have h (v : V) (hv : v ∈ L) : ξ*q ≤ degreeIn G Y v := (mem_filter.mp hv).2.le
  have he := (sum_le_sum h).trans ((edges_mono_left G (filter_subset _ _) Y).trans
    (test_boundary G Y P hP hbd))
  rw [sum_const, nsmul_eq_mul, sq, ← mul_assoc b] at he
  exact he

/-- The final residual core at one discovered superblock, derived directly
from the large test and the finite family of bin tests. -/
theorem Search.Reached.remaining_incidence (h : M.Reached D root r) (hd : Search.Done r)
    (hi : i ∈ r.found) (Y P : Finset V) (u : A → Finset V)
    (hq : 0 < q) (hQ : 0 ≤ Q) (hξ : ξ ≤ (1/2:ℝ)^ℓ₀)
    (hbd : edges G Y Yᶜ ≤ b * (q : ℝ)^2)
    (hP : P ⊆ Yᶜ) (hE : (D \ r.found).biUnion u ⊆ P)
    (large : T) (hl : M.Tests (D \ r.found) u (i,large)
      (P.filter fun v => ξ*q < degreeIn G Y v)) (hone : M.threshold (i,large) = 1)
    (hbin : ∀ ℓ ∈ Ico ℓ₀ q, ∃ t : T,
      M.Tests (D \ r.found) u (i,t) (incidenceBin G Y P q ξ ℓ) ∧
      M.threshold (i,t) = ⌈Q*((incidenceBin G Y P q ξ ℓ).card/(q : ℝ) + ℓ + 1)⌉₊)
    (hcut : Q * (2*b + (1/2:ℝ)^ℓ₀ * (2*ℓ₀ + 4)) ≤ 0.01) :
    edges G ((D \ r.found).biUnion u) Y ≤ 0.01*q := by
  refine residual_incidence G Y P _ hq hQ hξ hbd hP hE ?_ ?_ hcut
  · intro v hv
    exact le_of_not_gt fun hgt => disjoint_left.mp (h.remaining_empty hd hi hl hone)
      (mem_filter.mpr ⟨hE hv,hgt⟩) hv
  · intro ℓ hℓ
    obtain ⟨t,ht,he⟩ := hbin ℓ hℓ
    rw [← he]
    exact h.remaining hd hi ht

end

end Endpoint.Explore
