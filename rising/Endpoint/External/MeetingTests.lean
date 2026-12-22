import Endpoint.External.ReconstructionInverse

/-! # The donor tests give the replacement conditions

A donor pair that passes the four tests of `Donor.goodPairs` (with the set
`F` of Test 3 taken to be the exterior sites still using the pair that are not
on an earlier island) satisfies the conditions of `DonateHyp` that concern a
single island: the donors are distinct and off the pair, the designated donor
avoids the exterior neighbours of every user (Test 2), and a donor position
has no neighbour using the pair outside the earlier islands (Test 3).
Together with properness of `z₁`, the list conditions, the moves of `H₁` and
the two forbidden events between islands, this gives `DonateHyp`
(`donateHyp_of_good`). Test 1 bounds the visible users at the meeting point
(`meeting_users_card_of_good`).
-/

open Finset ColoringFiveQuarters Endpoint.External.Donor

namespace Endpoint.External.Route

variable {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W} [DecidableRel G.Adj]

/-- The sites outside `Y i` and outside the earlier islands that use the pair in `z₁`. -/
def exposed {m : ℕ} (Y : Fin m → Finset W) (a b : ℕ) (z₁ : W → ℕ) (i : Fin m) : Finset W :=
  univ.filter fun w => w ∉ Y i ∧ (z₁ w = a ∨ z₁ w = b) ∧ ∀ j : Fin m, j < i → w ∉ Y j

/-- Pairs passing the four tests are distinct donors off the pair. -/
theorem good_distinct {q a b : ℕ} {Y : Finset W} {z : W → ℕ} {F Hp : Finset W} {T : ℕ}
    {e : ℕ × ℕ} (he : e ∈ goodPairs G q a b Y z F Hp T) :
    e.1 ≠ e.2 ∧ e.1 ≠ a ∧ e.1 ≠ b ∧ e.2 ≠ a ∧ e.2 ≠ b := by
  have h1 := (mem_filter.mp he).1
  simp only [donorPairs, mem_filter, mem_product, mem_sdiff, mem_range, mem_insert,
    mem_singleton, not_or] at h1
  obtain ⟨⟨⟨_, h1a, h1b⟩, ⟨_, h2a, h2b⟩⟩, hne⟩ := h1
  exact ⟨hne, h1a, h1b, h2a, h2b⟩

/-- The four tests at every island, with the conditions between islands and on
`H₁`, give the replacement conditions. -/
theorem donateHyp_of_good {L : W → Finset ℕ} {m q : ℕ} {a b : ℕ} {Y : Fin m → Finset W}
    {pair : Fin m → ℕ × ℕ} {z z₁ : W → ℕ} {Hp : Finset W} {T : ℕ}
    (disjoint : ∀ i j, i ≠ j → Disjoint (Y i) (Y j)) (ne : a ≠ b)
    (good : ∀ i, pair i ∈ goodPairs G q a b (Y i) z (exposed Y a b z₁ i) Hp T)
    (proper : z₁ ∈ Ω G L) (same : ∀ i, ∀ v ∈ Y i, z₁ v = z v)
    (lists : ∀ i, ∀ v ∈ Y i, donorSwap a b (pair i) (z v) ∈ L v)
    (moved : ∀ w, z₁ w ≠ z w → z₁ w ≠ a ∧ z₁ w ≠ b ∧ ∀ i, z₁ w ≠ (pair i).1 ∧ z₁ w ≠ (pair i).2)
    (event1 : ∀ i j, i ≠ j → ∀ u ∈ Y i, ∀ w ∈ Y j, G.Adj u w → (z u = a ∨ z u = b) →
      (z w = a ∨ z w = b) → designated a (pair i) (z u) ≠ designated a (pair j) (z w))
    (event2 : ∀ i j, i ≠ j → ∀ u ∈ Y i, ∀ w ∈ Y j, G.Adj u w →
      ¬ ((z u = (pair i).1 ∨ z u = (pair i).2) ∧ (z w = (pair j).1 ∨ z w = (pair j).2))) :
    DonateHyp G L a b Y pair z z₁ := by
  refine ⟨disjoint, ne, fun i => good_distinct (good i), proper, same, lists, moved,
    fun i => (mem_filter.mp (good i)).2.2.1, ?_, event1, event2⟩
  intro i u hu hz w hw hadj hpw
  by_contra hno
  simp only [not_exists, not_and] at hno
  have hexp : w ∈ exposed Y a b z₁ i := by
    simp only [exposed, mem_filter, mem_univ, true_and]
    exact ⟨hw, hpw, fun j hj => hno j hj⟩
  exact (mem_filter.mp (good i)).2.2.2.1 u hu hz w hexp hadj

/-- Test 1 at every island bounds the users of the pair at the meeting point. -/
theorem meeting_users_card_of_good {q : ℕ} {P : BlockPartition G q} {D : MeetingData P}
    {owner : W → Fin P.blocks} (h : MeetingHyp D owner) {F : Fin D.islands → Finset W}
    {Hp : Finset W} {T : ℕ}
    (good : ∀ i, D.pair i ∈ goodPairs G q D.a D.b (D.islandSet i) D.z (F i) Hp T) :
    (pairUsers D.a D.b (D.common D.commonLen)).card ≤
      (pairUsers D.a D.b D.z₁).card + 2 * D.islands := by
  exact MeetingData.meeting_users_card h (fun i => (mem_filter.mp (good i)).2.1)

end Endpoint.External.Route
