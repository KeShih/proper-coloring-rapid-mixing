import Endpoint.LinkSwaps

/-! # Counting donors across nonedges

For every missing edge ending at a usable row, all but half the possible
donors admit the displaced color. Each of the two lists excludes at most
one usable donor per forbidden color. The exceptional rows appear additively
in the bound, so no lower bound on the number of singletons is assumed.
-/

open Finset ColoringFiveQuarters
open scoped Classical

namespace Endpoint.Link

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

noncomputable section

variable (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)

def banned (x : V → C) (v : V) : Finset V :=
  univ.filter fun z => usable L x z ∧ x z ∉ L v

omit [DecidableEq V] in
theorem banned_bound (x : V → C) (P : Finset C) (hP : ∀ u, x u ∈ P) (v : V) :
    (banned L x v).card ≤ (P \ L v).card := by
  apply card_le_card_of_injOn x
  · exact fun z hz => mem_sdiff.mpr ⟨hP z, (mem_filter.mp hz).2.2⟩
  · exact fun a ha b _ he => ((mem_filter.mp ha).2.1.1 b he.symm).symm

/-- Usable endpoints have enough donors up to an additive loss for the
exceptional rows. This bound only uses the row and column counts. -/
theorem donors_lower (P : Finset C) (hrow : ∀ v, 8 * (P \ L v).card ≤ Fintype.card V)
    (x : V → C) (hP : ∀ u, x u ∈ P) (v w : V) (hw : usable L x w) :
    Fintype.card V ≤ 4 * (donors L x v w).card + 4 * (exceptional L x).card := by
  let A := donors L x v w
  let B := exceptional L x
  let D := univ.filter fun u => x w ∉ L u
  have hcover : univ ⊆ A ∪ B ∪ D ∪ banned L x v ∪ banned L x w := by
    intro z _
    simp only [A, B, D, donors, exceptional, banned, mem_union, mem_filter, mem_univ, true_and]
    tauto
  have hle := card_le_card hcover
  rw [card_univ] at hle
  have hsum : Fintype.card V ≤ A.card + B.card + D.card +
      (banned L x v).card + (banned L x w).card := by
    have := card_union_le A B
    have := card_union_le (A ∪ B) D
    have := card_union_le (A ∪ B ∪ D) (banned L x v)
    have := card_union_le (A ∪ B ∪ D ∪ banned L x v) (banned L x w)
    omega
  have hD : 2 * D.card < Fintype.card V := hw.2
  have hv := banned_bound L x P hP v
  have hw' := banned_bound L x P hP w
  have := hrow v
  have := hrow w
  change Fintype.card V ≤ 4 * A.card + 4 * B.card
  omega

private theorem endpoint_sum (x : V → C) (v : V) :
    ∑ z, (endpoints G L x v z).card =
      ∑ w ∈ missing G v, if usable L x w then (donors L x v w).card else 0 := by
  unfold endpoints
  simp only [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  by_cases h : usable L x w <;> simp [h]

/-- A per-row lower bound with all exceptional endpoints included. -/
theorem missing_row (P : Finset C) (hrow : ∀ v, 8 * (P \ L v).card ≤ Fintype.card V)
    (x : V → C) (hP : ∀ u, x u ∈ P) (v : V) :
    (missing G v).card * Fintype.card V ≤
      4 * (∑ z, (endpoints G L x v z).card) +
      5 * ((exceptional L x).card * Fintype.card V) := by
  let M := Fintype.card V
  let B := (exceptional L x).card
  let N := missing G v
  have hbad : (N.filter fun w => ¬ usable L x w).card ≤ B :=
    card_le_card fun w hw => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2⟩
  have hn : N.card ≤ M := card_le_univ _
  have hadd : N.card * (4 * B) ≤ 4 * (B * M) := by
    calc
      _ ≤ M * (4 * B) := Nat.mul_le_mul_right _ hn
      _ = _ := by ring
  have hbad' := Nat.mul_le_mul_right M hbad
  rw [endpoint_sum]
  calc
    _ = ∑ _w ∈ N, M := by simp [M, N]
    _ ≤ ∑ w ∈ N, (4 * (if usable L x w then (donors L x v w).card else 0) +
        4 * B + (if ¬ usable L x w then 1 else 0) * M) := by
      apply sum_le_sum
      intro w _
      by_cases hw : usable L x w
      · simpa [hw] using donors_lower L P hrow x hP v w hw
      · simp [hw]
    _ ≤ _ := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul,
        ← sum_mul, ← card_filter]
      change _ ≤ 4 * (∑ w ∈ N, if usable L x w then (donors L x v w).card else 0) + 5 * (B * M)
      omega

def orderedMissing : ℕ := ∑ v, (missing G v).card

/-- Combine the counting argument with the graph-theoretic bound on
exceptional rows. The constant 40 is independent of the palette size. -/
theorem missing_count (P : Finset C) (hrow : ∀ v, 8 * (P \ L v).card ≤ Fintype.card V)
    (hPL : ∀ v, L v ⊆ P)
    (hdense : ∀ v, 3 * Fintype.card V ≤ 4 * G.degree v)
    (hL : ∀ v, G.degree v ≤ (L v).card)
    (x : V → C) (hx : x ∈ Ω G L) :
    orderedMissing G * Fintype.card V ≤
      4 * (∑ v, ∑ z, (endpoints G L x v z).card) +
      40 * Fintype.card V * totalPalette G L x := by
  have hp : ∀ u, x u ∈ P := fun u => hPL u (((mem_Ω_iff G L x).mp hx).1 u)
  have hs := sum_le_sum (s := univ) (fun v _ => missing_row G L P hrow x hp v)
  rw [← sum_mul, sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, card_univ] at hs
  apply hs.trans
  apply Nat.add_le_add_left
  calc
    _ ≤ Fintype.card V * (5 * (8 * totalPalette G L x)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (exceptional_bound G L x hdense hL))
    _ = _ := by ring

end

end Endpoint.Link
