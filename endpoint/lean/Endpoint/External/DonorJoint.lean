import Endpoint.External.DonorTests

/-! # Joint success of the donor tests and the conditional marginals

All four tests hold for at least `M₀ / 8` donor pairs. Conditional on the
tests, each designated donor has point probabilities at most `16 / q` and the
probability that a fixed colour is in the pair is at most `32 / q`.
-/

open Finset ColoringFiveQuarters

namespace Endpoint.External.Donor

variable {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W} [DecidableRel G.Adj]

private lemma test1_le_good_add (q a b : ℕ) (Y : Finset W) (z : W → ℕ) (F Hp : Finset W) (T : ℕ) :
    ((donorPairs q a b).filter (Test1 Y z)).card ≤
      (goodPairs G q a b Y z F Hp T).card
        + ((donorPairs q a b).filter fun e' => ¬ Test2 G Y z a b e').card
        + ((donorPairs q a b).filter fun e => ¬ Test3 G Y z F e).card
        + ((donorPairs q a b).filter fun e => ¬ Test4 G Y z Hp T q e).card := by
  calc ((donorPairs q a b).filter (Test1 Y z)).card
      ≤ ((goodPairs G q a b Y z F Hp T
          ∪ (donorPairs q a b).filter fun e' => ¬ Test2 G Y z a b e')
          ∪ ((donorPairs q a b).filter fun e => ¬ Test3 G Y z F e)
          ∪ ((donorPairs q a b).filter fun e => ¬ Test4 G Y z Hp T q e)).card := by
        apply card_le_card
        intro x hx
        rw [mem_filter] at hx
        simp only [goodPairs, mem_union, mem_filter]
        by_cases h2 : Test2 G Y z a b x
        · by_cases h3 : Test3 G Y z F x
          · by_cases h4 : Test4 G Y z Hp T q x
            · exact Or.inl (Or.inl (Or.inl ⟨hx.1, hx.2, h2, h3, h4⟩))
            · exact Or.inr ⟨hx.1, h4⟩
          · exact Or.inl (Or.inr ⟨hx.1, h3⟩)
        · exact Or.inl (Or.inl (Or.inr ⟨hx.1, h2⟩))
    _ ≤ _ := by
        refine (card_union_le _ _).trans ?_
        refine Nat.add_le_add_right ((card_union_le _ _).trans ?_) _
        exact Nat.add_le_add_right (card_union_le _ _) _

/-- The four tests hold jointly with probability at least `1/8`. The exterior
degree bound is `η q` with `η = 10⁻⁵`, and the incidences to `F` are at most
`q / 50` (`(0.01 + 127 η) q`). -/
theorem joint_eighth {q a b : ℕ} (hab : a ≠ b) (ha : a < q) (hb : b < q) (hq : 10000 ≤ q)
    {Y : Finset W} (hY : 1000 * Y.card ≤ 1001 * q) {z : W → ℕ}
    (hk : (Y.filter fun u => z u = a ∨ z u = b).card ≤ 127)
    {e : ℕ} (he : ∀ u ∈ Y, ((G.neighborFinset u).filter fun w => w ∉ Y).card ≤ e)
    (he' : 100000 * e ≤ q) {F : Finset W} {I : ℕ}
    (hI : (Y.filter fun u => ∃ w ∈ F, G.Adj u w).card ≤ I) (hI' : 50 * I ≤ q)
    {Hp : Finset W} {T : ℕ} (hT : ∑ u ∈ Y, (G.neighborFinset u ∩ Hp).card ≤ T) :
    (donorPairs q a b).card ≤ 8 * (goodPairs G q a b Y z F Hp T).card := by
  have h1 := test1_count (W := W) hab ha hb hq hY z
  have h2 := test2_fail (G := G) (q := q) hab ha hb hk he
  have h3 := test3_fail (G := G) (q := q) (a := a) (b := b) (z := z) hab ha hb hI
  have h4 := test4_fail (G := G) (a := a) (b := b) (z := z) hab ha hb hT
  have hsum := test1_le_good_add (G := G) q a b Y z F Hp T
  have hM := donorPairs_card hab ha hb
  set M := (donorPairs q a b).card
  set A := ((donorPairs q a b).filter (Test1 Y z)).card
  set g := (goodPairs G q a b Y z F Hp T).card
  set f2 := ((donorPairs q a b).filter fun e' => ¬ Test2 G Y z a b e').card
  set f3 := ((donorPairs q a b).filter fun e => ¬ Test3 G Y z F e).card
  set f4 := ((donorPairs q a b).filter fun e => ¬ Test4 G Y z Hp T q e).card
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 3 := ⟨q - 3, by omega⟩
  have e1 : r + 3 - 2 = r + 1 := by omega
  have e2 : r + 3 - 3 = r := by omega
  rw [e1, e2] at hM
  rw [e2] at h2 h3 h4
  have p1 : 100000 * e * r ≤ (r + 3) * r := Nat.mul_le_mul_right r he'
  have p2 : 50 * I * r ≤ (r + 3) * r := Nat.mul_le_mul_right r hI'
  have p3 : 9997 * r ≤ r * r := Nat.mul_le_mul_right r (by omega)
  nlinarith

private lemma marginal_of_count {q a b : ℕ} (hab : a ≠ b) (ha : a < q) (hb : b < q) (hq : 4 ≤ q)
    {S : Finset (ℕ × ℕ)} (hgood : (donorPairs q a b).card ≤ 8 * S.card) {k : ℕ}
    (hk : k ≤ q - 3) : q * k ≤ 16 * S.card := by
  have hM := donorPairs_card hab ha hb
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 4 := ⟨q - 4, by omega⟩
  have e1 : r + 4 - 2 = r + 2 := by omega
  have e2 : r + 4 - 3 = r + 1 := by omega
  rw [e1, e2] at hM
  rw [e2] at hk
  have := Nat.mul_le_mul_left (r + 4) hk
  nlinarith

/-- Conditional point probabilities of the first donor. -/
theorem marginal_first {q a b : ℕ} (hab : a ≠ b) (ha : a < q) (hb : b < q) (hq : 4 ≤ q)
    {S : Finset (ℕ × ℕ)} (hS : S ⊆ donorPairs q a b) (hgood : (donorPairs q a b).card ≤ 8 * S.card)
    (c : ℕ) : q * (S.filter fun e => e.1 = c).card ≤ 16 * S.card := by
  refine marginal_of_count hab ha hb hq hgood ?_
  exact (card_le_card (filter_subset_filter _ hS)).trans (first_count hab ha hb c)

/-- Conditional point probabilities of the second donor. -/
theorem marginal_second {q a b : ℕ} (hab : a ≠ b) (ha : a < q) (hb : b < q) (hq : 4 ≤ q)
    {S : Finset (ℕ × ℕ)} (hS : S ⊆ donorPairs q a b) (hgood : (donorPairs q a b).card ≤ 8 * S.card)
    (c : ℕ) : q * (S.filter fun e => e.2 = c).card ≤ 16 * S.card := by
  refine marginal_of_count hab ha hb hq hgood ?_
  exact (card_le_card (filter_subset_filter _ hS)).trans (second_count hab ha hb c)

/-- Conditional point probabilities of a designated donor. -/
theorem marginal_designated {q a b : ℕ} (hab : a ≠ b) (ha : a < q) (hb : b < q) (hq : 4 ≤ q)
    {S : Finset (ℕ × ℕ)} (hS : S ⊆ donorPairs q a b) (hgood : (donorPairs q a b).card ≤ 8 * S.card)
    (c₀ c : ℕ) : q * (S.filter fun e => designated a e c₀ = c).card ≤ 16 * S.card := by
  by_cases h : c₀ = a
  · simpa [designated, h] using marginal_first hab ha hb hq hS hgood c
  · simpa [designated, h] using marginal_second hab ha hb hq hS hgood c

/-- A fixed colour is in the conditional pair with probability at most `32 / q`. -/
theorem marginal_either {q a b : ℕ} (hab : a ≠ b) (ha : a < q) (hb : b < q) (hq : 4 ≤ q)
    {S : Finset (ℕ × ℕ)} (hS : S ⊆ donorPairs q a b) (hgood : (donorPairs q a b).card ≤ 8 * S.card)
    (c : ℕ) : q * (S.filter fun e => e.1 = c ∨ e.2 = c).card ≤ 32 * S.card := by
  have h1 := marginal_first hab ha hb hq hS hgood c
  have h2 := marginal_second hab ha hb hq hS hgood c
  have hu : (S.filter fun e => e.1 = c ∨ e.2 = c).card ≤
      (S.filter fun e => e.1 = c).card + (S.filter fun e => e.2 = c).card := by
    rw [filter_or]
    exact card_union_le _ _
  calc q * (S.filter fun e => e.1 = c ∨ e.2 = c).card
      ≤ q * ((S.filter fun e => e.1 = c).card + (S.filter fun e => e.2 = c).card) :=
        Nat.mul_le_mul_left q hu
    _ ≤ 32 * S.card := by rw [Nat.mul_add]; omega

/-- The replacement is an involution of the colours when the four names are distinct. -/
theorem donorSwap_involutive {a b : ℕ} {e : ℕ × ℕ} (hab : a ≠ b) (h1 : e.1 ≠ a) (h2 : e.1 ≠ b)
    (h3 : e.2 ≠ a) (h4 : e.2 ≠ b) (h5 : e.1 ≠ e.2) (c : ℕ) :
    donorSwap a b e (donorSwap a b e c) = c := by
  obtain ⟨x, y⟩ := e
  simp only at h1 h2 h3 h4 h5
  simp only [donorSwap, Equiv.swap_apply_def]
  split_ifs <;> omega

/-- The replacement sends a user of the pair to its designated donor. -/
theorem donorSwap_user {a b : ℕ} {e : ℕ × ℕ} (hab : a ≠ b) (h1 : e.1 ≠ a) (h2 : e.1 ≠ b)
    (h3 : e.2 ≠ a) (h4 : e.2 ≠ b) (h5 : e.1 ≠ e.2) {c : ℕ} (hc : c = a ∨ c = b) :
    donorSwap a b e c = designated a e c := by
  obtain ⟨x, y⟩ := e
  simp only at h1 h2 h3 h4 h5
  simp only [donorSwap, designated, Equiv.swap_apply_def]
  split_ifs <;> omega

/-- The replacement sends the donors to the pair. -/
theorem donorSwap_donor {a b : ℕ} {e : ℕ × ℕ} (hab : a ≠ b) (h1 : e.1 ≠ a) (h2 : e.1 ≠ b)
    (h3 : e.2 ≠ a) (h4 : e.2 ≠ b) (h5 : e.1 ≠ e.2) {c : ℕ} (hc : c = e.1 ∨ c = e.2) :
    donorSwap a b e c = a ∨ donorSwap a b e c = b := by
  obtain ⟨x, y⟩ := e
  simp only at h1 h2 h3 h4 h5 hc
  simp only [donorSwap, Equiv.swap_apply_def]
  split_ifs <;> omega

/-- The replacement fixes all other colours. -/
theorem donorSwap_other {a b : ℕ} {e : ℕ × ℕ} {c : ℕ} (ha : c ≠ a) (hb : c ≠ b)
    (h1 : c ≠ e.1) (h2 : c ≠ e.2) : donorSwap a b e c = c := by
  simp only [donorSwap]
  rw [Equiv.swap_apply_of_ne_of_ne hb h2, Equiv.swap_apply_of_ne_of_ne ha h1]

end Endpoint.External.Donor
