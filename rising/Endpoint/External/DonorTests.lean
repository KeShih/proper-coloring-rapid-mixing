import Endpoint.External.DonorDefs

/-! # The four donor tests, one at a time

Counting over the `M₀ = (q-2)(q-3)` ordered donor pairs. Test 1 holds for at
least `22%` of the pairs, since at most `|Y| / 2` colours occur twice on `Y`.
Tests 2 and 3 fail for at most `(q-3)` pairs per offending incidence, and
test 4 fails for at most `q (q-3) / 64` pairs by Markov's inequality.
-/

open Finset ColoringFiveQuarters

namespace Endpoint.External.Donor

variable {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W} [DecidableRel G.Adj]

private lemma filter_ne_eq_offDiag (s : Finset ℕ) :
    ((s ×ˢ s).filter fun e : ℕ × ℕ => e.1 ≠ e.2) = s.offDiag := by
  ext x; simp [mem_offDiag, and_assoc]

private lemma card_filter_ne (s : Finset ℕ) :
    ((s ×ˢ s).filter fun e : ℕ × ℕ => e.1 ≠ e.2).card = s.card * (s.card - 1) := by
  rw [filter_ne_eq_offDiag, offDiag_card, Nat.mul_sub_one]

private lemma card_sdiff_pair {q a b : ℕ} (hab : a ≠ b) (ha : a < q) (hb : b < q) :
    (range q \ {a, b}).card = q - 2 := by
  have hsub : ({a, b} : Finset ℕ) ⊆ range q := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> simpa
  rw [card_sdiff_of_subset hsub, card_range, card_pair hab]

theorem donorPairs_card {q a b : ℕ} (hab : a ≠ b) (ha : a < q) (hb : b < q) :
    (donorPairs q a b).card = (q - 2) * (q - 3) := by
  unfold donorPairs
  rw [card_filter_ne, card_sdiff_pair hab ha hb, show q - 2 - 1 = q - 3 by omega]

/-- Pairs with a prescribed first entry. -/
theorem first_count {q a b : ℕ} (hab : a ≠ b) (ha : a < q) (hb : b < q) (c : ℕ) :
    ((donorPairs q a b).filter fun e => e.1 = c).card ≤ q - 3 := by
  by_cases hc : c ∈ range q \ {a, b}
  · have hsub : ((donorPairs q a b).filter fun e => e.1 = c) ⊆
        ({c} : Finset ℕ) ×ˢ ((range q \ {a, b}).erase c) := by
      intro x hx
      simp only [donorPairs, mem_filter, mem_product] at hx
      obtain ⟨⟨⟨_, h2⟩, hne⟩, h1⟩ := hx
      simp only [mem_product, mem_singleton, mem_erase]
      exact ⟨h1, h1 ▸ hne.symm, h2⟩
    refine (card_le_card hsub).trans ?_
    rw [card_product, card_singleton, card_erase_of_mem hc, card_sdiff_pair hab ha hb]
    omega
  · have : ((donorPairs q a b).filter fun e => e.1 = c) = ∅ := by
      refine filter_eq_empty_iff.2 fun x hx h1 => hc ?_
      simp only [donorPairs, mem_filter, mem_product] at hx
      exact h1 ▸ hx.1.1
    rw [this, card_empty]; exact Nat.zero_le _

/-- Pairs with a prescribed second entry. -/
theorem second_count {q a b : ℕ} (hab : a ≠ b) (ha : a < q) (hb : b < q) (c : ℕ) :
    ((donorPairs q a b).filter fun e => e.2 = c).card ≤ q - 3 := by
  by_cases hc : c ∈ range q \ {a, b}
  · have hsub : ((donorPairs q a b).filter fun e => e.2 = c) ⊆
        ((range q \ {a, b}).erase c) ×ˢ ({c} : Finset ℕ) := by
      intro x hx
      simp only [donorPairs, mem_filter, mem_product] at hx
      obtain ⟨⟨⟨h1, _⟩, hne⟩, h2⟩ := hx
      simp only [mem_product, mem_singleton, mem_erase]
      exact ⟨⟨h2 ▸ hne, h1⟩, h2⟩
    refine (card_le_card hsub).trans ?_
    rw [card_product, card_singleton, card_erase_of_mem hc, card_sdiff_pair hab ha hb]
    omega
  · have : ((donorPairs q a b).filter fun e => e.2 = c) = ∅ := by
      refine filter_eq_empty_iff.2 fun x hx h1 => hc ?_
      simp only [donorPairs, mem_filter, mem_product] at hx
      exact h1 ▸ hx.1.2
    rw [this, card_empty]; exact Nat.zero_le _

omit [Fintype W] [DecidableEq W] in
/-- Test 1 has probability at least `0.22`. -/
theorem test1_count {q a b : ℕ} (hab : a ≠ b) (ha : a < q) (hb : b < q) (hq : 10000 ≤ q)
    {Y : Finset W} (hY : 1000 * Y.card ≤ 1001 * q) (z : W → ℕ) :
    22 * (donorPairs q a b).card ≤ 100 * ((donorPairs q a b).filter (Test1 Y z)).card := by
  set S := range q \ {a, b} with hS
  have hSc : S.card = q - 2 := card_sdiff_pair hab ha hb
  set T := S.filter (fun c => (Y.filter fun v => z v = c).card ≤ 1) with hT
  set D := S.filter (fun c => ¬ (Y.filter fun v => z v = c).card ≤ 1) with hD
  have hTD : T.card + D.card = S.card := card_filter_add_card_filter_not _
  have hDY : 2 * D.card ≤ Y.card := by
    have h1 : D.card • 2 ≤ ∑ c ∈ D, (Y.filter fun v => z v = c).card := by
      refine card_nsmul_le_sum _ _ _ fun c hc => ?_
      have := (mem_filter.1 hc).2
      omega
    rw [sum_card_fiberwise_eq_card_filter, smul_eq_mul] at h1
    rw [mul_comm]
    exact h1.trans (card_filter_le _ _)
  have hsub : T.offDiag ⊆ (donorPairs q a b).filter (Test1 Y z) := by
    intro x hx
    rw [mem_offDiag] at hx
    obtain ⟨h1, h2, hne⟩ := hx
    have h1' := mem_filter.1 h1
    have h2' := mem_filter.1 h2
    simp only [donorPairs, mem_filter, mem_product, Test1]
    exact ⟨⟨⟨h1'.1, h2'.1⟩, hne⟩, h1'.2, h2'.2⟩
  have hcard := card_le_card hsub
  rw [offDiag_card, ← Nat.mul_sub_one] at hcard
  rw [donorPairs_card hab ha hb]
  set m := T.card
  have hm1 : 49 * q ≤ 100 * m := by omega
  have hm2 : 48 * q ≤ 100 * (m - 1) := by omega
  have hprod : (49 * q) * (48 * q) ≤ (100 * m) * (100 * (m - 1)) := Nat.mul_le_mul hm1 hm2
  have hqq : (q - 2) * (q - 3) ≤ q * q := Nat.mul_le_mul (by omega) (by omega)
  have hmm : m * (m - 1) ≤ ((donorPairs q a b).filter (Test1 Y z)).card := hcard
  generalize ((donorPairs q a b).filter (Test1 Y z)).card = N at *
  generalize hM : m * (m - 1) = M at *
  have hprod' : 2352 * (q * q) ≤ 10000 * M := by
    rw [← hM]; nlinarith [hprod]
  generalize q * q = Q at *
  generalize (q - 2) * (q - 3) = R at *
  omega

/-- Test 2 fails for at most `k e (q - 3)` pairs, with `k` users of the pair on
`Y` and at most `e` exterior neighbours per site. -/
theorem test2_fail {q a b : ℕ} (hab : a ≠ b) (ha : a < q) (hb : b < q) {Y : Finset W}
    {z : W → ℕ} {k e : ℕ} (hk : (Y.filter fun u => z u = a ∨ z u = b).card ≤ k)
    (he : ∀ u ∈ Y, ((G.neighborFinset u).filter fun w => w ∉ Y).card ≤ e) :
    ((donorPairs q a b).filter fun e' => ¬ Test2 G Y z a b e').card ≤ k * e * (q - 3) := by
  have hsub : ((donorPairs q a b).filter fun e' => ¬ Test2 G Y z a b e') ⊆
      (Y.filter fun u => z u = a ∨ z u = b).biUnion (fun u =>
        ((G.neighborFinset u).filter fun w => w ∉ Y).biUnion
          (fun w => (donorPairs q a b).filter (fun e' => designated a e' (z u) = z w))) := by
    intro e' he'
    rw [mem_filter] at he'
    obtain ⟨hP, hn⟩ := he'
    unfold Test2 at hn
    push Not at hn
    obtain ⟨u, hu, hab', w, hw, hadj, hzw⟩ := hn
    simp only [mem_biUnion, mem_filter]
    exact ⟨u, ⟨hu, hab'⟩, w, ⟨(G.mem_neighborFinset u w).2 hadj, hw⟩, hP, hzw.symm⟩
  have hcount : ∀ u w,
      ((donorPairs q a b).filter (fun e' => designated a e' (z u) = z w)).card ≤ q - 3 := by
    intro u w
    unfold designated
    by_cases h : z u = a
    · simp only [h, if_true]; exact first_count hab ha hb _
    · simp only [h, if_false]; exact second_count hab ha hb _
  refine (card_le_card hsub).trans ?_
  refine (card_biUnion_le_card_mul _ _ (e * (q - 3)) fun u hu => ?_).trans ?_
  · refine (card_biUnion_le_card_mul _ _ (q - 3) fun w _ => hcount u w).trans ?_
    exact Nat.mul_le_mul_right _ (he u (mem_filter.1 hu).1)
  · rw [mul_assoc]; exact Nat.mul_le_mul_right _ hk

/-- Test 3 fails for at most `2 I (q - 3)` pairs, with `I` rows of `Y` adjacent to `F`. -/
theorem test3_fail {q a b : ℕ} (hab : a ≠ b) (ha : a < q) (hb : b < q) {Y : Finset W}
    {z : W → ℕ} {F : Finset W} {I : ℕ}
    (hI : (Y.filter fun u => ∃ w ∈ F, G.Adj u w).card ≤ I) :
    ((donorPairs q a b).filter fun e => ¬ Test3 G Y z F e).card ≤ 2 * I * (q - 3) := by
  have hsub : ((donorPairs q a b).filter fun e => ¬ Test3 G Y z F e) ⊆
      (Y.filter fun u => ∃ w ∈ F, G.Adj u w).biUnion (fun u =>
        ((donorPairs q a b).filter fun e => e.1 = z u) ∪
          ((donorPairs q a b).filter fun e => e.2 = z u)) := by
    intro e' he'
    rw [mem_filter] at he'
    obtain ⟨hP, hn⟩ := he'
    unfold Test3 at hn
    push Not at hn
    obtain ⟨u, hu, hor, w, hw, hadj⟩ := hn
    simp only [mem_biUnion, mem_filter, mem_union]
    refine ⟨u, ⟨hu, w, hw, hadj⟩, ?_⟩
    rcases hor with h | h
    · exact Or.inl ⟨hP, h.symm⟩
    · exact Or.inr ⟨hP, h.symm⟩
  refine (card_le_card hsub).trans ?_
  refine (card_biUnion_le_card_mul _ _ (2 * (q - 3)) fun u _ => ?_).trans ?_
  · refine (card_union_le _ _).trans ?_
    have h1 := first_count hab ha hb (z u)
    have h2 := second_count hab ha hb (z u)
    omega
  · rw [mul_comm 2 I, mul_assoc]
    exact Nat.mul_le_mul_right _ hI

/-- Test 4 fails for at most `q (q - 3) / 64` pairs (Markov), when the
incidences from `Hp` to `Y` number at most `T`. -/
theorem test4_fail {q a b : ℕ} (hab : a ≠ b) (ha : a < q) (hb : b < q) {Y : Finset W}
    {z : W → ℕ} {Hp : Finset W} {T : ℕ} (hT : ∑ u ∈ Y, (G.neighborFinset u ∩ Hp).card ≤ T) :
    64 * ((donorPairs q a b).filter fun e => ¬ Test4 G Y z Hp T q e).card ≤ q * (q - 3) := by
  have hpair : ∀ u, ((donorPairs q a b).filter fun e => z u = e.1 ∨ z u = e.2).card
      ≤ 2 * (q - 3) := by
    intro u
    rw [filter_or]
    refine (card_union_le _ _).trans ?_
    have h1 := first_count hab ha hb (z u)
    have h2 := second_count hab ha hb (z u)
    have e1 : ((donorPairs q a b).filter fun e => z u = e.1) =
        ((donorPairs q a b).filter fun e => e.1 = z u) := filter_congr fun _ _ => eq_comm
    have e2 : ((donorPairs q a b).filter fun e => z u = e.2) =
        ((donorPairs q a b).filter fun e => e.2 = z u) := filter_congr fun _ _ => eq_comm
    rw [e1, e2]
    omega
  have hsum : ∑ e ∈ donorPairs q a b, incidences G Y z Hp e ≤ 2 * (q - 3) * T := by
    unfold incidences
    simp_rw [sum_filter]
    rw [sum_comm]
    calc ∑ u ∈ Y, ∑ e ∈ donorPairs q a b,
          (if z u = e.1 ∨ z u = e.2 then (G.neighborFinset u ∩ Hp).card else 0)
        = ∑ u ∈ Y, ((donorPairs q a b).filter fun e => z u = e.1 ∨ z u = e.2).card *
            (G.neighborFinset u ∩ Hp).card := by
          refine sum_congr rfl fun u _ => ?_
          rw [← sum_filter, sum_const, smul_eq_mul]
      _ ≤ ∑ u ∈ Y, 2 * (q - 3) * (G.neighborFinset u ∩ Hp).card :=
          sum_le_sum fun u _ => Nat.mul_le_mul_right _ (hpair u)
      _ = 2 * (q - 3) * ∑ u ∈ Y, (G.neighborFinset u ∩ Hp).card := by rw [mul_sum]
      _ ≤ 2 * (q - 3) * T := Nat.mul_le_mul_left _ hT
  set B := (donorPairs q a b).filter fun e => ¬ Test4 G Y z Hp T q e with hBdef
  have hB : B.card * (128 * T + 1) ≤ q * (2 * (q - 3) * T) := by
    calc B.card * (128 * T + 1) = ∑ e ∈ B, (128 * T + 1) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ e ∈ B, q * incidences G Y z Hp e := sum_le_sum fun e he => by
          have := (mem_filter.1 he).2; unfold Test4 at this; omega
      _ = q * ∑ e ∈ B, incidences G Y z Hp e := by rw [mul_sum]
      _ ≤ q * ∑ e ∈ donorPairs q a b, incidences G Y z Hp e :=
          Nat.mul_le_mul_left _ (sum_le_sum_of_subset (filter_subset _ _))
      _ ≤ q * (2 * (q - 3) * T) := Nat.mul_le_mul_left _ hsum
  rcases Nat.eq_zero_or_pos T with h0 | hpos
  · rw [h0] at hB
    simp at hB
    rw [hB]; simp
  · have : (64 * B.card) * (2 * T) ≤ (q * (q - 3)) * (2 * T) := by
      have h' : (64 * B.card) * (2 * T) = B.card * (128 * T) := by ring
      have h'' : (q * (q - 3)) * (2 * T) = q * (2 * (q - 3) * T) := by ring
      rw [h', h'']
      exact le_trans (Nat.mul_le_mul_left _ (by omega)) hB
    exact Nat.le_of_mul_le_mul_right this (by omega)

end Endpoint.External.Donor
