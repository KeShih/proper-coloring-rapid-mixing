import Endpoint.External.CompressionDefs

/-! # Excess legal names at donor rows (the anchor count of `eq:rare`)

Fix an anchor in every occupied class. Each of the `E` users beyond the
anchors is adjacent, together with its anchor, to almost every donor row, and
there it blocks no new name. Each heavy anchor is adjacent to many donor rows
omitting its name. Since every row has spare two, the donor rows carry at
least `0.35 |P| K` legal names beyond two in total.
-/

open Finset ColoringFiveQuarters Endpoint.Release

namespace Endpoint.External.Compression

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
  {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset C}

omit [DecidableEq V] in
/-- Every row has at least its list size minus the number of distinct listed
names among its neighbours as legal names. -/
theorem avail_add_blocked (x : V → C) (r : V) :
    (L r).card ≤ (avail G L x r).card + ((G.neighborFinset r).image x ∩ L r).card := by
  calc (L r).card ≤ (avail G L x r ∪ ((G.neighborFinset r).image x ∩ L r)).card := by
        apply card_le_card
        intro c hc
        by_cases h : ∀ u, G.Adj r u → x u ≠ c
        · exact mem_union_left _ (by unfold avail; exact mem_filter.mpr ⟨hc, h⟩)
        · simp only [not_forall, not_not] at h
          obtain ⟨u, hu, rfl⟩ := h
          exact mem_union_right _ (mem_inter.mpr
            ⟨mem_image.mpr ⟨u, (G.mem_neighborFinset r u).mpr hu, rfl⟩, hc⟩)
    _ ≤ _ := card_union_le _ _

/-- Per row and class: the anchor-based excess plus the blocked indicator is
at most the number of neighbours in the class. -/
private lemma row_color (x : V → C) (r a : V) (c : C) (ha : x a = c) (H : Finset C) :
    (∑ u ∈ (users x c).erase a, if G.Adj r a ∧ G.Adj r u then 1 else 0) +
      (if c ∈ H ∧ G.Adj r a ∧ c ∉ L r then 1 else 0) +
      (if c ∈ (G.neighborFinset r).image x ∩ L r then 1 else 0) ≤
    ((G.neighborFinset r).filter fun u => x u = c).card := by
  by_cases hra : G.Adj r a
  · have hsplit : (G.neighborFinset r).filter (fun u => x u = c) =
        insert a (((users x c).erase a).filter (G.Adj r)) := by
      ext u
      simp only [mem_filter, SimpleGraph.mem_neighborFinset, mem_insert, mem_erase, users,
        mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases hu : u = a
        · left; exact hu
        · right; exact ⟨⟨hu, h2⟩, h1⟩
      · rintro (rfl | ⟨⟨_, h2⟩, h1⟩)
        · exact ⟨hra, ha⟩
        · exact ⟨h1, h2⟩
    rw [hsplit, card_insert_of_notMem (by simp)]
    have hsum : (∑ u ∈ (users x c).erase a, if G.Adj r a ∧ G.Adj r u then 1 else 0) =
        (((users x c).erase a).filter (G.Adj r)).card := by
      rw [card_filter]; apply sum_congr rfl; intro u _; simp [hra]
    rw [hsum]
    have : (if c ∈ H ∧ G.Adj r a ∧ c ∉ L r then 1 else 0) +
        (if c ∈ (G.neighborFinset r).image x ∩ L r then 1 else 0) ≤ 1 := by
      by_cases h1 : c ∈ L r
      · simp only [h1, not_true_eq_false, and_false, if_false, zero_add]
        split_ifs <;> omega
      · simp only [mem_inter, h1, and_false, if_false, add_zero]
        split_ifs <;> omega
    omega
  · have hsum : (∑ u ∈ (users x c).erase a, if G.Adj r a ∧ G.Adj r u then 1 else 0) = 0 := by
      apply sum_eq_zero; intro u _; simp [hra]
    rw [hsum]
    simp only [hra, false_and, and_false, if_false, zero_add]
    split_ifs with h
    · obtain ⟨u, hu, hxu⟩ := mem_image.mp (mem_inter.mp h).1
      exact card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, hxu⟩⟩
    · exact Nat.zero_le _

/-- Per row: the anchor-based excesses over all occupied classes fit in the
legal names beyond the spare two. -/
private lemma row_total (x : V → C) (a : C → V) (ha : ∀ c ∈ occupied x, x (a c) = c)
    (H : Finset C) (r : V) (hspare : G.degree r + 2 ≤ (L r).card) :
    ∑ c ∈ occupied x, ((∑ u ∈ (users x c).erase (a c),
        if G.Adj r (a c) ∧ G.Adj r u then 1 else 0) +
      (if c ∈ H ∧ G.Adj r (a c) ∧ c ∉ L r then 1 else 0)) ≤ (avail G L x r).card - 2 := by
  have hdeg : G.degree r = ∑ c ∈ occupied x,
      ((G.neighborFinset r).filter fun u => x u = c).card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact card_eq_sum_card_fiberwise (fun u _ => mem_image_of_mem x (mem_univ u))
  have himg : ((G.neighborFinset r).image x ∩ L r).card = ∑ c ∈ occupied x,
      (if c ∈ (G.neighborFinset r).image x ∩ L r then 1 else 0) := by
    have hsub : (G.neighborFinset r).image x ∩ L r ⊆ occupied x := by
      intro c hc
      obtain ⟨u, _, rfl⟩ := mem_image.mp (mem_inter.mp hc).1
      exact mem_image_of_mem x (mem_univ u)
    rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr hsub]
  have hle := sum_le_sum fun c hc => row_color (G := G) (L := L) x r (a c) c (ha c hc) H
  rw [sum_add_distrib, ← himg, ← hdeg] at hle
  have := avail_add_blocked (G := G) (L := L) x r
  omega

omit [DecidableEq C] in
/-- At most `d + 1` rows are not adjacent to a given row. -/
private lemma nonadj_card {P : Finset C} {d : ℕ} (hd : Dense G P L d) (a : V) :
    (univ.filter fun r => ¬ G.Adj r a).card ≤ d + 1 := by
  have hsub : (univ.filter fun r => ¬ G.Adj r a) ⊆ insert a (nonneighbors G a) := by
    intro r hr
    have hr' : ¬ G.Adj r a := (mem_filter.mp hr).2
    by_cases h : r = a
    · exact mem_insert.mpr (Or.inl h)
    · refine mem_insert.mpr (Or.inr ?_)
      simp only [nonneighbors, mem_sdiff, mem_erase, mem_univ, and_true,
        SimpleGraph.mem_neighborFinset]
      exact ⟨h, fun h' => hr' h'.symm⟩
  have h1 := (card_le_card hsub).trans (card_insert_le _ _)
  have h2 := nonneighbors_card G a
  have h3 := hd.degree a
  omega

/-- The donor rows number at least `|V| - 2K - 2`. -/
private lemma donors_lower {P : Finset C} {d : ℕ} (hd : Dense G P L d) {x : V → C}
    (hx : x ∈ Ω G L) (p : Finset C) (hp : p.card ≤ 2) :
    Fintype.card V ≤ (donors P L x p).card + 2 * K P L x + 2 := by
  have := donors_count P L x (occupied_subset P L x hd.subset ((mem_Ω_iff G L x).mp hx).1) p
  omega

/-- Donor rows adjacent to two given rows. -/
private lemma pair_count {P : Finset C} {d : ℕ} (hd : Dense G P L d) {x : V → C}
    (hx : x ∈ Ω G L) (p : Finset C) (hp : p.card ≤ 2) (hK : K P L x ≤ 6 * d) (a u : V) :
    35 * P.card ≤ 100 * ((donors P L x p).filter fun r => G.Adj r a ∧ G.Adj r u).card := by
  have hsub : donors P L x p ⊆ ((donors P L x p).filter fun r => G.Adj r a ∧ G.Adj r u) ∪
      (univ.filter fun r => ¬ G.Adj r a) ∪ (univ.filter fun r => ¬ G.Adj r u) := by
    intro r hr
    by_cases h1 : G.Adj r a
    · by_cases h2 : G.Adj r u
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hr, h1, h2⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h2⟩)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h1⟩))
  have h1 := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  have h2 := nonadj_card hd a
  have h3 := nonadj_card hd u
  have h4 := donors_lower hd hx p hp
  have := hd.lower
  have := hd.small
  have := hd.large
  omega

/-- Donor rows adjacent to a given row and omitting a heavy name. -/
private lemma heavy_count' {P : Finset C} {d : ℕ} (hd : Dense G P L d) {x : V → C}
    (hx : x ∈ Ω G L) (p : Finset C) (hp : p.card ≤ 2) (hK : K P L x ≤ 6 * d) (a : V)
    {c : C} (hc : c ∈ heavy P L) :
    35 * P.card ≤ 100 * ((donors P L x p).filter fun r => G.Adj r a ∧ c ∉ L r).card := by
  have hsub : missing L c ⊆ ((donors P L x p).filter fun r => G.Adj r a ∧ c ∉ L r) ∪
      (univ \ donors P L x p) ∪ (univ.filter fun r => ¬ G.Adj r a) := by
    intro r hr
    have hr' : c ∉ L r := (mem_filter.mp hr).2
    by_cases h1 : G.Adj r a
    · by_cases h2 : r ∈ donors P L x p
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨h2, h1, hr'⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _, h2⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h1⟩)
  have h1 := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  have h2 := nonadj_card hd a
  have h3 : (univ \ donors P L x p).card = Fintype.card V - (donors P L x p).card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ]
  have h4 := donors_lower hd hx p hp
  have h5 : P.card ≤ 2 * (missing L c).card := (mem_filter.mp hc).2
  have := hd.lower
  have := hd.small
  have := hd.large
  omega

/-- The anchor count: in a dense island with `K ≤ 6 d`, the donor rows carry
at least `0.35 |P| K` legal names beyond the spare two. -/
theorem anchor_count {P : Finset C} {d : ℕ} (hd : Dense G P L d) {x : V → C}
    (hx : x ∈ Ω G L) (p : Finset C) (hp : p.card ≤ 2) (hK : K P L x ≤ 6 * d) :
    35 * P.card * K P L x ≤ 100 * ∑ r ∈ donors P L x p, ((avail G L x r).card - 2) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have h := K_occupied P L x
    rw [Fintype.card_eq_zero] at h
    have h0 : K P L x = 0 := by omega
    rw [h0]; simp
  set D := donors P L x p with hD
  set H := heavy P L with hH
  let a : C → V := Function.invFun x
  have ha : ∀ c ∈ occupied x, x (a c) = c := by
    intro c hc
    obtain ⟨v, _, rfl⟩ := mem_image.mp hc
    exact Function.invFun_eq ⟨v, rfl⟩
  let g : V → C → ℕ := fun r c =>
    (∑ u ∈ (users x c).erase (a c), if G.Adj r (a c) ∧ G.Adj r u then 1 else 0) +
      (if c ∈ H ∧ G.Adj r (a c) ∧ c ∉ L r then 1 else 0)
  have hKsum : K P L x = ∑ c ∈ occupied x,
      (((users x c).erase (a c)).card + if c ∈ H then 1 else 0) := by
    have hu : ∑ c ∈ occupied x, (((users x c).erase (a c)).card + 1) = Fintype.card V := by
      rw [← users_sum x]
      apply sum_congr rfl
      intro c hc
      exact card_erase_add_one (by simp [users, ha c hc])
    rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at hu
    rw [sum_add_distrib, ← card_filter, filter_mem_eq_inter]
    unfold K excess
    rw [← hH]
    omega
  have hcolor : ∀ c ∈ occupied x, 35 * P.card *
      (((users x c).erase (a c)).card + if c ∈ H then 1 else 0) ≤ 100 * ∑ r ∈ D, g r c := by
    intro c _
    have hs1 : ∑ r ∈ D, (∑ u ∈ (users x c).erase (a c),
        if G.Adj r (a c) ∧ G.Adj r u then 1 else 0) =
        ∑ u ∈ (users x c).erase (a c), (D.filter fun r => G.Adj r (a c) ∧ G.Adj r u).card := by
      rw [sum_comm]
      apply sum_congr rfl
      intro u _
      rw [card_filter]
    have hb1 : 35 * P.card * ((users x c).erase (a c)).card ≤
        100 * ∑ u ∈ (users x c).erase (a c),
          (D.filter fun r => G.Adj r (a c) ∧ G.Adj r u).card := by
      rw [mul_sum, mul_comm, ← smul_eq_mul, ← sum_const]
      exact sum_le_sum fun u _ => pair_count hd hx p hp hK (a c) u
    have hb2 : 35 * P.card * (if c ∈ H then 1 else 0) ≤
        100 * ∑ r ∈ D, (if c ∈ H ∧ G.Adj r (a c) ∧ c ∉ L r then 1 else 0) := by
      by_cases hc : c ∈ H
      · simp only [hc, true_and, if_true, mul_one]
        rw [← card_filter]
        exact heavy_count' hd hx p hp hK (a c) hc
      · simp [hc]
    have hg : ∑ r ∈ D, g r c = ∑ r ∈ D, (∑ u ∈ (users x c).erase (a c),
        if G.Adj r (a c) ∧ G.Adj r u then 1 else 0) +
        ∑ r ∈ D, (if c ∈ H ∧ G.Adj r (a c) ∧ c ∉ L r then 1 else 0) := sum_add_distrib
    rw [hg, hs1, mul_add, mul_add]
    exact Nat.add_le_add hb1 hb2
  calc 35 * P.card * K P L x = ∑ c ∈ occupied x,
        35 * P.card * (((users x c).erase (a c)).card + if c ∈ H then 1 else 0) := by
        rw [hKsum, mul_sum]
    _ ≤ ∑ c ∈ occupied x, 100 * ∑ r ∈ D, g r c := sum_le_sum hcolor
    _ = 100 * ∑ r ∈ D, ∑ c ∈ occupied x, g r c := by rw [← mul_sum, sum_comm]
    _ ≤ 100 * ∑ r ∈ D, ((avail G L x r).card - 2) :=
        Nat.mul_le_mul_left _ (sum_le_sum fun r _ =>
          row_total (G := G) (L := L) x a ha H r (hd.spare r))

end Endpoint.External.Compression
