import Endpoint.External.IslandRoute

/-! # Duplicate excess and multiplicities

For a colouring `x` of the `m` sites, the excess `E = m - #names used`
equals the sum over names of `(multiplicity - 1)_+`. The users of
duplicated names number at most `2E`. Deleting sites outside a set `S`
loses at most one unit of excess per deleted duplicate user, which gives
`2 + E/2` legal names at every site whose non-neighbours contain at most
`E/2` duplicate users. Changing `k` sites changes the excess by at most
`k`, and the names of multiplicity at least two number at most the excess.
-/

open Finset ColoringFiveQuarters

namespace Endpoint.External

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Number of users of the name `c`. -/
def mult (x : V → ℕ) (c : ℕ) : ℕ := (univ.filter fun v => x v = c).card

/-- Duplicate excess `m - #names used`. -/
def exc (x : V → ℕ) : ℕ := Fintype.card V - (univ.image x).card

/-- Users of names that occur at least twice. -/
def dup (x : V → ℕ) : Finset V := univ.filter fun v => 2 ≤ mult x (x v)

/-- Excess of the restriction to `S`. -/
def excOn (x : V → ℕ) (S : Finset V) : ℕ := S.card - (S.image x).card

/-- Names of multiplicity at least two. -/
def mult2 (x : V → ℕ) : Finset ℕ := (univ.image x).filter fun c => 2 ≤ mult x c

variable (x : V → ℕ)

omit [DecidableEq V] in
private theorem count_image_le_card : (univ.image x).card ≤ Fintype.card V := by
  simpa using (card_image_le (s := (univ : Finset V)) (f := x))

set_option linter.unusedSectionVars false in
theorem image_card_add_exc : (univ.image x).card + exc x = Fintype.card V := by
  have := count_image_le_card x
  unfold exc
  omega

omit [DecidableEq V] in
private theorem count_mult_pos {c : ℕ} (hc : c ∈ univ.image x) : 1 ≤ mult x c := by
  obtain ⟨v, -, rfl⟩ := mem_image.1 hc
  unfold mult
  exact card_pos.2 ⟨v, by simp⟩

omit [DecidableEq V] in
private theorem count_mult_eq_zero {c : ℕ} (hc : c ∉ univ.image x) : mult x c = 0 := by
  unfold mult
  rw [card_eq_zero, filter_eq_empty_iff]
  intro v _ hv
  exact hc (mem_image.2 ⟨v, mem_univ _, hv⟩)

omit [DecidableEq V] in
private theorem count_sum_mult : ∑ c ∈ univ.image x, mult x c = Fintype.card V := by
  rw [← card_univ, card_eq_sum_card_image x univ]
  rfl

private theorem count_sum_pred : ∑ c ∈ univ.image x, (mult x c - 1) = exc x := by
  have h1 : ∑ c ∈ univ.image x, (mult x c - 1) + (univ.image x).card =
      ∑ c ∈ univ.image x, mult x c := by
    rw [card_eq_sum_ones, ← sum_add_distrib]
    refine sum_congr rfl fun c hc => ?_
    have := count_mult_pos x hc
    omega
  have h2 := count_sum_mult x
  have h3 := image_card_add_exc x
  omega

private theorem count_not_dup {v w : V} (hv : v ∉ dup x) (hw : x w = x v) : w = v := by
  by_contra hne
  apply hv
  simp only [dup, mem_filter, mem_univ, true_and]
  unfold mult
  have hsub : ({v, w} : Finset V) ⊆ univ.filter fun u => x u = x v := by
    intro u hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl <;> simp [hw]
  have := card_le_card hsub
  rwa [card_pair (Ne.symm hne)] at this

/-- Excess of any restriction is at most the excess. -/
private theorem count_excOn_le (S : Finset V) : S.card - (S.image x).card ≤ exc x := by
  have h1 : univ.image x ⊆ S.image x ∪ (univ \ S).image x := by
    intro c hc
    obtain ⟨v, -, rfl⟩ := mem_image.1 hc
    by_cases hv : v ∈ S
    · exact mem_union_left _ (mem_image_of_mem x hv)
    · exact mem_union_right _ (mem_image_of_mem x (by simp [hv]))
  have h2 := (card_le_card h1).trans (card_union_le _ _)
  have h3 : ((univ \ S).image x).card ≤ Fintype.card V - S.card := by
    rw [← card_univ_sdiff]; exact card_image_le
  have h4 : S.card ≤ Fintype.card V := card_le_univ S
  have h5 := image_card_add_exc x
  omega

theorem card_dup_le : (dup x).card ≤ 2 * exc x := by
  have hmaps : Set.MapsTo x ↑(dup x) ↑(univ.image x) := fun v _ => by
    simp
  rw [card_eq_sum_card_fiberwise hmaps, ← count_sum_pred, mul_sum]
  refine sum_le_sum fun c hc => ?_
  by_cases h2 : 2 ≤ mult x c
  · have : ((dup x).filter fun v => x v = c).card ≤ mult x c := by
      unfold mult
      exact card_le_card (filter_subset_filter _ (subset_univ _))
    omega
  · have : ((dup x).filter fun v => x v = c) = ∅ := by
      rw [filter_eq_empty_iff]
      intro v hv hvc
      simp only [dup, mem_filter, mem_univ, true_and] at hv
      rw [hvc] at hv
      exact h2 hv
    rw [this, card_empty]
    omega

theorem mult_le_exc (c : ℕ) : mult x c ≤ exc x + 1 := by
  have h1 := count_excOn_le x (univ.filter fun v => x v = c)
  have h2 : ((univ.filter fun v => x v = c).image x).card ≤ 1 := by
    refine card_le_one.2 fun a ha b hb => ?_
    obtain ⟨v, hv, rfl⟩ := mem_image.1 ha
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hb
    simp only [mem_filter] at hv hw
    rw [hv.2, hw.2]
  unfold mult
  omega

theorem mult_add_mult_le {c d : ℕ} (hcd : c ≠ d) : mult x c + mult x d ≤ exc x + 2 := by
  have h1 := count_excOn_le x (univ.filter fun v => x v = c ∨ x v = d)
  have h2 : ((univ.filter fun v => x v = c ∨ x v = d).image x).card ≤ 2 := by
    have hsub : (univ.filter fun v => x v = c ∨ x v = d).image x ⊆ {c, d} := by
      intro a ha
      obtain ⟨v, hv, rfl⟩ := mem_image.1 ha
      simp only [mem_filter] at hv
      simp [hv.2]
    exact (card_le_card hsub).trans card_le_two
  have h3 : (univ.filter fun v => x v = c ∨ x v = d).card = mult x c + mult x d := by
    rw [filter_or, card_union_of_disjoint]
    · rfl
    · rw [disjoint_filter]
      intro v _ hv hv'
      exact hcd (hv.symm.trans hv')
  omega

/-- Restriction loses at most one unit of excess per deleted duplicate user. -/
theorem exc_le_excOn (S : Finset V) : exc x ≤ excOn x S + (dup x \ S).card := by
  set T : Finset V := (univ \ S).filter fun v => v ∉ dup x with hT
  have hinj : Set.InjOn x ↑T := by
    intro v hv w _ hvw
    simp only [hT, coe_filter, Set.mem_ofPred_eq] at hv
    exact (count_not_dup x hv.2 hvw.symm).symm
  have hdisj : Disjoint (S.image x) (T.image x) := by
    rw [disjoint_left]
    intro c hcS hcT
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hcS
    obtain ⟨v, hv, hvs⟩ := mem_image.1 hcT
    simp only [hT, mem_filter, mem_sdiff, mem_univ, true_and] at hv
    have := count_not_dup x hv.2 hvs.symm
    exact hv.1 (this ▸ hs)
  have hsub : S.image x ∪ T.image x ⊆ univ.image x :=
    union_subset (image_subset_image (subset_univ _)) (image_subset_image (subset_univ _))
  have h1 := card_le_card hsub
  rw [card_union_of_disjoint hdisj, card_image_of_injOn hinj] at h1
  have h2 : (univ \ S).card = (dup x \ S).card + T.card := by
    rw [hT, ← card_union_of_disjoint]
    · congr 1
      ext v
      by_cases hv : v ∈ dup x <;> simp [hv]
    · rw [disjoint_left]
      intro v hv hv'
      simp only [mem_filter, mem_sdiff] at hv hv'
      exact hv'.2 hv.1
  have h3 : (univ \ S).card = Fintype.card V - S.card := card_univ_sdiff S
  have h4 : S.card ≤ Fintype.card V := card_le_univ S
  have h5 : (S.image x).card ≤ S.card := card_image_le
  have h6 := image_card_add_exc x
  unfold excOn
  omega

theorem exc_le_of_agree (y : V → ℕ) :
    exc y ≤ exc x + (univ.filter fun v => x v ≠ y v).card := by
  have hsub : univ.image x ⊆ univ.image y ∪ (univ.filter fun v => x v ≠ y v).image x := by
    intro c hc
    obtain ⟨v, -, rfl⟩ := mem_image.1 hc
    by_cases hv : x v = y v
    · exact mem_union_left _ (mem_image.2 ⟨v, mem_univ _, hv.symm⟩)
    · exact mem_union_right _ (mem_image_of_mem x (by simp [hv]))
  have h1 := (card_le_card hsub).trans (card_union_le _ _)
  have h2 : ((univ.filter fun v => x v ≠ y v).image x).card ≤
      (univ.filter fun v => x v ≠ y v).card := card_image_le
  have h3 := image_card_add_exc x
  have h4 := image_card_add_exc y
  omega

theorem card_mult2_le : (mult2 x).card ≤ exc x := by
  rw [← count_sum_pred, mult2, card_filter]
  refine sum_le_sum fun c _ => ?_
  split_ifs <;> omega

set_option linter.unusedSectionVars false in
theorem mem_mult2 {c : ℕ} : c ∈ mult2 x ↔ 2 ≤ mult x c := by
  refine ⟨fun h => (mem_filter.1 h).2, fun h => mem_filter.2 ⟨?_, h⟩⟩
  by_contra hc
  rw [count_mult_eq_zero x hc] at h
  omega

/-- Unused names below `q`, when every used name is below `q`. -/
theorem card_unused {q : ℕ} (hq : ∀ v, x v < q) :
    ((range q).filter fun c => mult x c = 0).card + Fintype.card V = q + exc x := by
  have himg : univ.image x ⊆ range q := by
    intro c hc
    obtain ⟨v, -, rfl⟩ := mem_image.1 hc
    exact mem_range.2 (hq v)
  have heq : ((range q).filter fun c => mult x c = 0) = range q \ univ.image x := by
    ext c
    simp only [mem_filter, mem_sdiff]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun hc => ?_⟩
      have := count_mult_pos x hc
      omega
    · rintro ⟨h1, h2⟩
      exact ⟨h1, count_mult_eq_zero x h2⟩
  rw [heq, card_sdiff_of_subset himg, card_range]
  have h1 := card_le_card himg
  rw [card_range] at h1
  have h2 := image_card_add_exc x
  omega

/-- Singleton names: all users except the duplicate users. -/
theorem card_singletons :
    Fintype.card V ≤ ((univ.image x).filter fun c => mult x c = 1).card + 2 * exc x := by
  rw [← count_sum_pred, card_filter, mul_sum, ← sum_add_distrib]
  conv_lhs => rw [← count_sum_mult x]
  refine sum_le_sum fun c _ => ?_
  split_ifs <;> omega

section Graph

variable {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset ℕ}

/-- At a site whose non-neighbours contain few duplicate users the palette
is large: `|avail| ≥ 2 + E - |dup \ N(u)|`. -/
theorem avail_card_ge (hL : ∀ v, G.degree v + 2 ≤ (L v).card) (u : V) :
    2 + exc x ≤ (avail G L x u).card + (dup x \ G.neighborFinset u).card := by
  have hsub : L u \ (G.neighborFinset u).image x ⊆ avail G L x u := by
    intro c hc
    rw [mem_sdiff] at hc
    unfold avail
    rw [mem_filter]
    refine ⟨hc.1, fun w hw hwc => hc.2 ?_⟩
    exact mem_image.2 ⟨w, (G.mem_neighborFinset u w).2 hw, hwc⟩
  have h1 := card_le_card hsub
  have h2 := le_card_sdiff ((G.neighborFinset u).image x) (L u)
  have h3 := exc_le_excOn x (G.neighborFinset u)
  have h4 : ((G.neighborFinset u).image x).card ≤ (G.neighborFinset u).card := card_image_le
  rw [G.card_neighborFinset_eq_degree] at h4
  have h5 := hL u
  unfold excOn at h3
  rw [G.card_neighborFinset_eq_degree] at h3
  omega

/-- Double counting non-neighbours of duplicate users: few exceptional sites. -/
theorem exceptional_count :
    (univ.filter fun u => exc x < 2 * (dup x \ G.neighborFinset u).card).card * exc x ≤
      2 * ∑ w ∈ dup x, (Fintype.card V - G.degree w) := by
  set A := univ.filter fun u => exc x < 2 * (dup x \ G.neighborFinset u).card with hA
  have h1 : A.card * exc x ≤ ∑ u ∈ A, 2 * (dup x \ G.neighborFinset u).card := by
    rw [card_eq_sum_ones, sum_mul]
    refine sum_le_sum fun u hu => ?_
    simp only [hA, mem_filter] at hu
    omega
  have h2 : ∑ u ∈ A, 2 * (dup x \ G.neighborFinset u).card ≤
      ∑ u, 2 * (dup x \ G.neighborFinset u).card :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have h3 : ∑ u, (dup x \ G.neighborFinset u).card =
      ∑ w ∈ dup x, (Fintype.card V - G.degree w) := by
    have hu : ∀ u, (dup x \ G.neighborFinset u).card =
        ∑ w ∈ dup x, if ¬ G.Adj u w then 1 else 0 := by
      intro u
      rw [sdiff_eq_filter, card_filter]
      simp [SimpleGraph.mem_neighborFinset]
    simp_rw [hu]
    rw [sum_comm]
    refine sum_congr rfl fun w _ => ?_
    rw [← card_filter, filter_not, card_univ_sdiff, ← G.card_neighborFinset_eq_degree]
    congr 2
    ext u
    simp [SimpleGraph.mem_neighborFinset, G.adj_comm]
  simp only [← mul_sum] at h1 h2
  rw [h3] at h2
  omega

set_option linter.unusedSectionVars false in
/-- Few names are omitted by many rows of a set: if each list below `q` omits
at most `k` names, fewer than `10 k + 1` names are omitted by more than a tenth. -/
theorem card_infrequent {q k : ℕ} (hq : ∀ v, L v ⊆ range q) (hk : ∀ v, q ≤ (L v).card + k)
    (S : Finset V) (hS : S.Nonempty) :
    ((range q).filter fun c => S.card < 10 * (S.filter fun v => c ∉ L v).card).card ≤
      10 * k := by
  set B := (range q).filter fun c => S.card < 10 * (S.filter fun v => c ∉ L v).card with hB
  have h1 : B.card * S.card ≤ ∑ c ∈ B, 10 * (S.filter fun v => c ∉ L v).card := by
    rw [card_eq_sum_ones, sum_mul]
    refine sum_le_sum fun c hc => ?_
    simp only [hB, mem_filter] at hc
    omega
  have h2 : ∑ c ∈ B, 10 * (S.filter fun v => c ∉ L v).card ≤
      ∑ c ∈ range q, 10 * (S.filter fun v => c ∉ L v).card :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  have h3 : ∑ c ∈ range q, (S.filter fun v => c ∉ L v).card ≤ S.card * k := by
    have hsw : ∑ c ∈ range q, (S.filter fun v => c ∉ L v).card =
        ∑ v ∈ S, ((range q).filter fun c => c ∉ L v).card := by
      simp_rw [card_filter]
      exact sum_comm
    rw [hsw, card_eq_sum_ones, sum_mul]
    refine sum_le_sum fun v _ => ?_
    rw [← sdiff_eq_filter, card_sdiff_of_subset (hq v), card_range]
    have := hk v
    omega
  simp only [← mul_sum] at h1 h2
  have hpos : 0 < S.card := card_pos.2 hS
  have hfin : B.card * S.card ≤ (10 * k) * S.card := by nlinarith
  exact Nat.le_of_mul_le_mul_right hfin hpos

end Graph

end Endpoint.External
