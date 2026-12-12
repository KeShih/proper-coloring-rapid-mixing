import Endpoint.External.RouteProbabilityStates

/-! # Every run of the route chain is a valid meeting route

On the support of the route distribution the recorded choices satisfy all
conditions of `MeetingHyp` (`toMeeting_hyp`): the boundary recolouring is a
legal sequence off the pair, the singleton and `H₁` moves are legal, the
compressions are walks inside one island that add no users, and the donor
vector passes the four tests and avoids the forbidden events, which gives the
replacement conditions `DonateHyp` (`toMeeting_donate`, through
`donateHyp_of_good` and `good_exposed`). Hence every path of the distribution
consists of proper colourings, changes one block per step, starts at `x`,
ends at `X†`, and the two paths meet (`MeetingData.meeting`).
-/

open Finset ColoringFiveQuarters Endpoint.External.Donor Endpoint.External.Route
  Endpoint.External.Compression Endpoint.External.RouteChain

namespace Endpoint.External.RouteModel

universe u

variable {W : Type u} [Fintype W] [LinearOrder W] {G : SimpleGraph W} [DecidableRel G.Adj]
  {q : ℕ} {P : BlockPartition G q}

namespace Setup

variable (S : Setup P) {l : List (State W)}

private lemma pairOf_ofFn {n : ℕ} (v : Fin n → ℕ × ℕ) (i : Fin n) :
    pairOf (List.ofFn v) i = v i := by
  simp [pairOf]

private lemma donorColors_ofFn {n : ℕ} (v : Fin n → ℕ × ℕ) (i : Fin n) :
    (v i).1 ∈ donorColors (List.ofFn v) ∧ (v i).2 ∈ donorColors (List.ofFn v) := by
  constructor
  · simp only [donorColors, mem_union, List.mem_toFinset, List.mem_map, List.mem_ofFn]
    exact Or.inl ⟨v i, ⟨i, rfl⟩, rfl⟩
  · simp only [donorColors, mem_union, List.mem_toFinset, List.mem_map, List.mem_ofFn]
    exact Or.inr ⟨v i, ⟨i, rfl⟩, rfl⟩

private lemma tm_z (l : List (State W)) (b₀ : Fin P.blocks) :
    (S.toMeeting l b₀).z = (S.at' l S.tD).1 := by
  simp [MeetingData.z, toMeeting, tD]

private lemma tm_z₁ (l : List (State W)) (b₀ : Fin P.blocks) :
    (S.toMeeting l b₀).z₁ =
      overwrite (S.h1List l).toFinset (S.at' l S.tR).1 (S.at' l S.tD).1 := by
  rw [MeetingData.z₁, tm_z]
  rfl

private lemma h1_sub_hset {s : W} (hs : s ∈ S.h1List l) : s ∈ S.hset := by
  rw [h1_mem] at hs
  exact (mem_filter.mp hs).1

private lemma h1_nodup' (l : List (State W)) : (S.h1List l).Nodup := by
  unfold h1List
  exact Finset.sort_nodup _ _

private lemma h1_new (hS : S.Valid) (hl : l ∈ S.chain.runs 0 S.len S.init) {w : W}
    (hw : w ∈ S.h1List l) :
    (S.at' l S.tR).1 w ∉ ({S.a, S.b} ∪ donorColors (S.at' l S.tH).2) := by
  obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hw
  exact (mem_sdiff.mp (S.h1_choice hS hl hr)).2

private lemma h1_off' (hS : S.Valid) (hl : l ∈ S.chain.runs 0 S.len S.init) {w : W}
    (hw : w ∈ S.h1List l) : (S.at' l S.tR).1 w ≠ S.a ∧ (S.at' l S.tR).1 w ≠ S.b := by
  have h := S.h1_new hS hl hw
  simp only [mem_union, mem_insert, mem_singleton, not_or] at h
  exact ⟨h.1.1, h.1.2⟩

private lemma h1_legal' (hS : S.Valid) (hl : l ∈ S.chain.runs 0 S.len S.init) :
    SeqLegal G (unifList q) (S.h1List l) (S.at' l S.tR).1 (S.at' l S.tD).1 := by
  intro r hr
  have h := S.h1_choice hS hl hr
  have e : (S.at' l (S.tH + r)).1 =
      seqRecolor (S.h1List l) (S.at' l S.tR).1 (S.at' l S.tD).1 r := by
    rw [S.at_h1 hS hl hr.le]
  rw [e] at h
  simp only [mem_sdiff, avail, mem_filter] at h
  exact ⟨h.1.1, h.1.2⟩

private lemma at_nB_eq (hS : S.Valid) (hl : l ∈ S.chain.runs 0 S.len S.init) :
    (S.at' l S.nB).1 = cleared S.bList (S.at' l S.nB).1 S.X := by
  have h := congrArg Prod.fst (S.at_boundary hS hl (le_refl S.nB))
  exact h.trans (cleared_eq _ _ _)

private lemma at_tC_eq (hS : S.Valid) (hl : l ∈ S.chain.runs 0 S.len S.init) :
    (S.at' l S.tC).1 =
      overwrite S.sList.toFinset (S.at' l S.tC).1 (S.at' l S.nB).1 := by
  have h : (S.at' l (S.nB + S.sList.length)).1 =
      seqRecolor S.sList (S.at' l S.tC).1 (S.at' l S.nB).1 S.sList.length := by
    rw [S.at_singles hS hl le_rfl]
  exact h.trans (seqRecolor_of_length_le _ _ _ le_rfl)

private lemma opp' (hS : S.Valid) (hl : l ∈ S.chain.runs 0 S.len S.init) :
    OppositeInput G (unifList q) S.a S.b S.T S.bList (S.at' l S.nB).1 S.X := by
  have hc := seqLegal_of_choices (G := G) (L := unifList q) (a := S.a) (b := S.b) hS.bnodup
    (c := (S.at' l S.nB).1) (x := S.X) S.forbid (fun k hk => S.boundary_choice hS hl hk)
  exact ⟨hS.proper, hS.ne, hS.uses,
    fun v _ => ⟨by simp [unifList, hS.aq], by simp [unifList, hS.bq]⟩,
    hS.bnodup, hS.boundary, hc.2, hc.1⟩

private lemma single_legal' (hS : S.Valid) (hl : l ∈ S.chain.runs 0 S.len S.init) :
    SeqLegal G (unifList q) S.sList (S.at' l S.tC).1 (S.at' l S.nB).1 := by
  intro k hk
  have h := S.single_choice hS hl hk
  have e : (S.at' l (S.nB + k)).1 = seqRecolor S.sList (S.at' l S.tC).1 (S.at' l S.nB).1 k := by
    rw [S.at_singles hS hl hk.le]
  rw [e] at h
  simp only [mem_sdiff, mem_inter, avail, mem_filter] at h
  exact ⟨h.1.2.1, h.1.2.2⟩

private lemma comp_mem (hS : S.Valid) (hl : l ∈ S.chain.runs 0 S.len S.init) :
    ∀ k ≤ S.m, (S.at' l (S.tC + k)).1 ∈ Ω G (unifList q)
  | 0, _ => by
    rw [Nat.add_zero, S.at_tC_eq hS hl, ← seqRecolor_of_length_le _ _ _ le_rfl]
    have hX : (S.at' l S.nB).1 ∈ Ω G (unifList q) := by
      rw [S.at_nB_eq hS hl]
      exact cleared_mem (S.opp' hS hl)
    exact seqRecolor_mem hS.snodup hX (S.single_legal' hS hl) _
  | k + 1, hk => by
    have ih := comp_mem hS hl k (by omega)
    have hs := S.comp_step hS hl ⟨k, by omega⟩
    simp only at hs
    rw [← Nat.add_assoc]
    by_cases h127 : 127 < (S.zA ⟨k, by omega⟩).card + (S.zB ⟨k, by omega⟩).card
    · exact (mem_filter.mp (hs.1 h127)).1
    · rw [hs.2.1 h127]
      exact ih

private lemma z_mem (hS : S.Valid) (hl : l ∈ S.chain.runs 0 S.len S.init) :
    (S.at' l S.tD).1 ∈ Ω G (unifList q) :=
  S.comp_mem hS hl S.m le_rfl

/-- The donor islands are pairwise disjoint. -/
theorem DY_disjoint (hS : S.Valid) (i j : Fin S.m') (hij : i ≠ j) :
    Disjoint (S.DY i) (S.DY j) := by
  unfold DY Y
  exact P.disjoint _ _ fun e => hij (hS.don_inj (hS.isl_inj e))

/-- Test 3 for the protected users of `z` gives Test 3 for the exposed users of
`z₁`, since every user of `H` next to a donor position has moved. -/
theorem good_exposed (hS : S.Valid) (hl : l ∈ S.chain.runs 0 S.len S.init) (b₀ : Fin P.blocks)
    (i : Fin S.m') :
    Test3 G (S.DY i) (S.at' l S.tD).1
      (exposed S.DY S.a S.b (S.toMeeting l b₀).z₁ i) (pairOf (S.at' l S.tH).2 i) := by
  classical
  obtain ⟨v, hv, hH⟩ := S.donor_step hS hl
  have hvi := (Fintype.mem_piFinset.mp (mem_filter.mp hv).1) i
  have t3 : Test3 G (S.DY i) (S.at' l S.tD).1 (S.guarded (S.at' l S.tD).1 i) (v i) :=
    (mem_filter.mp hvi).2.2.2.1
  have hp : pairOf (S.at' l S.tH).2 i = v i := by
    rw [hH]
    exact pairOf_ofFn v i
  intro u hu huc w hw hadj
  simp only [exposed, mem_filter, mem_univ, true_and] at hw
  obtain ⟨hwY, hwab, hwj⟩ := hw
  rw [tm_z₁] at hwab
  by_cases hw1 : w ∈ S.h1List l
  · rw [overwrite_of_mem (List.mem_toFinset.mpr hw1)] at hwab
    have h := S.h1_off' hS hl hw1
    exact hwab.elim h.1 h.2
  · rw [overwrite_of_not_mem (fun h => hw1 (List.mem_toFinset.mp h))] at hwab
    by_cases hwH : w ∈ S.hset
    · apply hw1
      rw [h1_mem]
      simp only [pending, mem_filter]
      exact ⟨hwH, hwab, i, u, hu, hadj, huc⟩
    · refine t3 u hu (hp ▸ huc) w ?_ hadj
      simp only [guarded, mem_filter, mem_univ, true_and]
      exact ⟨hwY, hwab, hwj, hwH⟩

/-- The opposite-lift conditions. -/
theorem toMeeting_opp (hS : S.Valid) (hl : l ∈ S.chain.runs 0 S.len S.init) (b₀ : Fin P.blocks) :
    OppositeInput G (unifList q) S.a S.b S.T S.bList (S.at' l S.nB).1 S.X := by
  exact S.opp' hS hl

/-- The replacement conditions. -/
theorem toMeeting_donate (hS : S.Valid) (hl : l ∈ S.chain.runs 0 S.len S.init)
    (b₀ : Fin P.blocks) :
    DonateHyp G (unifList q) S.a S.b (S.toMeeting l b₀).islandSet (S.toMeeting l b₀).pair
      (S.toMeeting l b₀).z (S.toMeeting l b₀).z₁ := by
  classical
  obtain ⟨v, hv, hH⟩ := S.donor_step hS hl
  have hvf := mem_filter.mp hv
  have hgood := Fintype.mem_piFinset.mp hvf.1
  have hav : S.Avoids (S.at' l S.tD).1 v := hvf.2
  have hpair : (S.toMeeting l b₀).pair = v := by
    funext i
    change pairOf (S.at' l S.tH).2 i = v i
    rw [hH]
    exact pairOf_ofFn v i
  have hz := S.tm_z l b₀
  have hz₁ := S.tm_z₁ l b₀
  have hzΩ := S.z_mem hS hl
  have hex := S.good_exposed hS hl b₀
  change DonateHyp G (unifList q) S.a S.b S.DY (S.toMeeting l b₀).pair (S.toMeeting l b₀).z
    (S.toMeeting l b₀).z₁
  rw [hpair, hz]
  rw [hz₁] at hex ⊢
  refine donateHyp_of_good (q := q) (Hp := S.hUsers (S.at' l S.tD).1) (T := ∑ j, S.tcap j)
    (S.DY_disjoint hS) hS.ne ?_ ?_ ?_ ?_ ?_ hav.1 hav.2
  · intro i
    have hi := hgood i
    simp only [goodPairs, mem_filter] at hi ⊢
    obtain ⟨hd, t1, t2, -, t4⟩ := hi
    refine ⟨hd, t1, t2, ?_, ?_⟩
    · have := hex i
      rwa [hH, pairOf_ofFn] at this
    · unfold Test4 at t4 ⊢
      calc q * incidences G (S.DY i) (S.at' l S.tD).1 (S.hUsers (S.at' l S.tD).1) (v i)
          ≤ 128 * S.tcap i := t4
        _ ≤ 128 * ∑ j, S.tcap j :=
          Nat.mul_le_mul_left _ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i))
  · rw [← seqRecolor_of_length_le _ _ _ le_rfl]
    exact seqRecolor_mem (S.h1_nodup' l) hzΩ (S.h1_legal' hS hl) _
  · intro i w hw
    have hwH : w ∉ S.hset := fun h =>
      Finset.disjoint_left.mp (hS.island_off (S.don i)) hw (mem_union_right _ h)
    rw [overwrite_of_not_mem (fun h => hwH (S.h1_sub_hset (List.mem_toFinset.mp h)))]
  · intro i w _
    have hzw : (S.at' l S.tD).1 w ∈ unifList q w := ((mem_Ω_iff _ _ _).mp hzΩ).1 w
    have hd := (mem_filter.mp (hgood i)).1
    have haq := hS.aq
    have hbq := hS.bq
    simp only [donorPairs, mem_filter, mem_product, mem_sdiff, mem_range] at hd
    simp only [unifList, mem_range] at hzw ⊢
    unfold donorSwap
    simp only [Equiv.swap_apply_def]
    split_ifs <;> omega
  · intro w hw
    by_cases hw1 : w ∈ S.h1List l
    · rw [overwrite_of_mem (List.mem_toFinset.mpr hw1)]
      have h := S.h1_new hS hl hw1
      rw [hH] at h
      simp only [mem_union, mem_insert, mem_singleton, not_or] at h
      refine ⟨h.1.1, h.1.2, fun i => ⟨fun e => h.2 ?_, fun e => h.2 ?_⟩⟩
      · rw [e]
        exact (donorColors_ofFn v i).1
      · rw [e]
        exact (donorColors_ofFn v i).2
    · rw [overwrite_of_not_mem (fun h => hw1 (List.mem_toFinset.mp h))] at hw
      exact absurd rfl hw

private lemma tm_comp (l : List (State W)) (b₀ : Fin P.blocks) {k : ℕ} (hk : k ≤ S.m) :
    (S.toMeeting l b₀).comp k = (S.at' l (S.tC + k)).1 := by
  show (S.at' l (S.tC + min k S.m)).1 = _
  rw [Nat.min_eq_left hk]

private lemma comp_delete' (hS : S.Valid) (hl : l ∈ S.chain.runs 0 S.len S.init) {k : ℕ}
    (hk : k < S.m) {w : W}
    (hab : (S.at' l (S.tC + k + 1)).1 w = S.a ∨ (S.at' l (S.tC + k + 1)).1 w = S.b) :
    (S.at' l (S.tC + k + 1)).1 w = (S.at' l (S.tC + k)).1 w := by
  have hs := S.comp_step hS hl ⟨k, hk⟩
  simp only at hs
  by_cases h127 : 127 < (S.zA ⟨k, hk⟩).card + (S.zB ⟨k, hk⟩).card
  · have hc := mem_filter.mp (hs.1 h127)
    by_cases hwY : w ∈ S.Y ⟨k, hk⟩
    · have hX := S.island_before hS hl ⟨k, hk⟩ hwY
      simp only at hX
      rw [hX]
      rcases hab with ha | hb
      · have hR : w ∈ S.RA ⟨k, hk⟩ := by
          rw [← hc.2.2.1]
          exact mem_filter.mpr ⟨hwY, ha⟩
        have hz : w ∈ S.zA ⟨k, hk⟩ := retainedA_subset (G := islandGraph G (S.Y ⟨k, hk⟩)) _ _ hR
        rw [ha]
        exact (mem_filter.mp hz).2.symm
      · have hR : w ∈ S.RB ⟨k, hk⟩ := by
          rw [← hc.2.2.2]
          exact mem_filter.mpr ⟨hwY, hb⟩
        have hz : w ∈ S.zB ⟨k, hk⟩ := retainedB_subset (G := islandGraph G (S.Y ⟨k, hk⟩)) _ _ hR
        rw [hb]
        exact (mem_filter.mp hz).2.symm
    · exact hc.2.1 w hwY
  · rw [hs.2.1 h127]

/-- Every run of the route chain gives a valid meeting route. -/
theorem toMeeting_hyp (hS : S.Valid) (hc : P.Covers) (b₀ : Fin P.blocks)
    (hl : l ∈ S.chain.runs 0 S.len S.init) :
    MeetingHyp (S.toMeeting l b₀) (blockOwner P hc) := by
  refine
    { owner_mem := blockOwner_mem P hc
      opp := S.toMeeting_opp hS hl b₀
      single_nodup := hS.snodup
      single_legal := ?_
      single_off := ?_
      comp_start := ?_
      comp_walk := ?_
      comp_delete := ?_
      h1_nodup := S.h1_nodup' l
      h1_legal := ?_
      h1_off := fun v hv => S.h1_off' hS hl hv
      donate := S.toMeeting_donate hS hl b₀
      cover := ?_ }
  · change SeqLegal G (unifList q) S.sList (S.at' l S.tC).1
      (cleared S.bList (S.at' l S.nB).1 S.X)
    rw [← S.at_nB_eq hS hl]
    exact S.single_legal' hS hl
  · intro v hv
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
    have h := (mem_sdiff.mp (S.single_choice hS hl hk)).2
    simp only [mem_insert, mem_singleton, not_or] at h
    exact h
  · rw [S.tm_comp l b₀ (Nat.zero_le _), Nat.add_zero]
    change (S.at' l S.tC).1 = overwrite S.sList.toFinset (S.at' l S.tC).1
      (cleared S.bList (S.at' l S.nB).1 S.X)
    rw [← S.at_nB_eq hS hl]
    exact S.at_tC_eq hS hl
  · refine ⟨fun k hk => ?_, fun k hk w hw => ?_⟩
    · rw [S.tm_comp l b₀ hk]
      exact S.comp_mem hS hl k hk
    · change k < S.m at hk
      rw [S.tm_comp l b₀ (by omega : k + 1 ≤ S.m), S.tm_comp l b₀ hk.le, ← Nat.add_assoc]
      have hw' : w ∉ S.Y ⟨k, hk⟩ := by
        change w ∉ P.part (if h : k < S.m then S.isl ⟨k, h⟩ else b₀) at hw
        rw [dif_pos hk] at hw
        exact hw
      have hs := S.comp_step hS hl ⟨k, hk⟩
      simp only at hs
      by_cases h127 : 127 < (S.zA ⟨k, hk⟩).card + (S.zB ⟨k, hk⟩).card
      · exact (mem_filter.mp (hs.1 h127)).2.1 w hw'
      · rw [hs.2.1 h127]
  · intro k hk w hab
    change k < S.m at hk
    rw [S.tm_comp l b₀ (by omega : k + 1 ≤ S.m), ← Nat.add_assoc] at hab ⊢
    rw [S.tm_comp l b₀ hk.le]
    exact S.comp_delete' hS hl hk hab
  · change SeqLegal G (unifList q) (S.h1List l) (S.at' l S.tR).1 (S.toMeeting l b₀).z
    rw [S.tm_z l b₀]
    exact S.h1_legal' hS hl
  · intro v hv
    rcases hS.cover v hv with hs | ⟨i, hi⟩
    · exact Or.inl hs
    · right
      have hne : (S.zA i ∪ S.zB i).Nonempty := by
        refine ⟨v, ?_⟩
        rcases hS.uses v hv with ha | hb
        · exact mem_union_left _ (mem_filter.mpr ⟨hi, ha⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨hi, hb⟩)
      obtain ⟨j, hj⟩ := hS.donors_all i hne
      refine ⟨j, ?_⟩
      change v ∈ P.part (S.isl (S.don j))
      rw [hj]
      exact hi

/-- The opposite lift of a run is read from its boundary draws. -/
theorem dagger_boundary (hS : S.Valid) (hl : l ∈ S.chain.runs 0 S.len S.init)
    (b₀ : Fin P.blocks) {s : W} (hs : s ∈ S.bList) :
    (S.toMeeting l b₀).dagger s = (S.at' l S.nB).1 s := by
  exact opposite_on_boundary (S.toMeeting_opp hS hl b₀) hs

end Setup

end Endpoint.External.RouteModel
