import Endpoint.External.RouteExploreNumeric
import Endpoint.External.RouteScale
import Endpoint.External.DiscoveryIncidence

/-! # The donor-test inputs of the canonical route (`Setup.DonorInputs`)

Let `z` be the colouring of a run of the canonical route at the donor time `tD`
(after the boundary recolouring, the singleton moves and the compressions).

* `at_tD_users`: on the `k`-th discovered island the users of the pair in `z` are
  exactly the retained rows `R(Z_k)` of the original support (all users when there
  are at most `127`); `at_tD_off`: off the islands `z` agrees with `X` except at the
  moved singletons, which use colours off the pair;
* `guarded_sub`: the users protected by Test 3 at donor island `i` are retained users
  of later donor islands or original users in core blocks outside `U`;
* `hUsers_eq`: the users of `hset` in `z` are the original users of `H \ V_H`.

With the incidence order (`donOrd_few`), `explore:incidence` (`incidence_small`:
users of core blocks outside `U` send at most `q/100` edges to a discovered island)
and the fine scale `η ≤ 10⁻⁵` (`exterior_small`, `size_small`), every run satisfies
the donor inputs: `setupOf_donor`.
-/

open Finset ColoringFiveQuarters Endpoint.External.Route Endpoint.External.RouteModel
  Endpoint.External.Compression Endpoint.External.Discovery Endpoint.External.Fine
  Endpoint.External.RouteChain

noncomputable section

namespace Endpoint.External.RouteExplore

universe u

variable {W : Type u} [Fintype W] [LinearOrder W] {G : SimpleGraph W} [DecidableRel G.Adj]
  {q : ℕ} {E : Explorer G q} {K : Constants} {af : ℝ} {j : W} {X : W → ℕ} {T : Finset W}
  {forbid : W → Finset ℕ} {L : ℕ}

local notation "Sx" => setupOf E af j X T forbid

section Helpers

variable {P : BlockPartition G q} (S : Setup P) {l : List (State W)}

private theorem dn_card (hS : S.Valid) (i : Fin S.m) :
    (S.RA i).card + (S.RB i).card = min 127 ((S.zA i).card + (S.zB i).card) := by
  apply retained_card
  exact disjoint_left.mpr fun v h₁ h₂ =>
    hS.ne ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)

private theorem dn_limit (hS : S.Valid) (i : Fin S.m) : (S.RA i ∪ S.RB i).card ≤ 127 :=
  (card_union_le _ _).trans ((dn_card S hS i).trans_le (min_le_left _ _))

private theorem dn_small (hS : S.Valid) (i : Fin S.m)
    (hs : ¬ 127 < (S.zA i).card + (S.zB i).card) :
    S.RA i = S.zA i ∧ S.RB i = S.zB i := by
  have ha : S.RA i ⊆ S.zA i := retainedA_subset _ _
  have hb : S.RB i ⊆ S.zB i := retainedB_subset _ _
  have h := dn_card S hS i
  have := card_le_card ha
  have := card_le_card hb
  exact ⟨eq_of_subset_of_card_le ha (by omega), eq_of_subset_of_card_le hb (by omega)⟩

private theorem dn_step (hl : l ∈ S.chain.runs 0 S.tD S.init) {k : ℕ} (hk : k < S.tD) :
    S.at' l (k+1) ∈ S.opts k (S.at' l k) := by
  have h := S.chain.step_mem hl hk
  rw [Nat.zero_add] at h
  exact h

private theorem dn_clear (hl : l ∈ S.chain.runs 0 S.tD S.init) {k : ℕ}
    (hk : k < (S.bList ++ S.sList).length) :
    ∃ c : ℕ, c ≠ S.a ∧ c ≠ S.b ∧
      (S.at' l (k+1)).1 = recolor (S.at' l k).1 (S.bList ++ S.sList)[k] c := by
  have hk' : k < S.bList.length + S.sList.length := by simpa using hk
  have h := dn_step S hl (show k < S.tD by unfold Setup.tD Setup.tC Setup.nB; omega)
  by_cases hb : k < S.bList.length
  · rw [Setup.opts, dif_pos hb] at h
    obtain ⟨c, hc, he⟩ := mem_image.mp h
    simp only [clearChoices, mem_sdiff, mem_union, mem_insert, mem_singleton, not_or] at hc
    rw [List.getElem_append_left hb, ← he]
    exact ⟨c, hc.2.1.1.1, hc.2.1.1.2, rfl⟩
  · have hs : k - S.bList.length < S.sList.length := by omega
    rw [Setup.opts, dif_neg hb, dif_pos hs] at h
    obtain ⟨c, hc, he⟩ := mem_image.mp h
    simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hc
    rw [List.getElem_append_right (le_of_not_gt hb), ← he]
    exact ⟨c, hc.2.1, hc.2.2, rfl⟩

private theorem dn_cleared (hl : l ∈ S.chain.runs 0 S.tD S.init) (w : W) :
    ((S.at' l S.tC).1 w = S.a ∨ (S.at' l S.tC).1 w = S.b) ↔
      (S.X w = S.a ∨ S.X w = S.b) ∧ w ∉ S.bList ∧ w ∉ S.sList := by
  let L := S.bList ++ S.sList
  have aux (k : ℕ) (hk : k ≤ L.length) :
      ((S.at' l k).1 w = S.a ∨ (S.at' l k).1 w = S.b) ↔
        (S.X w = S.a ∨ S.X w = S.b) ∧ w ∉ L.take k := by
    induction k with
    | zero => simp [Setup.at', RouteChain.UChain.stateAt_zero, Setup.init]
    | succ k ih =>
      have hk' : k < L.length := hk
      obtain ⟨c,ha,hb,he⟩ := dn_clear S hl hk'
      rw [he, List.take_add_one, List.getElem?_eq_getElem hk', Option.toList_some,
        List.mem_append, List.mem_singleton]
      by_cases hw : w = L[k]
      · simp [recolor, show w = (S.bList ++ S.sList)[k] from hw, ha, hb, L]
      · rw [recolor, Function.update_of_ne (show w ≠ (S.bList ++ S.sList)[k] from hw)]
        simpa [hw] using ih hk'.le
  have hx := aux L.length le_rfl
  rw [List.take_length] at hx
  simpa [L, Setup.tC, Setup.nB, not_or] using hx

private theorem dn_draw (hl : l ∈ S.chain.runs 0 S.tD S.init) (i : Fin S.m) :
    ((S.at' l (S.tC + i + 1)).1 ∈ completions G (unifList q) (S.Y i) S.a S.b
        (S.at' l (S.tC + i)).1 (S.RA i) (S.RB i)) ∨
    (¬ 127 < (S.zA i).card + (S.zB i).card ∧
      S.at' l (S.tC + i + 1) = S.at' l (S.tC + i)) := by
  have h := dn_step S hl (show S.tC + i < S.tD by unfold Setup.tD; omega)
  have hc : S.tC = S.bList.length + S.sList.length := rfl
  have h₁ : ¬ S.tC + i < S.bList.length := by omega
  have h₂ : ¬ S.tC + i - S.bList.length < S.sList.length := by omega
  have h₃ : S.tC + i - S.tC < S.m := by simp
  have he : (⟨S.tC + i - S.tC, h₃⟩ : Fin S.m) = i := Fin.ext (by simp)
  rw [Setup.opts, dif_neg h₁, dif_neg h₂, dif_pos h₃, he] at h
  split at h
  · obtain ⟨y, hy, he'⟩ := mem_image.mp h
    rw [← he']
    exact Or.inl hy
  · exact Or.inr ⟨‹_›, mem_singleton.mp h⟩

private theorem dn_off (hl : l ∈ S.chain.runs 0 S.tD S.init) (i : Fin S.m)
    {w : W} (hw : w ∉ S.Y i) :
    (S.at' l (S.tC + i + 1)).1 w = (S.at' l (S.tC + i)).1 w := by
  rcases dn_draw S hl i with h | h
  · exact (mem_filter.mp h).2.1 w hw
  · rw [h.2]

private theorem dn_separate (hS : S.Valid) (i : Fin S.m) {w : W} (hw : w ∈ S.Y i) :
    w ∉ S.bList ∧ w ∉ S.sList := by
  have h := disjoint_left.mp (hS.island_off i) hw
  simp only [mem_union, List.mem_toFinset, not_or] at h
  exact h.1

private theorem dn_on (hS : S.Valid) (hl : l ∈ S.chain.runs 0 S.tD S.init)
    (i : Fin S.m) {w : W} (hw : w ∈ S.Y i) (k : ℕ) (hk : k ≤ S.m) :
    ((S.at' l (S.tC + k)).1 w = S.a ∨ (S.at' l (S.tC + k)).1 w = S.b) ↔
      if i.val < k then w ∈ S.RA i ∪ S.RB i else S.X w = S.a ∨ S.X w = S.b := by
  induction k with
  | zero =>
    rw [Nat.add_zero, if_neg (Nat.not_lt_zero _), dn_cleared S hl]
    exact ⟨And.left, fun h => ⟨h, dn_separate S hS i hw⟩⟩
  | succ k ih =>
    let j : Fin S.m := ⟨k,hk⟩
    have hprev := ih (Nat.le_of_succ_le hk)
    rw [← Nat.add_assoc]
    by_cases he : i = j
    · subst i
      rw [if_pos (show j.val < k + 1 from Nat.lt_succ_self _)]
      rcases dn_draw S hl j with h | ⟨hs, he⟩
      · obtain ⟨_,_,ha,hb⟩ := mem_filter.mp h
        rw [← ha, ← hb]
        simp only [mem_union, mem_filter, hw, true_and]
        rfl
      · obtain ⟨ha,hb⟩ := dn_small S hS j hs
        rw [if_neg (show ¬ j.val < k from lt_irrefl k)] at hprev
        change S.at' l (S.tC + k + 1) = S.at' l (S.tC + k) at he
        rw [he,hprev,ha,hb]
        simp only [Setup.zA,Setup.zB,mem_union,mem_filter,hw,true_and]
    · have hne : i.val ≠ k := fun hv => he (Fin.ext hv)
      have hoff : w ∉ S.Y j := disjoint_left.mp (P.disjoint _ _ (hS.isl_inj.ne he)) hw
      have heq := dn_off S hl j hoff
      change (S.at' l (S.tC + k + 1)).1 w = (S.at' l (S.tC + k)).1 w at heq
      rw [heq]
      by_cases h : i.val < k
      · rw [if_pos (show i.val < k + 1 by omega)]
        rw [if_pos h] at hprev
        exact hprev
      · rw [if_neg (show ¬ i.val < k + 1 by omega)]
        rw [if_neg h] at hprev
        exact hprev

/-- At the donor draw the pair users on a discovered island are its retained rows. -/
private theorem dn_support (hS : S.Valid) (hl : l ∈ S.chain.runs 0 S.tD S.init) (i : Fin S.m) :
    ((S.Y i).filter fun w => (S.at' l S.tD).1 w = S.a ∨ (S.at' l S.tD).1 w = S.b) =
      S.RA i ∪ S.RB i := by
  ext w
  rw [mem_filter]
  by_cases hw : w ∈ S.Y i
  · rw [Setup.tD, dn_on S hS hl i hw S.m le_rfl, if_pos i.isLt, and_iff_right hw]
  · have ha : S.RA i ⊆ S.zA i := retainedA_subset _ _
    have hb : S.RB i ⊆ S.zB i := retainedB_subset _ _
    have he : S.RA i ∪ S.RB i ⊆ S.Y i :=
      union_subset (ha.trans (filter_subset _ _)) (hb.trans (filter_subset _ _))
    simp only [hw, false_and, false_iff]
    exact fun h => hw (he h)

/-- Off the islands the colouring at the donor draw is the colouring after the
singleton stage. -/
private theorem dn_offAll (hl : l ∈ S.chain.runs 0 S.tD S.init) {w : W} (hy : ∀ i, w ∉ S.Y i) :
    (S.at' l S.tD).1 w = (S.at' l S.tC).1 w := by
  have he (k : ℕ) (hk : k ≤ S.m) : (S.at' l (S.tC + k)).1 w = (S.at' l S.tC).1 w := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← Nat.add_assoc]
      exact (dn_off S hl ⟨k,hk⟩ (w := w) (hy _)).trans (ih (Nat.le_of_succ_le hk))
  exact he S.m le_rfl

/-- No new pair users appear before the donor draw, and the singletons have moved off
the pair. -/
private theorem dn_user (hS : S.Valid) (hl : l ∈ S.chain.runs 0 S.tD S.init)
    (w : W) (hw : (S.at' l S.tD).1 w = S.a ∨ (S.at' l S.tD).1 w = S.b) :
    (S.X w = S.a ∨ S.X w = S.b) ∧ w ∉ S.bList ∧ w ∉ S.sList := by
  by_cases hy : ∃ i, w ∈ S.Y i
  · obtain ⟨i,hi⟩ := hy
    refine ⟨?_, dn_separate S hS i hi⟩
    have ha : S.RA i ⊆ S.zA i := retainedA_subset _ _
    have hb : S.RB i ⊆ S.zB i := retainedB_subset _ _
    have h : w ∈ S.RA i ∪ S.RB i := by
      rw [← dn_support S hS hl i]
      exact mem_filter.mpr ⟨hi,hw⟩
    exact (mem_union.mp h).imp (fun h => (mem_filter.mp (ha h)).2)
      (fun h => (mem_filter.mp (hb h)).2)
  · rw [dn_offAll S hl (fun i h => hy ⟨i, h⟩)] at hw
    exact (dn_cleared S hl w).mp hw

/-- A site off the islands and off the singleton lists keeps its original colour. -/
private theorem dn_fixed (hl : l ∈ S.chain.runs 0 S.tD S.init) {w : W}
    (hb : w ∉ S.bList) (hs : w ∉ S.sList) (hy : ∀ i, w ∉ S.Y i) :
    (S.at' l S.tD).1 w = S.X w := by
  rw [dn_offAll S hl hy]
  have hL : w ∉ S.bList ++ S.sList := by simp [hb, hs]
  have aux : ∀ k ≤ (S.bList ++ S.sList).length, (S.at' l k).1 w = S.X w := by
    intro k
    induction k with
    | zero => intro _; simp [Setup.at', RouteChain.UChain.stateAt_zero, Setup.init]
    | succ k ih =>
      intro hk
      obtain ⟨c, -, -, he⟩ := dn_clear S hl (k := k) (by omega)
      have hne : w ≠ (S.bList ++ S.sList)[k] := fun h => hL (h ▸ List.getElem_mem _)
      rw [he, recolor, Function.update_of_ne hne]
      exact ih (by omega)
  have := aux (S.bList ++ S.sList).length le_rfl
  simpa [Setup.tC, Setup.nB] using this

/-- Double counting of the edges between two sets. -/
private theorem dn_dc (A B : Finset W) :
    ∑ u ∈ A, (G.neighborFinset u ∩ B).card = ∑ s ∈ B, (G.neighborFinset s ∩ A).card := by
  have h : ∀ (A B : Finset W) (u : W),
      (G.neighborFinset u ∩ B).card = ∑ s ∈ B, if G.Adj u s then 1 else 0 := by
    intro A B u
    rw [sum_boole]
    congr 1
    ext s
    simp [SimpleGraph.mem_neighborFinset, and_comm]
  simp_rw [h A B, h B A]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => sum_congr rfl fun u _ => ?_
  simp [G.adj_comm]

omit [Fintype W] in
/-- A sum over a union of sets is at most the sum of the sums. -/
private theorem dn_sum_biUnion {ι : Type*} [DecidableEq ι] (s : Finset ι) (t : ι → Finset W)
    (f : W → ℕ) : ∑ w ∈ s.biUnion t, f w ≤ ∑ i ∈ s, ∑ w ∈ t i, f w := by
  refine Finset.induction_on s (by simp) ?_
  intro a s ha ih
  rw [biUnion_insert, sum_insert ha]
  calc ∑ w ∈ t a ∪ s.biUnion t, f w
      ≤ ∑ w ∈ t a ∪ s.biUnion t, f w + ∑ w ∈ t a ∩ s.biUnion t, f w := Nat.le_add_right _ _
    _ = ∑ w ∈ t a, f w + ∑ w ∈ s.biUnion t, f w := sum_union_inter
    _ ≤ ∑ w ∈ t a, f w + ∑ i ∈ s, ∑ w ∈ t i, f w := Nat.add_le_add_left ih _

end Helpers

/-- On each discovered island the users at time `tD` are the retained rows. -/
theorem at_tD_users (hX : X ∈ Ω G (unifList q)) (ha : E.a < q) (hb : E.b < q)
    (hT : TreeHyp E j X T) {l : List (State W)} (hl : l ∈ (Sx).chain.runs 0 (Sx).tD (Sx).init)
    (k : Fin (disc E X j).card) :
    (E.F.Y (discIdx E X j k)).filter (fun v => ((Sx).at' l (Sx).tD).1 v = E.a ∨
        ((Sx).at' l (Sx).tD).1 v = E.b) = keptRows E (E.F.Y (discIdx E X j k)) X := by
  have hS := setupOf_valid (af := af) forbid hX ha hb hT
  have h := dn_support _ hS hl k
  rw [← setupOf_Y E af j X T forbid k]
  exact h

/-- Off the islands, the colouring at time `tD` is `X` except at the moved singletons,
which carry colours off the pair. -/
theorem at_tD_off (hX : X ∈ Ω G (unifList q)) (ha : E.a < q) (hb : E.b < q)
    (hT : TreeHyp E j X T) {l : List (State W)} (hl : l ∈ (Sx).chain.runs 0 (Sx).tD (Sx).init)
    {v : W} (hv : ∀ i, v ∉ E.F.Y i) :
    (v ∈ (Sx).bList.toFinset ∪ (Sx).sList.toFinset →
        ((Sx).at' l (Sx).tD).1 v ≠ E.a ∧ ((Sx).at' l (Sx).tD).1 v ≠ E.b) ∧
      (v ∉ (Sx).bList.toFinset ∪ (Sx).sList.toFinset → ((Sx).at' l (Sx).tD).1 v = X v) := by
  have hS := setupOf_valid (af := af) forbid hX ha hb hT
  refine ⟨fun hv' => ?_, fun hv' => ?_⟩
  · by_contra hc
    rw [not_and_or, not_not, not_not] at hc
    obtain ⟨-, h1, h2⟩ := dn_user _ hS hl v hc
    simp only [mem_union, List.mem_toFinset] at hv'
    tauto
  · simp only [mem_union, List.mem_toFinset, not_or] at hv'
    refine dn_fixed _ hl hv'.1 hv'.2 fun i => ?_
    rw [setupOf_Y E af j X T forbid i]
    exact hv _

/-- The users protected by Test 3 at donor island `i`. -/
theorem guarded_sub (hX : X ∈ Ω G (unifList q)) (ha : E.a < q) (hb : E.b < q)
    (hT : TreeHyp E j X T) {l : List (State W)} (hl : l ∈ (Sx).chain.runs 0 (Sx).tD (Sx).init)
    (i : Fin (Sx).m') :
    (Sx).guarded ((Sx).at' l (Sx).tD).1 i ⊆
      ((univ.filter fun i' => i < i').biUnion fun i' => donU E X j (donOrd E X j i')) ∪
        E.core.filter fun v => E.blk v ∉ E.U X j ∧ E.IsUser X v := by
  have hS := setupOf_valid (af := af) forbid hX ha hb hT
  have hsing := TreeHyp.singles_eq (af := af) forbid hT
  intro w hw
  simp only [Setup.guarded, mem_filter, mem_univ, true_and] at hw
  obtain ⟨hwi, hwz, hwlt, hwh⟩ := hw
  by_cases hy : ∃ k : Fin (disc E X j).card, w ∈ E.F.Y (discIdx E X j k)
  · obtain ⟨k, hk⟩ := hy
    have hk' : w ∈ (Sx).Y k := by rw [setupOf_Y E af j X T forbid k]; exact hk
    have hR : w ∈ (Sx).RA k ∪ (Sx).RB k := by
      rw [← dn_support _ hS hl k]; exact mem_filter.mpr ⟨hk', hwz⟩
    have hne : ((Sx).zA k ∪ (Sx).zB k).Nonempty := by
      refine ⟨w, ?_⟩
      rcases mem_union.mp hR with h | h
      · exact mem_union_left _ (retainedA_subset _ _ h)
      · exact mem_union_right _ (retainedB_subset _ _ h)
    obtain ⟨i', hi'⟩ := hS.donors_all k hne
    have hwD : w ∈ (Sx).DY i' := by
      show w ∈ (Sx).Y ((Sx).don i')
      rw [hi']
      exact hk'
    have hlt : i < i' := by
      rcases lt_trichotomy i i' with h | h | h
      · exact h
      · exact absurd (h ▸ hwD) hwi
      · exact absurd hwD (hwlt i' h)
    apply mem_union_left
    refine mem_biUnion.mpr ⟨i', mem_filter.mpr ⟨mem_univ _, hlt⟩, ?_⟩
    have hkr := at_tD_users hX ha hb hT hl ((Sx).don i')
    change w ∈ keptRows E (E.F.Y (discIdx E X j ((Sx).don i'))) X
    rw [← hkr]
    refine mem_filter.mpr ⟨?_, hwz⟩
    rw [hi']
    exact hk
  · push Not at hy
    obtain ⟨hXw, hwb, hws⟩ := dn_user _ hS hl w hwz
    have hnS : w ∉ (E.RU X j ∪ E.H0 X j af) ∩ E.F.S := by
      rw [← hsing]
      simp [hwb, hws]
    have hU : E.IsUser X w := hXw
    have hcore : w ∈ E.core := by
      by_contra hc
      have hH : w ∈ E.H := by simpa [Explorer.core] using hc
      have hVH : w ∈ E.VH X j af := by
        by_contra hv
        exact hwh (mem_sdiff.mpr ⟨hH, hv⟩)
      have hHS : w ∈ E.F.S := by
        simp only [Explorer.H, mem_sdiff] at hH
        exact hH.1
      exact hnS (mem_inter.mpr ⟨mem_union_right _ (mem_filter.mpr ⟨hVH, hU⟩), hHS⟩)
    apply mem_union_right
    refine mem_filter.mpr ⟨hcore, ?_, hU⟩
    intro hbU
    have hRU : w ∈ E.RU X j :=
      mem_biUnion.mpr ⟨E.blk w, hbU, mem_filter.mpr ⟨(E.blk_mem hcore).2, hU⟩⟩
    rcases E.F.cover w with hS' | ⟨i0, hi0⟩
    · exact hnS (mem_inter.mpr ⟨mem_union_left _ hRU, hS'⟩)
    · have hblk : E.blk w = Sum.inl i0 :=
        E.blk_eq (by simp [Explorer.coreBlocks]) (show w ∈ E.sb i0 from mem_union_left _ hi0)
      rw [hblk] at hbU
      have hd : i0 ∈ disc E X j := mem_filter.mpr ⟨mem_univ _, hbU⟩
      have hr : i0 ∈ Set.range (discIdx E X j) := by
        rw [discIdx, Finset.range_orderEmbOfFin]
        exact hd
      obtain ⟨k, hk⟩ := hr
      exact hy k (hk ▸ hi0)

/-- The users of `hset` at time `tD` are the original users of `H \ V_H`. -/
theorem hUsers_eq (hX : X ∈ Ω G (unifList q)) (ha : E.a < q) (hb : E.b < q)
    (hT : TreeHyp E j X T) {l : List (State W)} (hl : l ∈ (Sx).chain.runs 0 (Sx).tD (Sx).init) :
    (Sx).hUsers ((Sx).at' l (Sx).tD).1 = (E.H \ E.VH X j af).filter (E.IsUser X) := by
  have hS := setupOf_valid (af := af) forbid hX ha hb hT
  have hsing := TreeHyp.singles_eq (af := af) forbid hT
  have hjc : j ∈ E.core := hT.core hT.mark
  have hz : ∀ s ∈ (Sx).hset, ((Sx).at' l (Sx).tD).1 s = X s := by
    intro s hs
    have hs' : s ∈ E.H \ E.VH X j af := hs
    obtain ⟨hH, hV⟩ := mem_sdiff.mp hs'
    have hnot : s ∉ (Sx).bList.toFinset ∪ (Sx).sList.toFinset := by
      rw [hsing]
      intro hm
      rcases mem_union.mp (mem_inter.mp hm).1 with hR | h0
      · obtain ⟨β, hβ, hsβ⟩ := mem_biUnion.mp hR
        have hβc := E.found_core X hjc β (List.mem_toFinset.mp hβ)
        have hc := E.bset_core hβc (mem_filter.mp hsβ).1
        simp only [Explorer.core, mem_sdiff, mem_univ, true_and] at hc
        exact hc hH
      · exact hV (mem_filter.mp h0).1
    simp only [mem_union, List.mem_toFinset, not_or] at hnot
    refine dn_fixed _ hl hnot.1 hnot.2 fun k hk => ?_
    exact disjoint_left.mp (hS.island_off k) hk (mem_union_right _ hs)
  unfold Setup.hUsers
  exact Finset.filter_congr fun s hs => by rw [hz s hs]; rfl

/-- The donor inputs of every run of the canonical route. -/
theorem setupOf_donor (hK : Choice E K) (hX : X ∈ Ω G (unifList q)) (ha : E.a < q)
    (hb : E.b < q) (hT : TreeHyp E j X T) (hj : E.IsUser X j)
    (hη : E.F.η ≤ 1 / 100000) (hq : 10000 ≤ q) :
    ∀ l ∈ (setupOf E K.af j X T forbid).chain.runs 0 (setupOf E K.af j X T forbid).tD
        (setupOf E K.af j X T forbid).init,
      (setupOf E K.af j X T forbid).DonorInputs
        ((setupOf E K.af j X T forbid).at' l (setupOf E K.af j X T forbid).tD).1 := by
  intro l hl
  have hS := setupOf_valid (af := K.af) forbid hX ha hb hT
  have hDY : ∀ i, (setupOf E K.af j X T forbid).DY i =
      E.F.Y (discIdx E X j (donIdx E X j (donOrd E X j i))) :=
    fun i => setupOf_Y E K.af j X T forbid _
  have hext : ∀ i, ∀ y ∈ E.F.Y i,
      ((G.neighborFinset y).filter fun w => w ∉ E.F.Y i).card ≤ q / 100000 := by
    intro i y hy
    have := exterior_small E.F hη i hy
    omega
  have hfew := donOrd_few E j X hext
  refine ⟨hq, fun i => ?_, fun i => ?_, ⟨q / 100000, by omega, fun i u hu => ?_⟩,
    fun i => ?_, fun i => ?_⟩
  · rw [hDY]
    exact size_small _ _
  · rw [show (setupOf E K.af j X T forbid).DY i =
        (setupOf E K.af j X T forbid).Y ((setupOf E K.af j X T forbid).don i) from rfl,
      dn_support _ hS hl]
    exact dn_limit _ hS _
  · rw [hDY] at hu ⊢
    exact hext _ u hu
  · -- Test 3: few protected users next to the island
    have hsub := guarded_sub hX ha hb hT hl i
    set z := ((setupOf E K.af j X T forbid).at' l (setupOf E K.af j X T forbid).tD).1 with hz
    set i0 := discIdx E X j (donIdx E X j (donOrd E X j i)) with hi0
    set Ag := (univ.filter fun i' => i < i').biUnion fun i' => donU E X j (donOrd E X j i')
      with hAg
    set Bg := E.core.filter fun v => E.blk v ∉ E.U X j ∧ E.IsUser X v with hBg
    have h1 : (((setupOf E K.af j X T forbid).DY i).filter fun u =>
        ∃ w ∈ (setupOf E K.af j X T forbid).guarded z i, G.Adj u w).card ≤
        ∑ w ∈ Ag ∪ Bg, (G.neighborFinset w ∩ E.F.Y i0).card := by
      refine le_trans (card_le_card ?_) card_biUnion_le
      intro u hu
      rw [mem_filter] at hu
      obtain ⟨hu1, w, hw, hadj⟩ := hu
      rw [hDY] at hu1
      exact mem_biUnion.mpr ⟨w, hsub hw,
        mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj.symm, hu1⟩⟩
    have h2 : ∑ w ∈ Ag ∪ Bg, (G.neighborFinset w ∩ E.F.Y i0).card ≤
        ∑ w ∈ Ag, (G.neighborFinset w ∩ E.F.Y i0).card +
          ∑ w ∈ Bg, (G.neighborFinset w ∩ E.F.Y i0).card := by
      rw [← sum_union_inter]
      exact Nat.le_add_right _ _
    have h3 : ∑ w ∈ Ag, (G.neighborFinset w ∩ E.F.Y i0).card ≤ 127 * (q / 100000) := by
      refine le_trans ?_ (hfew i)
      exact dn_sum_biUnion _ _ _
    have h4 : ((∑ w ∈ Bg, (G.neighborFinset w ∩ E.F.Y i0).card : ℕ) : ℝ) ≤ q / 100 := by
      have hi0U : Sum.inl i0 ∈ E.U X j :=
        (mem_filter.mp (Finset.orderEmbOfFin_mem (disc E X j) rfl _)).2
      have := E.incidence_small X i0 hi0U hK.incid
      push_cast
      exact this
    have e1 : (q / 100000) * 100000 ≤ q := Nat.div_mul_le_self q 100000
    have e1' : (((q / 100000 : ℕ) : ℝ)) * 100000 ≤ q := by exact_mod_cast e1
    set c := (((setupOf E K.af j X T forbid).DY i).filter fun u =>
        ∃ w ∈ (setupOf E K.af j X T forbid).guarded z i, G.Adj u w).card with hc
    set n1 := ∑ w ∈ Ag, (G.neighborFinset w ∩ E.F.Y i0).card
    set n2 := ∑ w ∈ Bg, (G.neighborFinset w ∩ E.F.Y i0).card
    have hc' : (c : ℝ) ≤ n1 + n2 := by exact_mod_cast h1.trans h2
    have h3' : (n1 : ℝ) ≤ 127 * ((q / 100000 : ℕ) : ℝ) := by exact_mod_cast h3
    have hfin : (50 * c : ℝ) ≤ q := by nlinarith
    exact_mod_cast hfin
  · -- Test 4: the cap
    rw [hUsers_eq hX ha hb hT hl, hDY, dn_dc]
    show _ ≤ ∑ s ∈ E.H with E.IsUser X s, E.d _ s
    unfold Explorer.d degIn
    exact sum_le_sum_of_subset (filter_subset_filter _ sdiff_subset)

end Endpoint.External.RouteExplore
