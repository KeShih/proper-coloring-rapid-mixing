import Endpoint.External.DiscoveryGrowth
import Endpoint.External.DiscoveryLeaves
import Endpoint.External.DiscoveryShadow

/-! # The joint product bound for one discovery record (Step 3 of `explore:tail`)

`SupportBound E ν' D₀ C_rel C C_H` is the bound `eq:support` of Proposition
`support:joint` (Section 9) for the pair `(a, b)` and the subprobability `ν'`:
for every set `I` of islands with exact labelled supports `z_i` and every
set `F ⊆ S` of singletons with prescribed colours in `p`,
`ν'(Z_i = z_i (i ∈ I), X_s = x_s (s ∈ F)) ≤ Π_{i ∈ I} D₀ w_i(z_i)
Π_{s ∈ F ∩ B_low} C/(γ_s q) Π_{s ∈ F \ B_low} C_H/q`.
It is the only input from Section 9 and enters the tail lemma as a hypothesis.

For a complete record `r`, the exterior blocks are the undiscovered islands
and the singletons of `H` (`ext r`); their labels are `extLabel` (exact
supports on islands, the colour class at a singleton) with weights
`extWeight` (`D₀ w_i`, resp. `C_H/q` for a user label and `1` for absence).
`joint_record` derives, from `eq:support`, the joint bound of
`Endpoint.Explore.Joint` on the colourings with record `r`, with base
`Bnodes r`, the product bound of the discovered blocks. Absences at
singletons, the satellites without users and all failed tests are dropped.
-/

open Finset ColoringFiveQuarters

namespace Endpoint.External.Discovery

open Endpoint.External.Fine Endpoint.Explore

variable {W : Type*} [Fintype W] [DecidableEq W]

namespace Explorer

variable {G : SimpleGraph W} [DecidableRel G.Adj] {q : ℕ} (E : Explorer G q)

/-- `eq:support` for the pair `(a, b)` and the subprobability `ν'`. -/
def SupportBound (ν' : (W → ℕ) → ℝ) (D0 Crel Clow CH : ℝ) : Prop :=
  ∀ (I : Finset (Fin E.F.N)) (z : Fin E.F.N → Finset W × Finset W) (Fs : Finset W)
    (c : W → ℕ), Fs ⊆ E.F.S → (∀ s ∈ Fs, c s = E.a ∨ c s = E.b) →
    ∑ x ∈ Ω G (unifList q) with
        (∀ i ∈ I, ((E.F.Y i).filter (x · = E.a), (E.F.Y i).filter (x · = E.b)) = z i) ∧
          ∀ s ∈ Fs, x s = c s,
      ν' x ≤
    (∏ i ∈ I, D0 * islandWeight G q Crel (E.F.Y i) (z i)) *
      (∏ s ∈ Fs with s ∈ E.low, Clow / (E.F.gamma s * q)) * ∏ s ∈ Fs with s ∉ E.low, CH / q

/-- The label of an exterior block: the exact support on an island, the colour
class at a singleton. -/
def extLabel : Fin E.F.N ⊕ W → (W → ℕ) → Finset W × Finset W
  | Sum.inl i, x => ((E.F.Y i).filter (x · = E.a), (E.F.Y i).filter (x · = E.b))
  | Sum.inr s, x => (({s} : Finset W).filter (x · = E.a), ({s} : Finset W).filter (x · = E.b))

/-- The weights of exterior labels. -/
noncomputable def extWeight (K : Constants) : Fin E.F.N ⊕ W → Finset W × Finset W → ℝ
  | Sum.inl i, z => K.D0 * islandWeight G q K.Crel (E.F.Y i) z
  | Sum.inr s, z =>
    if z = (∅, ∅) then 1 else if z = ({s}, ∅) ∨ z = (∅, {s}) then K.CH / q else 0

/-- The exterior blocks of a record: undiscovered islands and the singletons of `H`. -/
noncomputable def ext (r : Record E.F.N W) : Finset (Fin E.F.N ⊕ W) :=
  (univ.filter fun i => Sum.inl i ∉ (r.nodes.map Prod.fst).toFinset).disjSum E.H

variable {E}

theorem extWeight_nonneg {K : Constants} (hK : Choice E K) (β : Fin E.F.N ⊕ W)
    (z : Finset W × Finset W) : 0 ≤ E.extWeight K β z := by
  rcases β with i | s
  · exact mul_nonneg hK.D0pos.le (islandWeight_nonneg hK.Crel _ _)
  · simp only [extWeight]
    split_ifs
    · exact zero_le_one
    · exact div_nonneg hK.CH.le (Nat.cast_nonneg q)
    · exact le_rfl

omit [Fintype W] [DecidableEq W] in
/-- A colouring with the same `a`- and `b`-classes as `X` at a user of `X` agrees with `X`. -/
private lemma eq_of_classes {a b : ℕ} {x X : W → ℕ} {v : W} (h1 : x v = a ↔ X v = a)
    (h2 : x v = b ↔ X v = b) (hX : X v = a ∨ X v = b) : x v = X v := by
  rcases hX with h | h
  · rw [h]; exact h1.mpr h
  · rw [h]; exact h2.mpr h

private lemma low_sub_S' : E.low ⊆ E.F.S := filter_subset _ _

private lemma sat_sub_low' (i : Fin E.F.N) : E.sat i ⊆ E.low := filter_subset _ _

private lemma O_sub_low' : E.O ⊆ E.low := filter_subset _ _

private lemma nodes_fst (X : W → ℕ) (j : W) :
    (E.fullRecord X j).nodes.map Prod.fst = E.found X j := by
  simp [fullRecord, List.map_map, Function.comp_def]

private lemma label_of_record {X x : W → ℕ} {j : W} (h : E.fullRecord x j = E.fullRecord X j)
    {β : Fin E.F.N ⊕ W} (hβ : β ∈ E.found X j) : E.label x β = E.label X β := by
  have hn := congrArg Record.nodes h
  simp only [fullRecord] at hn
  have hm : (β, E.label X β) ∈ (E.found x j).map (fun β => (β, E.label x β)) := by
    rw [hn]; exact List.mem_map_of_mem hβ
  obtain ⟨β', -, he⟩ := List.mem_map.mp hm
  rw [Prod.mk.injEq] at he
  obtain ⟨rfl, he⟩ := he
  exact he

private lemma classes_of_record {X x : W → ℕ} {j : W} (h : E.fullRecord x j = E.fullRecord X j)
    {β : Fin E.F.N ⊕ W} (hβ : β ∈ E.found X j) {v : W} (hv : v ∈ E.bset β) :
    (x v = E.a ↔ X v = E.a) ∧ (x v = E.b ↔ X v = E.b) := by
  have hl := label_of_record h hβ
  simp only [label, Prod.mk.injEq] at hl
  have h1 := Finset.ext_iff.mp hl.1 v
  have h2 := Finset.ext_iff.mp hl.2 v
  simp only [mem_filter, hv, true_and] at h1 h2
  exact ⟨h1, h2⟩

private lemma Bnodes_full (K : Constants) (X : W → ℕ) (j : W) :
    E.Bnodes K (E.fullRecord X j) = ∏ β ∈ (E.found X j).toFinset, E.wtB K β (E.label X β) := by
  rw [List.prod_toFinset _ (E.found_nodup X j)]
  simp [Bnodes, fullRecord, List.map_map, Function.comp_def]

private lemma wtB_inl (K : Constants) (X : W → ℕ) (i : Fin E.F.N) :
    E.wtB K (Sum.inl i) (E.label X (Sum.inl i)) =
      K.D0 * islandWeight G q K.Crel (E.F.Y i)
          ((E.F.Y i).filter (X · = E.a), (E.F.Y i).filter (X · = E.b)) *
        ∏ s ∈ rows (E.label X (Sum.inl i)) \ E.F.Y i, E.cs K s := by
  have hY : E.F.Y i ⊆ E.sb i := subset_union_left
  have hd : Disjoint ((E.sb i).filter (X · = E.a)) ((E.sb i).filter (X · = E.b)) :=
    disjoint_filter.mpr fun v _ h1 h2 => E.ne (h1.symm.trans h2)
  have hp : ((E.label X (Sum.inl i)).1 ∩ E.F.Y i, (E.label X (Sum.inl i)).2 ∩ E.F.Y i) =
      ((E.F.Y i).filter (X · = E.a), (E.F.Y i).filter (X · = E.b)) := by
    simp only [label, bset]
    ext v <;> simp only [mem_inter, mem_filter] <;>
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hY h.1, h.2⟩, h.1⟩⟩
  have hc : (E.label X (Sum.inl i)).1 ⊆ E.sb i ∧ (E.label X (Sum.inl i)).2 ⊆ E.sb i ∧
      Disjoint (E.label X (Sum.inl i)).1 (E.label X (Sum.inl i)).2 :=
    ⟨filter_subset _ _, filter_subset _ _, hd⟩
  rw [wtB, if_pos hc, hp]

private lemma wtB_inr {K : Constants} {X : W → ℕ} {s : W} (hs : E.IsUser X s) :
    E.wtB K (Sum.inr s) (E.label X (Sum.inr s)) = E.cs K s := by
  unfold IsUser at hs
  have hne := E.ne
  rcases hs with h | h
  · simp [wtB, label, bset, filter_singleton, h, hne]
  · simp [wtB, label, bset, filter_singleton, h, hne.symm]

private lemma extWeight_inr (K : Constants) (X : W → ℕ) (s : W) :
    E.extWeight K (Sum.inr s) (E.extLabel (Sum.inr s) X) =
      if E.IsUser X s then K.CH / q else 1 := by
  unfold IsUser
  have hne := E.ne
  by_cases ha : X s = E.a
  · simp [extWeight, extLabel, filter_singleton, ha, hne]
  · by_cases hb : X s = E.b
    · simp [extWeight, extLabel, filter_singleton, hb, hne.symm]
    · simp [extWeight, extLabel, filter_singleton, ha, hb]

/-- The joint bound at the actual labels of one colouring `X` with record `r`. -/
private lemma joint_main {K : Constants} {j : W} (hj : j ∈ E.core)
    {ν' : (W → ℕ) → ℝ} (hν' : ∀ x, 0 ≤ ν' x)
    (hsupp : E.SupportBound ν' K.D0 K.Crel K.Clow K.CH) {X : W → ℕ} (hX : X ∈ E.marked j)
    {t : Finset (Fin E.F.N ⊕ W)} (ht : t ⊆ E.ext (E.fullRecord X j)) :
    ∑ x ∈ ((E.marked j).filter fun x => E.fullRecord x j = E.fullRecord X j).filter
        (fun x => ∀ β ∈ t, E.extLabel β x = E.extLabel β X), ν' x ≤
      E.Bnodes K (E.fullRecord X j) * ∏ β ∈ t, E.extWeight K β (E.extLabel β X) := by
  set U := (E.found X j).toFinset with hU
  have hXu : E.IsUser X j := (mem_filter.mp hX).2
  have hcoreU : ∀ β ∈ U, β ∈ E.coreBlocks := fun β hβ =>
    E.found_core X hj β (List.mem_toFinset.mp hβ)
  have huserU : ∀ β ∈ U, (E.usersIn X β).Nonempty := fun β hβ =>
    E.found_user X hj hXu β (List.mem_toFinset.mp hβ)
  -- the exterior blocks
  have htL : ∀ i ∈ t.toLeft, Sum.inl i ∉ U := by
    intro i hi
    have h := ht (mem_toLeft.mp hi)
    unfold ext at h
    rw [inl_mem_disjSum, mem_filter, nodes_fst] at h
    exact h.2
  have htR : t.toRight ⊆ E.H := by
    intro s hs
    have h := ht (mem_toRight.mp hs)
    unfold ext at h
    rwa [inr_mem_disjSum] at h
  set tS1 := t.toRight.filter (E.IsUser X) with htS1
  let sat' : Fin E.F.N → Finset W := fun i => rows (E.label X (Sum.inl i)) \ E.F.Y i
  let zf : Fin E.F.N → Finset W × Finset W := fun i =>
    ((E.F.Y i).filter (X · = E.a), (E.F.Y i).filter (X · = E.b))
  have hsat_mem : ∀ i, ∀ s ∈ sat' i, s ∈ E.sb i ∧ E.IsUser X s ∧ s ∉ E.F.Y i := by
    intro i s hs
    simp only [sat', rows, label, bset, mem_sdiff, mem_union, mem_filter] at hs
    refine ⟨?_, ?_, hs.2⟩
    · rcases hs.1 with h | h
      exacts [h.1, h.1]
    · rcases hs.1 with h | h
      exacts [Or.inl h.2, Or.inr h.2]
  have hUR_user : ∀ s ∈ U.toRight, E.IsUser X s := by
    intro s hs
    obtain ⟨v, hv⟩ := huserU _ (mem_toRight.mp hs)
    simp only [usersIn, bset, mem_filter, mem_singleton] at hv
    rw [← hv.1]
    exact hv.2
  have hcore_notH : ∀ v ∈ E.core, v ∉ E.H := fun v hv => (mem_sdiff.mp hv).2
  set Fs := (U.toLeft.biUnion sat' ∪ U.toRight) ∪ tS1 with hFs_def
  have hFsS : Fs ⊆ E.F.S := by
    intro s hs
    rcases mem_union.mp hs with hs | hs
    · rcases mem_union.mp hs with hs | hs
      · obtain ⟨i, -, hi⟩ := mem_biUnion.mp hs
        obtain ⟨h1, -, h3⟩ := hsat_mem i s hi
        rcases mem_union.mp h1 with h | h
        · exact absurd h h3
        · exact low_sub_S' (sat_sub_low' i h)
      · have h := hcoreU _ (mem_toRight.mp hs)
        simp only [coreBlocks, inr_mem_disjSum, mem_union] at h
        rcases h with h | h
        · exact low_sub_S' (O_sub_low' h)
        · exact (mem_sdiff.mp (E.Jsub h)).1
    · exact sdiff_subset (htR (filter_subset _ _ hs))
  have hFsU : ∀ s ∈ Fs, E.IsUser X s := by
    intro s hs
    rcases mem_union.mp hs with hs | hs
    · rcases mem_union.mp hs with hs | hs
      · obtain ⟨i, -, hi⟩ := mem_biUnion.mp hs
        exact (hsat_mem i s hi).2.1
      · exact hUR_user s hs
    · exact (mem_filter.mp hs).2
  have hB := hsupp (U.toLeft ∪ t.toLeft) zf Fs X hFsS hFsU
  refine le_trans ?_ (le_trans hB (le_of_eq ?_))
  · -- every colouring with record `r` and the exterior labels satisfies the prescriptions
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => hν' x)
    intro x hx
    simp only [mem_filter] at hx
    obtain ⟨⟨hxm, hxr⟩, hxt⟩ := hx
    have hag : ∀ β ∈ U, ∀ v ∈ E.bset β, (x v = E.a ↔ X v = E.a) ∧ (x v = E.b ↔ X v = E.b) :=
      fun β hβ v hv => classes_of_record hxr (List.mem_toFinset.mp hβ) hv
    rw [mem_filter]
    refine ⟨(mem_filter.mp hxm).1, ?_, ?_⟩
    · intro i hi
      rcases mem_union.mp hi with hi | hi
      · have hiU : Sum.inl i ∈ U := mem_toLeft.mp hi
        simp only [zf, Prod.mk.injEq]
        constructor
        · exact filter_congr fun v hv => (hag _ hiU v (mem_union_left _ hv)).1
        · exact filter_congr fun v hv => (hag _ hiU v (mem_union_left _ hv)).2
      · exact hxt _ (mem_toLeft.mp hi)
    · intro s hs
      rcases mem_union.mp hs with hs | hs
      · rcases mem_union.mp hs with hs | hs
        · obtain ⟨i, hi, hsi⟩ := mem_biUnion.mp hs
          obtain ⟨h1, h2, -⟩ := hsat_mem i s hsi
          have h := hag _ (mem_toLeft.mp hi) s h1
          exact eq_of_classes h.1 h.2 h2
        · have h := hag _ (mem_toRight.mp hs) s (mem_singleton_self s)
          exact eq_of_classes h.1 h.2 (hUR_user s hs)
      · obtain ⟨hs1, hs2⟩ := mem_filter.mp hs
        have h := hxt _ (mem_toRight.mp hs1)
        simp only [extLabel, Prod.mk.injEq] at h
        have h1 := Finset.ext_iff.mp h.1 s
        have h2 := Finset.ext_iff.mp h.2 s
        simp only [mem_filter, mem_singleton, true_and] at h1 h2
        exact eq_of_classes h1 h2 hs2
  · -- the product bound is the record bound times the exterior weights
    have hcs : (∏ s ∈ Fs with s ∈ E.low, K.Clow / (E.F.gamma s * q)) *
        ∏ s ∈ Fs with s ∉ E.low, K.CH / q = ∏ s ∈ Fs, E.cs K s := by
      rw [← prod_filter_mul_prod_filter_not Fs (· ∈ E.low)]
      congr 1
      · exact prod_congr rfl fun s hs => by rw [cs, if_pos (mem_filter.mp hs).2]
      · exact prod_congr rfl fun s hs => by rw [cs, if_neg (mem_filter.mp hs).2]
    have hdI : Disjoint U.toLeft t.toLeft :=
      disjoint_left.mpr fun i h1 h2 => htL i h2 (mem_toLeft.mp h1)
    have hdsat : Set.PairwiseDisjoint (↑U.toLeft) sat' := by
      intro i _ i' _ hne
      exact (E.sb_disjoint hne).mono (fun s hs => (hsat_mem i s hs).1)
        (fun s hs => (hsat_mem i' s hs).1)
    have hd1 : Disjoint (U.toLeft.biUnion sat') U.toRight := by
      rw [disjoint_left]
      intro s hs hs'
      obtain ⟨i, hi, hsi⟩ := mem_biUnion.mp hs
      have h := E.bset_disjoint (hcoreU _ (mem_toLeft.mp hi)) (hcoreU _ (mem_toRight.mp hs'))
        Sum.inl_ne_inr
      exact disjoint_left.mp h (hsat_mem i s hsi).1 (mem_singleton_self s)
    have hd2 : Disjoint (U.toLeft.biUnion sat' ∪ U.toRight) tS1 := by
      rw [disjoint_left]
      intro s hs hs'
      have hH : s ∈ E.H := htR (mem_filter.mp hs').1
      refine hcore_notH s ?_ hH
      rcases mem_union.mp hs with hs | hs
      · obtain ⟨i, hi, hsi⟩ := mem_biUnion.mp hs
        exact E.bset_core (hcoreU _ (mem_toLeft.mp hi)) (hsat_mem i s hsi).1
      · exact E.bset_core (hcoreU _ (mem_toRight.mp hs)) (mem_singleton_self s)
    have hBn : E.Bnodes K (E.fullRecord X j) =
        (∏ i ∈ U.toLeft, K.D0 * islandWeight G q K.Crel (E.F.Y i) (zf i)) *
          (∏ i ∈ U.toLeft, ∏ s ∈ sat' i, E.cs K s) * ∏ s ∈ U.toRight, E.cs K s := by
      rw [Bnodes_full, ← hU, prod_sum_eq_prod_toLeft_mul_prod_toRight U,
        prod_congr rfl fun i _ => wtB_inl K X i,
        prod_congr rfl fun s hs => wtB_inr (hUR_user s hs), prod_mul_distrib]
    have hT : ∏ β ∈ t, E.extWeight K β (E.extLabel β X) =
        (∏ i ∈ t.toLeft, K.D0 * islandWeight G q K.Crel (E.F.Y i) (zf i)) *
          ∏ s ∈ tS1, E.cs K s := by
      rw [prod_sum_eq_prod_toLeft_mul_prod_toRight t]
      congr 1
      rw [htS1, prod_filter]
      refine prod_congr rfl fun s hs => ?_
      rw [extWeight_inr]
      split_ifs
      · rw [cs, if_neg]
        exact fun h => (mem_sdiff.mp (htR hs)).2 (mem_union_left _ h)
      · rfl
    rw [mul_assoc, hcs, prod_union hdI, prod_union hd2, prod_union hd1, prod_biUnion hdsat, hBn,
      hT]
    ring

/-- The joint product bound on the colourings with a given complete record. -/
theorem joint_record {K : Constants} (hK : Choice E K) {j : W} (hj : j ∈ E.core)
    {ν' : (W → ℕ) → ℝ} (hν' : ∀ x, 0 ≤ ν' x)
    (hsupp : E.SupportBound ν' K.D0 K.Crel K.Clow K.CH) {X : W → ℕ} (hX : X ∈ E.marked j) :
    Joint ((E.marked j).filter fun x => E.fullRecord x j = E.fullRecord X j) ν' E.extLabel
      (E.ext (E.fullRecord X j)) (E.Bnodes K (E.fullRecord X j)) (E.extWeight K) := by
  intro t ht z
  have hrw : ∀ x, ν' x * (∏ β ∈ t, if E.extLabel β x = z β then (1 : ℝ) else 0) =
      if (∀ β ∈ t, E.extLabel β x = z β) then ν' x else 0 := by
    intro x
    rw [prod_boole, mul_ite, mul_one, mul_zero]
    by_cases h : ∀ β ∈ t, E.extLabel β x = z β
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
  rw [sum_congr rfl fun x _ => hrw x, ← sum_filter]
  rcases (((E.marked j).filter fun x => E.fullRecord x j = E.fullRecord X j).filter
      fun x => ∀ β ∈ t, E.extLabel β x = z β).eq_empty_or_nonempty with he | ⟨x0, hx0⟩
  · rw [he, sum_empty]
    exact mul_nonneg (Bnodes_nonneg hK _) (prod_nonneg fun β _ => extWeight_nonneg hK β _)
  · simp only [mem_filter] at hx0
    obtain ⟨⟨hx0m, hx0r⟩, hx0z⟩ := hx0
    have ht' : t ⊆ E.ext (E.fullRecord x0 j) := by rw [hx0r]; exact ht
    have key := joint_main hj hν' hsupp hx0m ht'
    rw [hx0r] at key
    have hp : ∏ β ∈ t, E.extWeight K β (E.extLabel β x0) = ∏ β ∈ t, E.extWeight K β (z β) :=
      prod_congr rfl fun β hβ => by rw [hx0z β hβ]
    rw [hp] at key
    refine le_trans (le_of_eq ?_) key
    refine sum_congr (filter_congr fun x _ => ?_) fun _ _ => rfl
    exact forall₂_congr fun β hβ => by rw [hx0z β hβ]

end Explorer

end Endpoint.External.Discovery
