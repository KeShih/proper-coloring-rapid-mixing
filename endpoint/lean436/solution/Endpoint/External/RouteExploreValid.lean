import Endpoint.External.RouteExploreDefs

/-! # Structure of the canonical route setup (`Setup.Valid`)

For a source `(X, T, forbid)` whose tree satisfies `TreeHyp` (supplied by the
reveal history), the canonical setup `setupOf` is `Valid`:

* `T ⊆ R_U` (the direct stages discover every block met by a path of core
  users, `connected_RU`), hence `B_T ⊆ R_U ∪ H_0` (`boundary_users`);
* the two singleton lists together are the singleton users of `R_U ∪ H_0`
  (`singles_eq`); every tree site is a moved singleton or lies in a discovered
  island (`cover`);
* every discovered island with nonempty support is a donor island (`donors_all`).

It also records the shape facts used by the numeric conditions, the donor tests
and the record count: the islands and donor islands of the setup (`setupOf_Y`,
`setupOf_DY`), the exterior set `hset` (`hset_spec`), the incidence order
(`donOrd_few`) and the uniform length bound `len_le` (the `hN` of `ofRoutes`).
-/

open Finset ColoringFiveQuarters Endpoint.External.Route Endpoint.External.RouteModel
  Endpoint.External.Compression Endpoint.External.Discovery Endpoint.External.Fine

noncomputable section

namespace Endpoint.External.RouteExplore

universe u

variable {W : Type u} [Fintype W] [LinearOrder W] {G : SimpleGraph W} [DecidableRel G.Adj]
  {q : ℕ} (E : Explorer G q) (af : ℝ) (j : W) (X : W → ℕ) (T : Finset W)
  (forbid : W → Finset ℕ)

/-- The `k`-th island of the setup is the `k`-th discovered island. -/
theorem setupOf_Y (k : Fin (disc E X j).card) :
    (setupOf E af j X T forbid).Y k = E.F.Y (discIdx E X j k) :=
  E.F.part_islandIndex _

/-- The `k`-th donor island of the setup. -/
theorem setupOf_DY (k : Fin (donSet E X j).card) :
    (setupOf E af j X T forbid).DY k = donY E X j (donOrd E X j k) :=
  E.F.part_islandIndex _

theorem setupOf_b :
    (setupOf E af j X T forbid).bList.toFinset = pairBoundary G E.a E.b T X :=
  sort_toFinset _ _

theorem setupOf_s :
    (setupOf E af j X T forbid).sList.toFinset =
      ((E.RU X j ∪ E.H0 X j af) ∩ E.F.S) \ pairBoundary G E.a E.b T X :=
  sort_toFinset _ _

variable {E af j X T}

/-- The residual tree lies in `R_U` (`connected_RU`). -/
theorem TreeHyp.sub_RU (hT : TreeHyp E j X T) : T ⊆ E.RU X j :=
  E.connected_RU X (hT.core hT.mark) (hT.user _ hT.mark) T hT.mark hT.core hT.user hT.connected

/-- `B_T ⊆ R_U ∪ H_0` (`boundary_users`). -/
theorem TreeHyp.boundary_sub (hT : TreeHyp E j X T) :
    pairBoundary G E.a E.b T X ⊆ E.RU X j ∪ E.H0 X j af := by
  intro w hw
  obtain ⟨-, hu, v, hv, hvw⟩ := mem_pairBoundary.mp hw
  exact mem_union.mpr (E.boundary_users X (hT.core hT.mark) af (hT.sub_RU hv) hvw hu)

/-- The boundary and the remaining singleton moves are exactly the singleton users
of `R_U ∪ H_0`. -/
theorem TreeHyp.singles_eq (hT : TreeHyp E j X T) :
    (setupOf E af j X T forbid).bList.toFinset ∪ (setupOf E af j X T forbid).sList.toFinset =
      (E.RU X j ∪ E.H0 X j af) ∩ E.F.S := by
  rw [setupOf_b, setupOf_s]
  exact union_sdiff_of_subset (subset_inter hT.boundary_sub hT.boundary)

private theorem discIdx_mem (k : Fin (disc E X j).card) :
    Sum.inl (discIdx E X j k) ∈ E.U X j :=
  (mem_filter.mp ((disc E X j).orderEmbOfFin_mem rfl k)).2

private theorem discIdx_surj {i : Fin E.F.N} (hi : Sum.inl i ∈ E.U X j) :
    ∃ k, discIdx E X j k = i := by
  let u : ↥(disc E X j) := ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  let e := (disc E X j).orderIsoOfFin rfl
  exact ⟨e.symm u, congrArg Subtype.val (e.apply_symm_apply u)⟩

private theorem donIdx_surj {k : Fin (disc E X j).card} (hk : k ∈ donSet E X j) :
    ∃ l, donIdx E X j l = k := by
  let u : ↥(donSet E X j) := ⟨k, hk⟩
  let e := (donSet E X j).orderIsoOfFin rfl
  exact ⟨e.symm u, congrArg Subtype.val (e.apply_symm_apply u)⟩

private theorem find_island (hj : j ∈ E.core) {v : W} (hv : v ∈ E.RU X j) (hvS : v ∉ E.F.S) :
    ∃ i, v ∈ (setupOf E af j X T forbid).Y i := by
  obtain ⟨i, hi⟩ := (E.F.cover v).resolve_left hvS
  obtain ⟨β, hβ, hvβ⟩ := mem_biUnion.mp hv
  have hcore := E.found_core X hj β (List.mem_toFinset.mp hβ)
  have hb : E.blk v = Sum.inl i :=
    E.blk_eq (by simp [Explorer.coreBlocks]) (mem_union_left _ hi)
  rw [E.blk_eq hcore (mem_filter.mp hvβ).1] at hb
  obtain ⟨k, hk⟩ := discIdx_surj (X := X) (j := j) (i := i) (hb ▸ hβ)
  refine ⟨k, ?_⟩
  rwa [setupOf_Y, hk]

/-- The canonical setup is valid. -/
theorem setupOf_valid (hX : X ∈ Ω G (unifList q)) (ha : E.a < q) (hb : E.b < q)
    (hT : TreeHyp E j X T) : (setupOf E af j X T forbid).Valid := by
  refine ⟨hX, E.ne, ha, hb, hT.user, sort_nodup _ _, setupOf_b E af j X T forbid,
    sort_nodup _ _, ?_, E.F.islandIndex.injective.comp (discIdx E X j).injective,
    (donIdx E X j).injective.comp (donOrd E X j).injective, ?_, ?_, ?_⟩
  · rw [setupOf_b, setupOf_s]
    exact disjoint_left.mpr fun _ hv hw => (mem_sdiff.mp hw).2 hv
  · intro i
    rw [setupOf_Y E af j X T forbid i]
    apply (E.F.singles _).mono_right
    refine union_subset (union_subset ?_ ?_) ?_
    · rw [setupOf_b]; exact hT.boundary
    · rw [setupOf_s]; exact fun _ h => (mem_inter.mp (mem_sdiff.mp h).1).2
    · exact fun _ h => (mem_sdiff.mp (mem_sdiff.mp h).1).1
  · intro i hi
    obtain ⟨v, hv⟩ := hi
    have hk : i ∈ donSet E X j := by
      refine mem_filter.mpr ⟨mem_univ _, v, ?_⟩
      rcases mem_union.mp hv with h | h
      · have h' := mem_filter.mp h
        rw [setupOf_Y E af j X T forbid i] at h'
        exact mem_filter.mpr ⟨h'.1, Or.inl h'.2⟩
      · have h' := mem_filter.mp h
        rw [setupOf_Y E af j X T forbid i] at h'
        exact mem_filter.mpr ⟨h'.1, Or.inr h'.2⟩
    obtain ⟨l, hl⟩ := donIdx_surj hk
    refine ⟨(donOrd E X j).symm l, ?_⟩
    change donIdx E X j (donOrd E X j ((donOrd E X j).symm l)) = i
    rw [Equiv.apply_symm_apply, hl]
  · intro v hv
    by_cases hs : v ∈ E.F.S
    · left
      rw [← List.mem_toFinset, setupOf_s]
      exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨mem_union_left _ (hT.sub_RU hv), hs⟩,
        fun h => (mem_pairBoundary.mp h).1 hv⟩
    · exact Or.inr (find_island (af := af) (T := T) (forbid := forbid) (hT.core hT.mark)
        (hT.sub_RU hv) hs)

variable (E af j X T)

/-- Every member of `hset = H \ V_H` is in `H`, has at most `a q / 2` neighbours in the
discovered islands and no neighbour in `R_U`; in particular its users are the users of
`H \ H_0`. -/
theorem hset_spec {s : W} (hs : s ∈ (setupOf E af j X T forbid).hset) :
    s ∈ E.H ∧ (((G.neighborFinset s).filter
        fun w => ∃ i, w ∈ (setupOf E af j X T forbid).Y i).card : ℝ) ≤ af * q / 2 ∧
      ∀ v ∈ E.RU X j, ¬ G.Adj v s := by
  obtain ⟨hH, hV⟩ := mem_sdiff.mp hs
  have hVH : ¬ ((∃ v ∈ E.RU X j, G.Adj v s) ∨ af * q / 2 < E.dU X j s) :=
    fun h => hV (mem_filter.mpr ⟨hH, h⟩)
  push Not at hVH
  refine ⟨hH, ?_, hVH.1⟩
  refine le_trans ?_ hVH.2
  have hsub : (G.neighborFinset s).filter (fun w => ∃ i, w ∈ (setupOf E af j X T forbid).Y i) ⊆
      G.neighborFinset s ∩ E.IU X j := by
    intro w hw
    obtain ⟨hw1, i, hi⟩ := mem_filter.mp hw
    rw [setupOf_Y E af j X T forbid i] at hi
    exact mem_inter.mpr ⟨hw1, mem_biUnion.mpr ⟨_, discIdx_mem i, hi⟩⟩
  exact_mod_cast card_le_card hsub

private theorem keptRows_sub (Y : Finset W) : keptRows E Y X ⊆ Y :=
  union_subset ((retainedA_subset _ _).trans (filter_subset _ _))
    ((retainedB_subset _ _).trans (filter_subset _ _))

private theorem keptRows_card (Y : Finset W) : (keptRows E Y X).card ≤ 127 := by
  have hd : Disjoint (isup E Y X).1 (isup E Y X).2 :=
    disjoint_left.mpr fun v h₁ h₂ =>
      E.ne ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)
  exact (card_union_le _ _).trans ((retained_card hd).trans_le (min_le_left _ _))

private theorem inc_order_aux {α : Type*} [DecidableEq α] (c : α → α → ℕ) (B : ℕ)
    (hyp : ∀ R : Finset α, R.Nonempty → ∃ j ∈ R, ∑ i ∈ R.erase j, c i j ≤ B) :
    ∀ n (R : Finset α), R.card = n → ∃ f : Fin n → α, Function.Injective f ∧ (∀ k, f k ∈ R) ∧
      ∀ k, ∑ k' ∈ univ.filter (fun k' => k < k'), c (f k') (f k) ≤ B := by
  intro n
  induction n with
  | zero =>
    intro R _
    exact ⟨Fin.elim0, fun a => a.elim0, fun k => k.elim0, fun k => k.elim0⟩
  | succ n ih =>
    intro R hR
    have hne : R.Nonempty := by
      rw [← Finset.card_pos, hR]; exact Nat.succ_pos n
    obtain ⟨j, hj, hjB⟩ := hyp R hne
    have hcard : (R.erase j).card = n := by
      rw [Finset.card_erase_of_mem hj, hR]; rfl
    obtain ⟨f', hinj, hmem, hsum⟩ := ih (R.erase j) hcard
    refine ⟨Fin.cons j f', ?_, ?_, ?_⟩
    · rw [Fin.cons_injective_iff]
      refine ⟨?_, hinj⟩
      rintro ⟨k, hk⟩
      have := hmem k
      rw [hk] at this
      simp at this
    · intro k
      refine Fin.cases ?_ (fun k => ?_) k
      · simpa using hj
      · simpa using Finset.mem_of_mem_erase (hmem k)
    · intro k
      rw [Finset.sum_filter]
      refine Fin.cases ?_ (fun k => ?_) k
      · rw [Fin.sum_univ_succ]
        simp only [lt_self_iff_false, if_false, zero_add, Fin.cons_zero, Fin.cons_succ,
          Fin.succ_pos, if_true]
        calc ∑ i : Fin n, c (f' i) j = ∑ x ∈ univ.image f', c x j := by
              rw [Finset.sum_image (fun a _ b _ h => hinj h)]
          _ ≤ ∑ x ∈ R.erase j, c x j := by
              apply Finset.sum_le_sum_of_subset
              intro x hx
              obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
              exact hmem a
          _ ≤ B := hjB
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_succ, Fin.cons_zero, Fin.succ_lt_succ_iff, Fin.not_lt_zero, if_false,
          zero_add]
        have := hsum k
        rw [Finset.sum_filter] at this
        exact this

private theorem inc_order {m : ℕ} (Y U : Fin m → Finset W) (hUY : ∀ i, U i ⊆ Y i)
    (hU : ∀ i, (U i).card ≤ 127) {e : ℕ}
    (hext : ∀ i, ∀ u ∈ Y i, ((G.neighborFinset u).filter fun w => w ∉ Y i).card ≤ e)
    (hdisj : ∀ i j, i ≠ j → Disjoint (Y i) (Y j)) :
    ∃ σ : Fin m ≃ Fin m, ∀ k : Fin m,
      ∑ k' ∈ univ.filter (fun k' => k < k'), ∑ u ∈ U (σ k'),
        (G.neighborFinset u ∩ Y (σ k)).card ≤ 127 * e := by
  set c : Fin m → Fin m → ℕ := fun i j => ∑ u ∈ U i, (G.neighborFinset u ∩ Y j).card with hc
  have hsend : ∀ (R : Finset (Fin m)) (i : Fin m), i ∉ R → ∑ j ∈ R, c i j ≤ 127 * e := by
    intro R i hi
    simp only [hc]
    rw [Finset.sum_comm]
    calc ∑ u ∈ U i, ∑ j ∈ R, (G.neighborFinset u ∩ Y j).card
        ≤ ∑ u ∈ U i, e := by
          apply Finset.sum_le_sum
          intro u hu
          have hdj : (R : Set (Fin m)).PairwiseDisjoint fun j => G.neighborFinset u ∩ Y j := by
            intro a _ b _ hab
            exact Finset.disjoint_of_subset_left Finset.inter_subset_right
              (Finset.disjoint_of_subset_right Finset.inter_subset_right (hdisj a b hab))
          rw [← Finset.card_biUnion hdj]
          refine le_trans (Finset.card_le_card ?_) (hext i u (hUY i hu))
          intro w hw
          obtain ⟨j, hj, hw⟩ := Finset.mem_biUnion.mp hw
          have hji : i ≠ j := fun h => hi (h ▸ hj)
          have hw' := Finset.mem_inter.mp hw
          refine Finset.mem_filter.mpr ⟨hw'.1, fun hwi => ?_⟩
          exact Finset.disjoint_left.mp (hdisj i j hji) hwi hw'.2
      _ = (U i).card * e := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 127 * e := Nat.mul_le_mul_right e (hU i)
  have hyp : ∀ R : Finset (Fin m), R.Nonempty → ∃ j ∈ R, ∑ i ∈ R.erase j, c i j ≤ 127 * e := by
    intro R hR
    apply Finset.exists_le_of_sum_le hR
    have hswap : ∑ j ∈ R, ∑ i ∈ R.erase j, c i j = ∑ i ∈ R, ∑ j ∈ R.erase i, c i j := by
      have h1 : ∀ j, ∑ i ∈ R.erase j, c i j = ∑ i ∈ R, if i ≠ j then c i j else 0 := by
        intro j
        rw [← Finset.sum_filter, Finset.filter_ne']
      have h2 : ∀ i, ∑ j ∈ R.erase i, c i j = ∑ j ∈ R, if i ≠ j then c i j else 0 := by
        intro i
        rw [← Finset.sum_filter, Finset.filter_ne]
      simp only [h1, h2]
      exact Finset.sum_comm
    rw [hswap, Finset.sum_const, smul_eq_mul]
    calc ∑ i ∈ R, ∑ j ∈ R.erase i, c i j ≤ ∑ i ∈ R, 127 * e := by
          apply Finset.sum_le_sum
          intro i _
          exact hsend _ i (Finset.notMem_erase i R)
      _ = R.card * (127 * e) := by rw [Finset.sum_const, smul_eq_mul]
  obtain ⟨f, hinj, -, hsum⟩ := inc_order_aux c (127 * e) hyp m univ (by simp)
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩
  refine ⟨Equiv.ofBijective f hbij, fun k => ?_⟩
  exact hsum k

/-- The donor islands are the discovered islands with nonempty original support, in
the incidence order: when the retained supports have at most `127` rows and island
rows have at most `⌊q/10⁵⌋` exterior neighbours, every donor island receives at most
`127 ⌊q/10⁵⌋` incidences from retained users of later donor islands. -/
theorem donOrd_few
    (hext : ∀ i, ∀ y ∈ E.F.Y i, ((G.neighborFinset y).filter fun w => w ∉ E.F.Y i).card ≤
      q / 100000) :
    FewLater G q (donY E X j) (donU E X j) (donOrd E X j) := by
  have h : ∃ σ, FewLater G q (donY E X j) (donU E X j) σ :=
    inc_order (donY E X j) (donU E X j) (fun k => keptRows_sub E X _)
      (fun k => keptRows_card E X _) (fun k => hext _)
      (fun k k' hkk' => E.F.disjoint _ _
        (((discIdx E X j).injective.comp (donIdx E X j).injective).ne hkk'))
  unfold donOrd incOrder
  rw [dif_pos h]
  exact h.choose_spec

/-- A discovered island is a donor island iff its original support is nonempty. -/
theorem donSet_spec (k : Fin (disc E X j).card) :
    k ∈ donSet E X j ↔ ((E.F.Y (discIdx E X j k)).filter (E.IsUser X)).Nonempty := by
  simp [donSet]

private theorem S_add_N_le [Nonempty W] : E.F.S.card + E.F.N ≤ Fintype.card W := by
  have hq := E.q_two
  have hne : ∀ i, (E.F.Y i).Nonempty := by
    intro i
    rw [← card_pos]
    have h1 := E.F.size_lo i
    have h2 := E.F.ηsmall
    have h3 : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have h4 : (0 : ℝ) < (E.F.Y i).card := by nlinarith
    exact_mod_cast h4
  let f : (Fin E.F.N ⊕ ↥E.F.S) → W := fun x => match x with
    | Sum.inl i => (hne i).choose
    | Sum.inr s => s.1
  have hf : Function.Injective f := by
    rintro (i | s) (i' | s') h
    · have h' : (hne i).choose = (hne i').choose := h
      by_contra hne'
      have hii : i ≠ i' := fun h'' => hne' (congrArg Sum.inl h'')
      have hmem : (hne i).choose ∈ E.F.Y i' := by rw [h']; exact (hne i').choose_spec
      exact disjoint_left.mp (E.F.disjoint i i' hii) (hne i).choose_spec hmem
    · have h' : (hne i).choose = s'.1 := h
      have hmem : (hne i).choose ∈ E.F.S := by rw [h']; exact s'.2
      exact absurd hmem (disjoint_left.mp (E.F.singles i) (hne i).choose_spec)
    · have h' : s.1 = (hne i').choose := h
      have hmem : (hne i').choose ∈ E.F.S := by rw [← h']; exact s.2
      exact absurd hmem (disjoint_left.mp (E.F.singles i') (hne i').choose_spec)
    · exact congrArg Sum.inr (Subtype.ext h)
  have := Fintype.card_le_of_injective f hf
  simpa [Fintype.card_sum, add_comm] using this

/-- The uniform length bound `hN` of `ofRoutes`. -/
theorem len_le :
    (setupOf E af j X T forbid).bList.length + 2 * ((setupOf E af j X T forbid).sList.length +
      (setupOf E af j X T forbid).m + (setupOf E af j X T forbid).hset.card +
        (setupOf E af j X T forbid).m') ≤ 6 * Fintype.card W := by
  have : Nonempty W := ⟨j⟩
  have hSN := S_add_N_le E
  have hb : (setupOf E af j X T forbid).bList.length = (pairBoundary G E.a E.b T X).card :=
    length_sort _
  have hs : (setupOf E af j X T forbid).sList.length =
      (((E.RU X j ∪ E.H0 X j af) ∩ E.F.S) \ pairBoundary G E.a E.b T X).card :=
    length_sort _
  have hm : (setupOf E af j X T forbid).m ≤ E.F.N := by
    change (disc E X j).card ≤ E.F.N
    simpa using card_le_univ (disc E X j)
  have hm' : (setupOf E af j X T forbid).m' ≤ (setupOf E af j X T forbid).m := by
    change (donSet E X j).card ≤ (disc E X j).card
    simpa using card_le_univ (donSet E X j)
  have hh : (setupOf E af j X T forbid).hset.card ≤ E.F.S.card := by
    change (E.H \ E.VH X j af).card ≤ E.F.S.card
    exact card_le_card ((sdiff_subset).trans sdiff_subset)
  have hs1 : (((E.RU X j ∪ E.H0 X j af) ∩ E.F.S) \ pairBoundary G E.a E.b T X).card ≤
      E.F.S.card := card_le_card (sdiff_subset.trans inter_subset_right)
  have hbs : (pairBoundary G E.a E.b T X).card +
      (((E.RU X j ∪ E.H0 X j af) ∩ E.F.S) \ pairBoundary G E.a E.b T X).card ≤
      Fintype.card W := by
    rw [← card_union_of_disjoint disjoint_sdiff]
    exact card_le_univ _
  omega

end Endpoint.External.RouteExplore
