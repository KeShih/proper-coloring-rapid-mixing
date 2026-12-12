import Endpoint.External.RouteExploreValid

/-! # The numeric conditions of the canonical route (`Setup.Numeric`)

For a good lift (`Good`: `eq:good` and the floor `2 a q` at every singleton) the
singleton moves of the route number `O(L)`:

* `singles_card`: `|B_T| + |sList| ≤ W + |H_0|` (both lists consist of singleton
  users of `R_U ∪ H_0`), and `|H_0| ≤ C_4 L` (`H0_le`);
* `m_le`: `m' ≤ m ≤ W ≤ L`;
* `h1cap_le`: `h1cap = Σ_i ⌊128 T_i / q⌋ ≤ 128 Σ_{i ∈ U} T_i / q ≤ 128 C_4 L` (the cap
  on the `H₁` moves through Test 4);
* every site of `hset = H \ V_H` has at most `a q / 2` neighbours in the discovered
  islands (`hset_spec`).

With `A = ⌊a q⌋` and `L` small against `a q` (`Small`), the option sets of all
singleton moves keep at least `A/2` colours: `setupOf_numeric`. The report
prohibitions enter only through their size (`|forbid s| ≤ a q` on `B_T`, from the
history interface).
-/

open Finset ColoringFiveQuarters Endpoint.External.Route Endpoint.External.RouteModel
  Endpoint.External.Compression Endpoint.External.Discovery Endpoint.External.Fine

noncomputable section

namespace Endpoint.External.RouteExplore

universe u

variable {W : Type u} [Fintype W] [LinearOrder W] {G : SimpleGraph W} [DecidableRel G.Adj]
  {q : ℕ} {E : Explorer G q} {K : Constants} {af : ℝ} {j : W} {X : W → ℕ} {T : Finset W}
  {forbid : W → Finset ℕ} {L : ℕ}

/-- `L` is small against the floor: `4 ((3 + 129 C_4) L + 2) ≤ a q`. -/
def Small (K : Constants) (q L : ℕ) : Prop := 4 * ((3 + 129 * K.C4) * L + 2) ≤ K.af * q

/-- `C_4 ≥ 0` under the choice of constants. -/
private lemma C4_nonneg (hK : Choice E K) : 0 ≤ K.C4 := by
  have hKH : 0 ≤ K.KH := by
    unfold Constants.KH
    have h2 : 0 ≤ 2 + 2 / K.af := by
      have := div_pos two_pos hK.af
      linarith
    exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hK.CH.le) (Real.exp_pos 2).le) h2
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  unfold Constants.C4
  linarith

/-- `|H_0| ≤ |H_0| + Σ_{i ∈ U} T_i / q ≤ C_4 L`. -/
theorem H0_le (hg : Good E K j L X) : ((E.H0 X j K.af).card : ℝ) ≤ K.C4 * L := by
  refine le_trans ?_ hg.leaf_le
  unfold Explorer.leafSum
  exact le_add_of_nonneg_right
    (sum_nonneg fun i _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- The singleton moves before the donor stage: `|B_T| + |sList| ≤ W + |H_0|`. -/
theorem singles_card (hT : TreeHyp E j X T) :
    (setupOf E af j X T forbid).bList.length + (setupOf E af j X T forbid).sList.length ≤
      E.Wc X j + (E.H0 X j af).card := by
  have hb : (setupOf E af j X T forbid).bList.length = (pairBoundary G E.a E.b T X).card :=
    length_sort _
  have hs : (setupOf E af j X T forbid).sList.length =
      (((E.RU X j ∪ E.H0 X j af) ∩ E.F.S) \ pairBoundary G E.a E.b T X).card :=
    length_sort _
  have h2 : (E.RU X j ∪ E.H0 X j af).card ≤ E.Wc X j + (E.H0 X j af).card :=
    card_union_le _ _
  rw [hb, hs, ← card_union_of_disjoint disjoint_sdiff, union_sdiff_self_eq_union]
  exact (card_le_card (union_subset (hT.boundary_sub (af := af)) inter_subset_left)).trans h2

/-- `m' ≤ m ≤ W`. -/
theorem m_le (hj : j ∈ E.core) (hX : E.IsUser X j) :
    (setupOf E af j X T forbid).m' ≤ (setupOf E af j X T forbid).m ∧
      (setupOf E af j X T forbid).m ≤ E.Wc X j := by
  refine ⟨?_, ?_⟩
  · show (donSet E X j).card ≤ (disc E X j).card
    exact (card_le_univ _).trans (Fintype.card_fin _).le
  · show (disc E X j).card ≤ E.Wc X j
    refine le_trans ?_ (E.m_le X hj hX).1
    unfold Explorer.m disc
    exact card_le_card_of_injOn Sum.inl (fun i hi => (mem_filter.mp hi).2)
      Sum.inl_injective.injOn

/-- The cap on the `H₁` moves is at most `128 Σ_{i ∈ U} T_i / q ≤ 128 C_4 L`. -/
theorem h1cap_le (hK : Choice E K) (hg : Good E K j L X) :
    ((setupOf E K.af j X T forbid).h1cap : ℝ) ≤ 128 * K.C4 * L := by
  have _ := C4_nonneg hK
  let f : Fin (donSet E X j).card → Fin E.F.N :=
    fun k => discIdx E X j (donIdx E X j (donOrd E X j k))
  let w : Fin E.F.N → ℝ := fun i => (E.T X i : ℝ) / q
  have hf : Function.Injective f :=
    (discIdx E X j).injective.comp ((donIdx E X j).injective.comp (donOrd E X j).injective)
  have hi : univ.image f ⊆ disc E X j := by
    intro i hi
    obtain ⟨k, _, rfl⟩ := mem_image.mp hi
    exact (disc E X j).orderEmbOfFin_mem rfl _
  have hw : ∀ i, 0 ≤ w i := fun i => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  change ((∑ k, 128 * E.T X (f k) / q : ℕ) : ℝ) ≤ _
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ k, 128 * w (f k) := by
      refine sum_le_sum fun k _ => ?_
      refine (Nat.cast_div_le (α := ℝ)).trans ?_
      rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]
    _ = 128 * ∑ i ∈ univ.image f, w i := by rw [sum_image hf.injOn, mul_sum]
    _ ≤ 128 * ∑ i ∈ disc E X j, w i :=
      mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hi fun i _ _ => hw i)
        (by norm_num)
    _ ≤ 128 * E.leafSum X j K.af := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      unfold Explorer.leafSum
      exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    _ ≤ 128 * (K.C4 * L) := mul_le_mul_of_nonneg_left hg.leaf_le (by norm_num)
    _ = 128 * K.C4 * L := by ring

/-- The numeric conditions of the canonical route with `A = ⌊a q⌋`. -/
theorem setupOf_numeric (hK : Choice E K) (hg : Good E K j L X) (hT : TreeHyp E j X T)
    (hforbid : ∀ s ∈ pairBoundary G E.a E.b T X, ((forbid s).card : ℝ) ≤ K.af * q)
    (hq : 1000 ≤ q) (hs : Small K q L) :
    (setupOf E K.af j X T forbid).Numeric ⌊K.af * q⌋₊ := by
  have hC4 := C4_nonneg hK
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hCL : 0 ≤ K.C4 * L := mul_nonneg hC4 hL
  have hS : (4 * ((3 + 129 * K.C4) * L + 2) : ℝ) ≤ K.af * q := hs
  have h0 : 0 ≤ K.af * q := by linarith
  have hA : (⌊K.af * q⌋₊ : ℝ) ≤ K.af * q := Nat.floor_le h0
  have hbmem : ∀ s ∈ (setupOf E K.af j X T forbid).bList, s ∈ pairBoundary G E.a E.b T X :=
    fun s hs => (mem_sort _).mp hs
  have hsmem : ∀ s ∈ (setupOf E K.af j X T forbid).sList, s ∈ E.F.S := by
    intro s hs
    have h := (mem_sort (s := ((E.RU X j ∪ E.H0 X j K.af) ∩ E.F.S) \
      pairBoundary G E.a E.b T X) (· ≤ ·)).mp hs
    exact (mem_inter.mp (mem_sdiff.mp h).1).2
  have hpal : ∀ s ∈ E.F.S, 2 * ⌊K.af * q⌋₊ ≤ (avail G (unifList q) X s).card := by
    intro s hs
    have h := hg.floor s hs
    have h2 : ((2 * ⌊K.af * q⌋₊ : ℕ) : ℝ) ≤ (avail G (unifList q) X s).card := by
      push_cast
      linarith
    exact_mod_cast h2
  have hcard := singles_card (forbid := forbid) (af := K.af) hT
  have hW : (E.Wc X j : ℝ) ≤ L := by exact_mod_cast hg.W_le
  have hH0 := H0_le hg
  have hBS : ((setupOf E K.af j X T forbid).bList.length : ℝ) +
      (setupOf E K.af j X T forbid).sList.length ≤ (1 + K.C4) * L := by
    have h : (((setupOf E K.af j X T forbid).bList.length +
        (setupOf E K.af j X T forbid).sList.length : ℕ) : ℝ) ≤
        ((E.Wc X j + (E.H0 X j K.af).card : ℕ) : ℝ) := by exact_mod_cast hcard
    push_cast at h
    linarith
  have hm := m_le (af := K.af) (T := T) (forbid := forbid) (hT.core hT.mark) (hT.user _ hT.mark)
  have hm' : ((setupOf E K.af j X T forbid).m' : ℝ) ≤ L := by
    exact_mod_cast hm.1.trans (hm.2.trans hg.W_le)
  have hcap := h1cap_le (T := T) (forbid := forbid) hK hg
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hq, E.F.degree, ?_⟩
  · intro s hs
    exact hpal s (hT.boundary (hbmem s hs))
  · intro s hs
    exact Nat.le_floor (hforbid s (hbmem s hs))
  · apply Nat.le_floor
    have hb0 : (0 : ℝ) ≤ (setupOf E K.af j X T forbid).sList.length := Nat.cast_nonneg _
    push_cast
    linarith
  · intro s hs
    exact hpal s (hsmem s hs)
  · apply Nat.le_floor
    push_cast
    linarith
  · intro s hs
    obtain ⟨hsH, hI, -⟩ := hset_spec E K.af j X T forbid hs
    have hSs : s ∈ E.F.S := by
      unfold Explorer.H at hsH
      exact (mem_sdiff.mp hsH).1
    have hfl : 2 * (K.af * q) ≤
        ((avail G (unifList q) (setupOf E K.af j X T forbid).X s).card : ℝ) := hg.floor s hSs
    apply (Nat.cast_le (α := ℝ)).mp
    push_cast
    linarith
  · intro i
    show DenseBlock G q (E.F.routePartition.part (E.F.islandIndex _))
    rw [E.F.part_islandIndex]
    exact E.F.dense _

/-- The parameter `A = ⌊a q⌋` is positive and at least `a q / 2`. -/
theorem floor_spec (hK : Choice E K) (hs : Small K q L) :
    0 < ⌊K.af * q⌋₊ ∧ K.af * q ≤ 2 * (⌊K.af * q⌋₊ : ℝ) := by
  have hC4 := C4_nonneg hK
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hCL : 0 ≤ K.C4 * L := mul_nonneg hC4 hL
  have hS : (4 * ((3 + 129 * K.C4) * L + 2) : ℝ) ≤ K.af * q := hs
  have h8 : 8 ≤ K.af * q := by linarith
  refine ⟨Nat.floor_pos.mpr (by linarith), ?_⟩
  have := Nat.lt_floor_add_one (K.af * q)
  linarith

/-- The tree and the boundary have at most `(1 + C_4) L` sites (`|T| + |B_T| ≤ W + |H_0|`):
the bound `M_t` of the likelihood ratio `route:ratio` and `l` of the tree region. -/
theorem tree_card (hg : Good E K j L X) (hT : TreeHyp E j X T) :
    (T.card : ℝ) + (setupOf E K.af j X T forbid).bList.length ≤ (1 + K.C4) * L ∧ T.card ≤ L := by
  have hd : Disjoint T (pairBoundary G E.a E.b T X) :=
    disjoint_left.mpr fun _ ht hb => (mem_pairBoundary.mp hb).1 ht
  have hsub : T ∪ pairBoundary G E.a E.b T X ⊆ E.RU X j ∪ E.H0 X j K.af :=
    union_subset (hT.sub_RU.trans subset_union_left) (hT.boundary_sub (af := K.af))
  have h1 := card_le_card hsub
  rw [card_union_of_disjoint hd] at h1
  have h2 : (E.RU X j ∪ E.H0 X j K.af).card ≤ E.Wc X j + (E.H0 X j K.af).card :=
    card_union_le _ _
  have hb : (setupOf E K.af j X T forbid).bList.length = (pairBoundary G E.a E.b T X).card :=
    length_sort _
  have hTW : T.card ≤ E.Wc X j := card_le_card hT.sub_RU
  have hW := hg.W_le
  have hH0 := H0_le hg
  refine ⟨?_, by omega⟩
  rw [hb]
  have h3 : ((T.card + (pairBoundary G E.a E.b T X).card : ℕ) : ℝ) ≤
      ((E.Wc X j + (E.H0 X j K.af).card : ℕ) : ℝ) := by exact_mod_cast h1.trans h2
  have hW' : (E.Wc X j : ℝ) ≤ L := by exact_mod_cast hW
  push_cast at h3
  linarith

end Endpoint.External.RouteExplore
