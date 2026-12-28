import Proofs.EstOrder

/-!
# Est: the product formula for the one-blank count

Second half of Lemma 11.2 (`count:failed`).  Let `C ∈ s.failed` be a failed hard
component and `r ∈ C` the blank.  Colouring the vertices of `C` in the order
`hardOrder s r` (nonincreasing distance from `r`, so `r` last), the colourings of
the prefix `prefixSet s r i` are counted by

  `|proper (prefixSet s r i)| = ∏_{j < i} t_j`,

where `t_j = later s r j` is the number of hard neighbours of the `j`-th vertex
that are still uncoloured.  At `i = |hardOrder s r| - 1` the prefix is
`C.erase r` (`prefixSet_last`), which gives `P_C = ∏_{j ≠ r} t_j`.

The two ingredients are:

* `card_proper_succ`: the restriction map `proper (prefixSet s r (i+1)) →
  proper (prefixSet s r i)` is a fibration whose fibre over `x` is the set
  `avail s r i x` of colours of the `i`-th vertex that are not already used by
  an *earlier* hard neighbour;
* `card_avail`: each such fibre has exactly `t_i` elements.  This is where the
  greedy extension `hext` is used: extending `x` to a one-blank colouring of
  `C.erase (vtx s r i)` exhibits the colours of the hard neighbours of
  `vtx s r i` as exactly its list (`image_hardNbr`), each once
  (`injOn_hardNbr`), so the earlier neighbours block exactly
  `|hardNbr ∩ prefixSet|` colours of a tight list (`tight_of_failed`).

`hext` is proved in `Proofs.EstExtend` and is taken here as a hypothesis.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Est
open Forest Forest.Estimator

/-! ## Updating one coordinate -/

/-- The assignment `x` with the value at `v` changed to `c`. -/
def cnt_upd {m : ℕ} (x : Fin m → ℕ) (v : Fin m) (c : ℕ) : Fin m → ℕ :=
  fun j => if j = v then c else x j

theorem cnt_upd_apply {m : ℕ} (x : Fin m → ℕ) (v : Fin m) (c : ℕ) (j : Fin m) :
    cnt_upd x v c j = if j = v then c else x j := rfl

theorem cnt_upd_self {m : ℕ} (x : Fin m → ℕ) (v : Fin m) (c : ℕ) :
    cnt_upd x v c v = c := by
  rw [cnt_upd_apply, if_pos rfl]

theorem cnt_upd_of_ne {m : ℕ} (x : Fin m → ℕ) (v : Fin m) (c : ℕ) {j : Fin m}
    (h : j ≠ v) : cnt_upd x v c j = x j := by
  rw [cnt_upd_apply, if_neg h]

theorem cnt_upd_injective {m : ℕ} (x : Fin m → ℕ) (v : Fin m) :
    Function.Injective (cnt_upd x v) := by
  intro c₁ c₂ h
  have h' := congrFun h v
  rwa [cnt_upd_self, cnt_upd_self] at h'

/-! ## The available colours -/

/-- The colours of the list of the `i`-th vertex that no *earlier* hard
neighbour already carries. -/
def avail (s : Estimator.Setup) (r : Fin s.g.n) (i : ℕ) (x : Fin s.g.n → ℕ) : Finset ℕ :=
  (s.g.L (vtx s r i)).filter fun c => ∀ j ∈ hardNbr s (vtx s r i) ∩ prefixSet s r i, x j ≠ c

theorem cnt_mem_avail {s : Estimator.Setup} {r : Fin s.g.n} {i : ℕ}
    {x : Fin s.g.n → ℕ} {c : ℕ} :
    c ∈ avail s r i x ↔ c ∈ s.g.L (vtx s r i) ∧
      ∀ j ∈ hardNbr s (vtx s r i) ∩ prefixSet s r i, x j ≠ c := by
  simp only [avail, Finset.mem_filter]

/-! ## Small facts about `proper` -/

/-- Off the index set a proper assignment is the dummy `0`. -/
theorem cnt_eq_zero_of_notMem {s : Estimator.Setup} {P : Finset (Fin s.g.n)}
    {x : Fin s.g.n → ℕ} (hx : x ∈ s.proper P) {j : Fin s.g.n} (hj : j ∉ P) : x j = 0 := by
  have h := (mem_proper_iff.mp hx).1 j
  rw [if_neg hj] at h
  exact Finset.mem_singleton.mp h

/-- The empty index set admits exactly one assignment, the dummy. -/
theorem cnt_proper_empty (s : Estimator.Setup) :
    s.proper (∅ : Finset (Fin s.g.n)) = {fun _ => 0} := by
  ext x
  rw [Finset.mem_singleton]
  constructor
  · intro hx
    funext j
    exact cnt_eq_zero_of_notMem hx (Finset.notMem_empty j)
  · intro hx
    subst hx
    refine mem_proper_iff.mpr ⟨?_, ?_⟩
    · intro j
      rw [if_neg (Finset.notMem_empty j)]
      exact Finset.mem_singleton_self 0
    · intro e he
      exact absurd (Finset.mem_filter.mp he).2.1 (Finset.notMem_empty e.1)

theorem cnt_card_proper_empty (s : Estimator.Setup) :
    (s.proper (∅ : Finset (Fin s.g.n))).card = 1 := by
  rw [cnt_proper_empty, Finset.card_singleton]

/-! ## Convenient forms of the order lemmas -/

theorem cnt_prefixSet_succ_vtx (s : Estimator.Setup) (r : Fin s.g.n) {i : ℕ}
    (hi : i < (hardOrder s r).length) :
    prefixSet s r (i + 1) = insert (vtx s r i) (prefixSet s r i) := by
  rw [vtx_eq s r hi]
  exact prefixSet_succ s r hi

theorem cnt_vtx_notMem_prefixSet (s : Estimator.Setup) (r : Fin s.g.n) {i : ℕ}
    (hi : i < (hardOrder s r).length) : vtx s r i ∉ prefixSet s r i := by
  rw [vtx_eq s r hi]
  exact notMem_prefixSet s r hi (le_refl i)

/-! ## The one-step fibration -/

/-- **Adding one vertex.**  Proper assignments on `insert v P` are the proper
assignments on `P` together with a colour for `v` avoiding the earlier hard
neighbours. -/
theorem cnt_proper_insert (s : Estimator.Setup) {v : Fin s.g.n} {P : Finset (Fin s.g.n)}
    (hvP : v ∉ P) (A : (Fin s.g.n → ℕ) → Finset ℕ)
    (hA : ∀ (x : Fin s.g.n → ℕ) (c : ℕ), c ∈ A x ↔
      c ∈ s.g.L v ∧ ∀ j ∈ hardNbr s v ∩ P, x j ≠ c) :
    s.proper (insert v P) = (s.proper P).biUnion fun x => (A x).image (cnt_upd x v) := by
  ext z
  rw [Finset.mem_biUnion]
  constructor
  · intro hz
    obtain ⟨hz1, hz2⟩ := mem_proper_iff.mp hz
    have hzv : ∀ j, j ≠ v → cnt_upd z v 0 j = z j := fun j h => cnt_upd_of_ne z v 0 h
    have hnotins : ∀ j : Fin s.g.n, j ≠ v → j ∉ P → j ∉ insert v P := by
      intro j hjv hjP hm
      rcases Finset.mem_insert.mp hm with h' | h'
      · exact hjv h'
      · exact hjP h'
    have hmem : cnt_upd z v 0 ∈ s.proper P := by
      refine mem_proper_iff.mpr ⟨?_, ?_⟩
      · intro j
        by_cases hjv : j = v
        · subst hjv
          rw [cnt_upd_self, if_neg hvP]
          exact Finset.mem_singleton_self 0
        · rw [hzv j hjv]
          by_cases hjP : j ∈ P
          · rw [if_pos hjP]
            have h := hz1 j
            rw [if_pos (Finset.mem_insert_of_mem hjP)] at h
            exact h
          · rw [if_neg hjP]
            have h := hz1 j
            rw [if_neg (hnotins j hjv hjP)] at h
            exact h
      · intro e he
        obtain ⟨heE, he12⟩ := Finset.mem_filter.mp he
        have h1 : e.1 ≠ v := fun h => hvP (h ▸ he12.1)
        have h2 : e.2 ≠ v := fun h => hvP (h ▸ he12.2)
        rw [hzv _ h1, hzv _ h2]
        exact hz2 e (Finset.mem_filter.mpr ⟨heE,
          Finset.mem_insert_of_mem he12.1, Finset.mem_insert_of_mem he12.2⟩)
    refine ⟨cnt_upd z v 0, hmem, Finset.mem_image.mpr ⟨z v, ?_, ?_⟩⟩
    · refine (hA _ _).mpr ⟨?_, ?_⟩
      · have h := hz1 v
        rw [if_pos (Finset.mem_insert_self v P)] at h
        exact h
      · intro j hj
        obtain ⟨hjN, hjP⟩ := Finset.mem_inter.mp hj
        have hjv : j ≠ v := fun h => hvP (h ▸ hjP)
        rw [hzv j hjv]
        intro hcc
        rcases mem_hardNbr.mp hjN with hE | hE
        · exact hz2 (v, j) (Finset.mem_filter.mpr
            ⟨hE, Finset.mem_insert_self v P, Finset.mem_insert_of_mem hjP⟩) hcc.symm
        · exact hz2 (j, v) (Finset.mem_filter.mpr
            ⟨hE, Finset.mem_insert_of_mem hjP, Finset.mem_insert_self v P⟩) hcc
    · funext j
      by_cases hjv : j = v
      · subst hjv
        rw [cnt_upd_self]
      · rw [cnt_upd_of_ne _ _ _ hjv, hzv j hjv]
  · rintro ⟨x, hx, hzimg⟩
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hzimg
    obtain ⟨hc1, hc2⟩ := (hA x c).mp hc
    obtain ⟨hx1, hx2⟩ := mem_proper_iff.mp hx
    refine mem_proper_iff.mpr ⟨?_, ?_⟩
    · intro j
      by_cases hjv : j = v
      · subst hjv
        rw [cnt_upd_self, if_pos (Finset.mem_insert_self j P)]
        exact hc1
      · rw [cnt_upd_of_ne _ _ _ hjv]
        by_cases hjP : j ∈ P
        · rw [if_pos (Finset.mem_insert_of_mem hjP)]
          have h := hx1 j
          rw [if_pos hjP] at h
          exact h
        · have hnot : j ∉ insert v P := by
            intro hm
            rcases Finset.mem_insert.mp hm with h' | h'
            · exact hjv h'
            · exact hjP h'
          rw [if_neg hnot]
          have h := hx1 j
          rw [if_neg hjP] at h
          exact h
    · intro e he
      obtain ⟨heE, he12⟩ := Finset.mem_filter.mp he
      have hne : e.1 ≠ e.2 := hard_loopless s e heE
      by_cases h1 : e.1 = v
      · have h2 : e.2 ≠ v := fun h => hne (h1.trans h.symm)
        have h2P : e.2 ∈ P := by
          rcases Finset.mem_insert.mp he12.2 with h' | h'
          · exact absurd h' h2
          · exact h'
        have h2N : e.2 ∈ hardNbr s v := by
          refine mem_hardNbr.mpr (Or.inl ?_)
          have hpair : ((v, e.2) : Fin s.g.n × Fin s.g.n) = e := by rw [← h1]
          exact hpair ▸ heE
        rw [h1, cnt_upd_self, cnt_upd_of_ne _ _ _ h2]
        exact fun hcc => hc2 e.2 (Finset.mem_inter.mpr ⟨h2N, h2P⟩) hcc.symm
      · by_cases h2 : e.2 = v
        · have h1P : e.1 ∈ P := by
            rcases Finset.mem_insert.mp he12.1 with h' | h'
            · exact absurd h' h1
            · exact h'
          have h1N : e.1 ∈ hardNbr s v := by
            refine mem_hardNbr.mpr (Or.inr ?_)
            have hpair : ((e.1, v) : Fin s.g.n × Fin s.g.n) = e := by rw [← h2]
            exact hpair ▸ heE
          rw [h2, cnt_upd_self, cnt_upd_of_ne _ _ _ h1]
          exact hc2 e.1 (Finset.mem_inter.mpr ⟨h1N, h1P⟩)
        · have h1P : e.1 ∈ P := by
            rcases Finset.mem_insert.mp he12.1 with h' | h'
            · exact absurd h' h1
            · exact h'
          have h2P : e.2 ∈ P := by
            rcases Finset.mem_insert.mp he12.2 with h' | h'
            · exact absurd h' h2
            · exact h'
          rw [cnt_upd_of_ne _ _ _ h1, cnt_upd_of_ne _ _ _ h2]
          exact hx2 e (Finset.mem_filter.mpr ⟨heE, h1P, h2P⟩)

/-- **The one-step fibration.**  Extending a proper assignment of the prefix by
the `i`-th vertex multiplies the count by the number of available colours. -/
theorem card_proper_succ (s : Estimator.Setup) {C : Finset (Fin s.g.n)}
    (hC : C ∈ components Finset.univ s.hardEdges) {r : Fin s.g.n} {i : ℕ}
    (hi : i < (hardOrder s r).length) :
    (s.proper (prefixSet s r (i + 1))).card
      = ∑ x ∈ s.proper (prefixSet s r i), (avail s r i x).card := by
  have hvP := cnt_vtx_notMem_prefixSet s r hi
  have heq := cnt_proper_insert s hvP (avail s r i) (fun _ _ => cnt_mem_avail)
  rw [cnt_prefixSet_succ_vtx s r hi, heq, Finset.card_biUnion]
  · refine Finset.sum_congr rfl ?_
    intro x _
    exact Finset.card_image_of_injective _ (cnt_upd_injective x (vtx s r i))
  · intro x hx z hz hxz
    refine Finset.disjoint_left.mpr ?_
    intro w hw hw'
    obtain ⟨c₁, -, hc₁⟩ := Finset.mem_image.mp hw
    obtain ⟨c₂, -, hc₂⟩ := Finset.mem_image.mp hw'
    refine hxz (funext fun j => ?_)
    by_cases hjv : j = vtx s r i
    · subst hjv
      rw [cnt_eq_zero_of_notMem (Finset.mem_coe.mp hx) hvP,
        cnt_eq_zero_of_notMem (Finset.mem_coe.mp hz) hvP]
    · have hw1 : w j = x j := by rw [← hc₁, cnt_upd_of_ne _ _ _ hjv]
      have hw2 : w j = z j := by rw [← hc₂, cnt_upd_of_ne _ _ _ hjv]
      rw [← hw1, hw2]

/-! ## Every fibre has exactly `t_i` elements -/

/-- **The fibre count.**  In a failed component the number of colours still
available at the `i`-th vertex is its number of later hard neighbours. -/
theorem card_avail (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η) (hη1 : s.η < 1)
    {C : Finset (Fin s.g.n)} (hC : C ∈ s.failed) {r : Fin s.g.n} (hr : r ∈ C)
    (hext : ∀ (i : ℕ) (hi : i < (hardOrder s r).length), ∀ x : Fin s.g.n → ℕ,
      x ∈ s.proper (prefixSet s r i) →
      ∃ y ∈ s.proper (C.erase (hardOrder s r)[i]), ∀ j ∈ prefixSet s r i, y j = x j)
    {i : ℕ} (hi : i < (hardOrder s r).length) {x : Fin s.g.n → ℕ}
    (hx : x ∈ s.proper (prefixSet s r i)) :
    (avail s r i x).card = later s r i := by
  obtain ⟨hCcomp, -⟩ := Finset.mem_filter.mp hC
  have hveq : vtx s r i = (hardOrder s r)[i] := vtx_eq s r hi
  have hvC : vtx s r i ∈ C := by
    rw [cls_eq_of_mem s hCcomp hr, hveq]
    exact hardOrder_mem_cls s r hi
  obtain ⟨y, hy0, hyx⟩ := hext i hi x hx
  have hy : y ∈ s.proper (C.erase (vtx s r i)) := by
    rw [hveq]
    exact hy0
  have himg : (hardNbr s (vtx s r i)).image y = s.g.L (vtx s r i) :=
    image_hardNbr s hvalid hη0 hη1 hC hvC hy
  have hinj : Set.InjOn y (hardNbr s (vtx s r i)) :=
    injOn_hardNbr s hvalid hη0 hη1 hC hvC hy
  -- the colours used by the earlier hard neighbours lie in the list
  have hsub : (hardNbr s (vtx s r i) ∩ prefixSet s r i).image x ⊆ s.g.L (vtx s r i) := by
    intro c hc
    obtain ⟨j, hj, hjc⟩ := Finset.mem_image.mp hc
    obtain ⟨hjN, hjP⟩ := Finset.mem_inter.mp hj
    rw [← himg]
    refine Finset.mem_image.mpr ⟨j, hjN, ?_⟩
    rw [hyx j hjP]
    exact hjc
  -- the available colours are the list minus those
  have hset : avail s r i x
      = s.g.L (vtx s r i) \ (hardNbr s (vtx s r i) ∩ prefixSet s r i).image x := by
    ext c
    rw [cnt_mem_avail, Finset.mem_sdiff]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      intro hmem
      obtain ⟨j, hj, hjc⟩ := Finset.mem_image.mp hmem
      exact h2 j hj hjc
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun j hj hjc => h2 (Finset.mem_image.mpr ⟨j, hj, hjc⟩)⟩
  -- distinct earlier neighbours use distinct colours
  have hcardimg : ((hardNbr s (vtx s r i) ∩ prefixSet s r i).image x).card
      = (hardNbr s (vtx s r i) ∩ prefixSet s r i).card := by
    refine Finset.card_image_of_injOn ?_
    intro a ha b hb hab
    obtain ⟨haN, haP⟩ := Finset.mem_inter.mp (Finset.mem_coe.mp ha)
    obtain ⟨hbN, hbP⟩ := Finset.mem_inter.mp (Finset.mem_coe.mp hb)
    rw [← hyx a haP, ← hyx b hbP] at hab
    exact hinj (Finset.mem_coe.mpr haN) (Finset.mem_coe.mpr hbN) hab
  rw [hset, Finset.card_sdiff_of_subset hsub, hcardimg,
    tight_of_failed s hvalid hη0 hη1 hC hvC]
  have h := later_add_earlier s r i
  omega

/-! ## The prefix counts -/

/-- **The prefix counts.**  Along the order the proper assignments of the
prefixes are counted by the partial products of the factors `t_j`. -/
theorem card_proper_prefix (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η)
    (hη1 : s.η < 1) {C : Finset (Fin s.g.n)} (hC : C ∈ s.failed) {r : Fin s.g.n} (hr : r ∈ C)
    (hext : ∀ (i : ℕ) (hi : i < (hardOrder s r).length), ∀ x : Fin s.g.n → ℕ,
      x ∈ s.proper (prefixSet s r i) →
      ∃ y ∈ s.proper (C.erase (hardOrder s r)[i]), ∀ j ∈ prefixSet s r i, y j = x j) :
    ∀ i ≤ (hardOrder s r).length, (s.proper (prefixSet s r i)).card
      = ∏ j ∈ Finset.range i, later s r j := by
  intro i
  induction i with
  | zero =>
    intro _
    rw [prefixSet_zero, cnt_card_proper_empty, Finset.range_zero, Finset.prod_empty]
  | succ m ih =>
    intro hm
    have hmlt : m < (hardOrder s r).length := by omega
    rw [card_proper_succ s (Finset.mem_filter.mp hC).1 hmlt,
      Finset.sum_const_nat (fun x hx => card_avail s hvalid hη0 hη1 hC hr hext hmlt hx),
      ih (by omega), Finset.prod_range_succ]

/-! ## The product formula -/

/-- **The product formula for one blank.**  Removing the blank `r` from a failed
component leaves exactly `∏_{j ≠ r} t_j` proper assignments. -/
theorem card_proper_erase (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η)
    (hη1 : s.η < 1) {C : Finset (Fin s.g.n)} (hC : C ∈ s.failed) {r : Fin s.g.n} (hr : r ∈ C)
    (hext : ∀ (i : ℕ) (hi : i < (hardOrder s r).length), ∀ x : Fin s.g.n → ℕ,
      x ∈ s.proper (prefixSet s r i) →
      ∃ y ∈ s.proper (C.erase (hardOrder s r)[i]), ∀ j ∈ prefixSet s r i, y j = x j) :
    (s.proper (C.erase r)).card
      = ∏ j ∈ Finset.range ((hardOrder s r).length - 1), later s r j := by
  obtain ⟨hCcomp, -⟩ := Finset.mem_filter.mp hC
  have h := card_proper_prefix s hvalid hη0 hη1 hC hr hext
    ((hardOrder s r).length - 1) (Nat.sub_le _ _)
  rwa [prefixSet_last s hCcomp hr] at h

/-- **`P_C` is the product of the numbers of later neighbours.** -/
theorem partialCount_eq_prod (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η)
    (hη1 : s.η < 1) {C : Finset (Fin s.g.n)} (hC : C ∈ s.failed) (hne : C.Nonempty)
    (hext : ∀ (i : ℕ) (hi : i < (hardOrder s (C.min' hne)).length), ∀ x : Fin s.g.n → ℕ,
      x ∈ s.proper (prefixSet s (C.min' hne) i) →
      ∃ y ∈ s.proper (C.erase (hardOrder s (C.min' hne))[i]),
        ∀ j ∈ prefixSet s (C.min' hne) i, y j = x j) :
    s.partialCount C
      = ∏ j ∈ Finset.range ((hardOrder s (C.min' hne)).length - 1), later s (C.min' hne) j := by
  unfold Estimator.Setup.partialCount
  rw [dif_pos hne]
  exact card_proper_erase s hvalid hη0 hη1 hC (C.min'_mem hne) hext

end Forest.Est
