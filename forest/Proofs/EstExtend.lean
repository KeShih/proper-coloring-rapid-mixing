import Proofs.EstOrder

/-!
# Est: every proper prefix extends to a one-blank colouring, with the blank anywhere

This file formalises the first paragraph of the proof of Lemma 11.2
(`count:failed`): *every proper prefix extends greedily to a coloring except
at `r`; just before processing `i`, take such an extension and move its blank
from `r` to `i` along a shortest path, changing no earlier vertex.*

* `ext_exists_pos`: a member of `prefixSet s r i` occupies a position `< i`
  of `hardOrder s r`;
* `ext_ne_blank`: only the last position of `hardOrder s r` carries the blank;
* `ext_prefixSet_mono`: prefixes grow;
* `ext_extend_step`: a proper colouring of `prefixSet s r i` extends to one of
  `prefixSet s r k` for any `i ≤ k ≤ |hardOrder s r| - 1`, without changing the
  colours already present.  Each greedy step uses `one_le_later` (the vertex
  being coloured still has an uncoloured hard neighbour) together with
  `hardDeg_le_card` (the list is at least as long as the hard degree), so a
  free colour always remains;
* `ext_extend_to_blank`: the special case `k = |hardOrder s r| - 1`, where the
  prefix is exactly `C.erase r`;
* `ext_move_blank`: the blank can be moved from `r` to any `v ∈ C` by repeated
  `exchange_blank` along a shortest path, changing nothing at level
  `≥ lvl s r v` other than `v` itself;
* `exists_blank_agreeing`: the combination, in the form the counting argument
  consumes.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Est
open Forest Forest.Estimator

/-! ## Positions in a prefix -/

/-- A member of the prefix of length `i` sits at a position `< i`. -/
theorem ext_exists_pos (s : Estimator.Setup) (r : Fin s.g.n) {i : ℕ} {v : Fin s.g.n}
    (hv : v ∈ prefixSet s r i) :
    ∃ p, p < i ∧ ∃ hp : p < (hardOrder s r).length, (hardOrder s r)[p] = v := by
  obtain ⟨m, hm, hmv⟩ := List.getElem_of_mem ((mem_prefixSet_iff s r i v).mp hv)
  rw [List.length_take] at hm
  rw [List.getElem_take] at hmv
  exact ⟨m, by omega, by omega, hmv⟩

/-- **The blank is at the last position only.** -/
theorem ext_ne_blank (s : Estimator.Setup) (r : Fin s.g.n) {k : ℕ}
    (hk : k < (hardOrder s r).length - 1) : (hardOrder s r)[k]'(by omega) ≠ r := by
  intro h
  have hlast := hardOrder_last s r
  have heq : (hardOrder s r)[k]'(by omega)
      = (hardOrder s r)[(hardOrder s r).length - 1]'(by omega) := by
    rw [h, hlast]
  have := (hardOrder_nodup s r).getElem_inj_iff.mp heq
  omega

/-- Prefixes grow. -/
theorem ext_prefixSet_mono (s : Estimator.Setup) (r : Fin s.g.n) {i k : ℕ} (hik : i ≤ k) :
    prefixSet s r i ⊆ prefixSet s r k := by
  intro v hv
  obtain ⟨p, hp, hplen, hpv⟩ := ext_exists_pos s r hv
  refine (mem_prefixSet_iff s r k v).mpr ?_
  have hlen : p < ((hardOrder s r).take k).length := by
    rw [List.length_take]; omega
  have hmem := List.getElem_mem hlen
  rwa [List.getElem_take, hpv] at hmem

/-! ## Greedy extension towards the blank -/

/-- **Greedy extension.**  A proper colouring of the prefix of length `i`
extends to the prefix of length `k`, for any `k` short of the blank, without
changing the colours already present. -/
theorem ext_extend_step (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η)
    (hη1 : s.η < 1) {C : Finset (Fin s.g.n)} (hC : C ∈ s.failed) {r : Fin s.g.n} (hr : r ∈ C)
    {i k : ℕ} (hik : i ≤ k) (hk : k ≤ (hardOrder s r).length - 1)
    {x : Fin s.g.n → ℕ} (hx : x ∈ s.proper (prefixSet s r i)) :
    ∃ z ∈ s.proper (prefixSet s r k), ∀ j ∈ prefixSet s r i, z j = x j := by
  revert hk
  induction k, hik using Nat.le_induction with
  | base => exact fun _ => ⟨x, hx, fun _ _ => rfl⟩
  | succ k hik ih =>
    intro hk
    obtain ⟨z, hz, hagree⟩ := ih (by omega)
    have hkL : k < (hardOrder s r).length - 1 := by omega
    have hklen : k < (hardOrder s r).length := by omega
    obtain ⟨v, hv⟩ : ∃ v, (hardOrder s r)[k]'hklen = v := ⟨_, rfl⟩
    have hsucc : prefixSet s r (k + 1) = insert v (prefixSet s r k) := by
      rw [← hv]; exact prefixSet_succ s r hklen
    have hvne : v ≠ r := by rw [← hv]; exact ext_ne_blank s r hkL
    have hvnot : v ∉ prefixSet s r k := by
      rw [← hv]; exact notMem_prefixSet s r hklen (le_refl k)
    have h1 : 1 ≤ later s r k := one_le_later s r hklen (by rw [hv]; exact hvne)
    have h2 : later s r k + (hardNbr s v ∩ prefixSet s r k).card = hardDeg s v := by
      have h := later_add_earlier s r k
      rwa [vtx_eq s r hklen, hv] at h
    have h3 := hardDeg_le_card s hvalid hη0 hη1 v
    have h4 : (hardNbr s v ∩ prefixSet s r k).card < (s.g.L v).card := by omega
    have h5 : ((hardNbr s v ∩ prefixSet s r k).image z).card < (s.g.L v).card :=
      lt_of_le_of_lt Finset.card_image_le h4
    have hns : ¬ (s.g.L v ⊆ (hardNbr s v ∩ prefixSet s r k).image z) := fun hsub =>
      absurd (Finset.card_le_card hsub) (by omega)
    obtain ⟨c, hcL, hcn⟩ := Finset.not_subset.mp hns
    obtain ⟨z', hz'⟩ : ∃ z' : Fin s.g.n → ℕ, ∀ j, z' j = if j = v then c else z j :=
      ⟨_, fun _ => rfl⟩
    have hmem : z' ∈ s.proper (insert v (prefixSet s r k)) := by
      refine mem_proper_iff.mpr ⟨?_, ?_⟩
      · intro j
        by_cases hjv : j = v
        · have hjI : j ∈ insert v (prefixSet s r k) := by
            rw [hjv]; exact Finset.mem_insert_self _ _
          rw [hz' j, if_pos hjv, if_pos hjI, hjv]
          exact hcL
        · rw [hz' j, if_neg hjv]
          by_cases hjP : j ∈ prefixSet s r k
          · rw [if_pos (Finset.mem_insert_of_mem hjP)]
            have h := (mem_proper_iff.mp hz).1 j
            rwa [if_pos hjP] at h
          · have hjI : j ∉ insert v (prefixSet s r k) := by
              intro hm
              rcases Finset.mem_insert.mp hm with h | h
              · exact hjv h
              · exact hjP h
            rw [if_neg hjI]
            have h := (mem_proper_iff.mp hz).1 j
            rwa [if_neg hjP] at h
      · intro e he
        have hmf := Finset.mem_filter.mp he
        have heE : e ∈ s.hardEdges := hmf.1
        have he1 : e.1 ∈ insert v (prefixSet s r k) := hmf.2.1
        have he2 : e.2 ∈ insert v (prefixSet s r k) := hmf.2.2
        have hne12 : e.1 ≠ e.2 := hard_loopless s e heE
        rw [hz' e.1, hz' e.2]
        by_cases hq1 : e.1 = v
        · by_cases hq2 : e.2 = v
          · exact absurd (hq1.trans hq2.symm) hne12
          · rw [if_pos hq1, if_neg hq2]
            have h2P : e.2 ∈ prefixSet s r k := by
              rcases Finset.mem_insert.mp he2 with h | h
              · exact absurd h hq2
              · exact h
            have hpair : ((v, e.2) : Fin s.g.n × Fin s.g.n) = e := by rw [← hq1]
            have hadj : adjacent s.hardEdges v e.2 := Or.inl (hpair ▸ heE)
            have h2N : e.2 ∈ hardNbr s v ∩ prefixSet s r k :=
              Finset.mem_inter.mpr ⟨mem_hardNbr.mpr hadj, h2P⟩
            intro hcc
            exact hcn (by rw [hcc]; exact Finset.mem_image_of_mem z h2N)
        · by_cases hq2 : e.2 = v
          · rw [if_neg hq1, if_pos hq2]
            have h1P : e.1 ∈ prefixSet s r k := by
              rcases Finset.mem_insert.mp he1 with h | h
              · exact absurd h hq1
              · exact h
            have hpair : ((e.1, v) : Fin s.g.n × Fin s.g.n) = e := by rw [← hq2]
            have hadj : adjacent s.hardEdges v e.1 := Or.inr (hpair ▸ heE)
            have h1N : e.1 ∈ hardNbr s v ∩ prefixSet s r k :=
              Finset.mem_inter.mpr ⟨mem_hardNbr.mpr hadj, h1P⟩
            intro hcc
            exact hcn (by rw [← hcc]; exact Finset.mem_image_of_mem z h1N)
          · rw [if_neg hq1, if_neg hq2]
            refine (mem_proper_iff.mp hz).2 e (Finset.mem_filter.mpr ⟨heE, ?_, ?_⟩)
            · rcases Finset.mem_insert.mp he1 with h | h
              · exact absurd h hq1
              · exact h
            · rcases Finset.mem_insert.mp he2 with h | h
              · exact absurd h hq2
              · exact h
    refine ⟨z', ?_, ?_⟩
    · rw [hsucc]; exact hmem
    · intro j hj
      have hjk : j ∈ prefixSet s r k := ext_prefixSet_mono s r hik hj
      have hjv : j ≠ v := by
        intro h
        exact hvnot (by rw [← h]; exact hjk)
      rw [hz' j, if_neg hjv]
      exact hagree j hj

/-- **Extension all the way to the blank.**  A proper colouring of a prefix
extends to a one-blank colouring of `C` with blank `r`. -/
theorem ext_extend_to_blank (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η)
    (hη1 : s.η < 1) {C : Finset (Fin s.g.n)} (hC : C ∈ s.failed) {r : Fin s.g.n} (hr : r ∈ C)
    {i : ℕ} (hi : i ≤ (hardOrder s r).length - 1) {x : Fin s.g.n → ℕ}
    (hx : x ∈ s.proper (prefixSet s r i)) :
    ∃ z ∈ s.proper (C.erase r), ∀ j ∈ prefixSet s r i, z j = x j := by
  obtain ⟨z, hz, hag⟩ := ext_extend_step s hvalid hη0 hη1 hC hr hi (le_refl _) hx
  rw [prefixSet_last s (Finset.mem_filter.mp hC).1 hr] at hz
  exact ⟨z, hz, hag⟩

/-! ## Moving the blank -/

/-- **The blank travels along a shortest path.**  From a one-blank colouring
with blank `r` one reaches a one-blank colouring with blank at any `v ∈ C`,
changing nothing at level `≥ lvl s r v` apart from `v` itself. -/
theorem ext_move_blank (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η)
    (hη1 : s.η < 1) {C : Finset (Fin s.g.n)} (hC : C ∈ s.failed) {r : Fin s.g.n} (hr : r ∈ C) :
    ∀ v ∈ C, ∀ z ∈ s.proper (C.erase r),
      ∃ y ∈ s.proper (C.erase v), ∀ j, j ≠ v → lvl s r v ≤ lvl s r j → y j = z j := by
  have hCcomp : C ∈ components Finset.univ s.hardEdges := (Finset.mem_filter.mp hC).1
  have hcls : C = cls s r := cls_eq_of_mem s hCcomp hr
  have key : ∀ d : ℕ, ∀ v ∈ C, lvl s r v = d → ∀ z ∈ s.proper (C.erase r),
      ∃ y ∈ s.proper (C.erase v), ∀ j, j ≠ v → lvl s r v ≤ lvl s r j → y j = z j := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro v hv hvd z hz
      have hvcls : v ∈ cls s r := by rw [← hcls]; exact hv
      by_cases h0 : d = 0
      · have hvr : v = r := eq_of_lvl_eq_zero s hvcls (by omega)
        subst hvr
        exact ⟨z, hz, fun _ _ _ => rfl⟩
      · have hvr : v ≠ r := by
          intro h
          rw [h, lvl_self] at hvd
          exact h0 hvd.symm
        obtain ⟨u, hu, hlt⟩ := exists_hardNbr_lvl_lt s hvcls hvr
        have huC : u ∈ C := hardNbr_subset_component s hCcomp hv hu
        obtain ⟨y', hy', hag'⟩ := ih (lvl s r u) (by omega) u huC rfl z hz
        have hvu : v ∈ hardNbr s u := mem_hardNbr.mpr (hard_adj_symm s (mem_hardNbr.mp hu))
        obtain ⟨y, hy, -, hyoth⟩ := exchange_blank s hvalid hη0 hη1 hC huC hy' hvu
        refine ⟨y, hy, ?_⟩
        intro j hjv hlvl
        have hju : j ≠ u := by
          intro h
          rw [h] at hlvl
          omega
        rw [hyoth j hju hjv]
        exact hag' j hju (by omega)
  intro v hv z hz
  exact key (lvl s r v) v hv rfl z hz

/-! ## The statement the counting argument consumes -/

/-- **Every proper prefix extends to a one-blank colouring whose blank sits at
the next position.**  This is the first paragraph of the proof of Lemma 11.2. -/
theorem exists_blank_agreeing (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η)
    (hη1 : s.η < 1) {C : Finset (Fin s.g.n)} (hC : C ∈ s.failed) {r : Fin s.g.n} (hr : r ∈ C)
    {i : ℕ} (hi : i < (hardOrder s r).length) {x : Fin s.g.n → ℕ}
    (hx : x ∈ s.proper (prefixSet s r i)) :
    ∃ y ∈ s.proper (C.erase (hardOrder s r)[i]), ∀ j ∈ prefixSet s r i, y j = x j := by
  obtain ⟨z, hz, hagz⟩ := ext_extend_to_blank s hvalid hη0 hη1 hC hr (by omega) hx
  have hCcomp : C ∈ components Finset.univ s.hardEdges := (Finset.mem_filter.mp hC).1
  have hcls : C = cls s r := cls_eq_of_mem s hCcomp hr
  have hvC : (hardOrder s r)[i] ∈ C := by
    rw [hcls]; exact hardOrder_mem_cls s r hi
  obtain ⟨y, hy, hagy⟩ := ext_move_blank s hvalid hη0 hη1 hC hr _ hvC z hz
  refine ⟨y, hy, ?_⟩
  intro j hj
  obtain ⟨p, hp, hplen, hpj⟩ := ext_exists_pos s r hj
  have hlvl : lvl s r (hardOrder s r)[i] ≤ lvl s r j := by
    have h := hardOrder_lvl_le s r hplen hi hp
    rwa [hpj] at h
  have hjne : j ≠ (hardOrder s r)[i] := by
    intro h
    exact notMem_prefixSet s r hi (le_refl i) (by rw [← h]; exact hj)
  rw [hagy j hjne hlvl]
  exact hagz j hj

end Forest.Est
