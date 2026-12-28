import Proofs.EstSeparate

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Est
open Forest Forest.Estimator

/-!
# Est: the lower bound `P_C S_C ≤ Z_C` for a failed component (Lemma 11.2)

Let `C` be a failed component (a hard component with no proper list colouring).

* `pfOn_failed_eq_hardZ`: on `C`, the modified partition function of §11 sees
  only the hard edges of `C`, with their original factors (`hardZ`, the `Z_C`
  of the paper): every other active edge inside `C` joins two tight vertices
  without being hard, so its target factor is `1`.
* `card_proper_erase_eq`: the number of one-blank colourings of `C` does not
  depend on the position of the blank, since exchanging the blank with a hard
  neighbour is injective and `C` is hard-connected; hence it equals
  `s.partialCount C` for every choice of blank.
* `partialCount_mul_sumFactors_le`: for each hard edge `e = (i, j)` of `C`,
  giving the blank `i` of a one-blank colouring the colour of `j` produces an
  assignment whose sole monochromatic hard edge is `e`; these assignments are
  `P_C` many per edge, distinct for distinct edges, and each has weight `β_e`.
-/

/-! ## The partition function of the hard edges -/

/-- `Z_C`: hard edges of `C` with their original factors. -/
def hardZ (s : Estimator.Setup) (C : Finset (Fin s.g.n)) : ℚ :=
  pfOn s.g.L s.hardEdges (fun e a b => if a = b then s.g.β e.1 e.2 else 1) C

/-- Hard edges are oriented upwards, being active edges. -/
theorem fl_hard_lt {s : Estimator.Setup} {e : Fin s.g.n × Fin s.g.n}
    (he : e ∈ s.hardEdges) : e.1 < e.2 :=
  (Finset.mem_filter.mp (hard_subset_active he)).2.1

/-- An active edge that is not hard is not a hard adjacency in either orientation. -/
theorem fl_not_adjacent {s : Estimator.Setup} {e : Fin s.g.n × Fin s.g.n}
    (he : e ∈ s.g.activeEdges) (hnot : e ∉ s.hardEdges) :
    ¬ adjacent s.hardEdges e.1 e.2 := by
  intro hadj
  rcases hadj with h | h
  · exact hnot h
  · have hlt : e.2 < e.1 := fl_hard_lt h
    have hlt' : e.1 < e.2 := (Finset.mem_filter.mp he).2.1
    exact absurd (hlt.trans hlt') (lt_irrefl _)

/-- **Only the hard edges count on a failed component.** -/
theorem pfOn_failed_eq_hardZ (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η)
    (hη1 : s.η < 1) {C : Finset (Fin s.g.n)} (hC : C ∈ s.failed) :
    pfOn s.g.L s.g.activeEdges (sep_w s) C = hardZ s C := by
  have hsub : s.hardEdges ⊆ s.g.activeEdges := fun e he => hard_subset_active he
  have hone : ∀ e ∈ onSet s.g.activeEdges C, e ∉ s.hardEdges → ∀ a b, sep_w s e a b = 1 := by
    intro e he hnot a b
    obtain ⟨heA, h1, -⟩ := (pf_mem_onSet _ _ e).mp he
    have ht : s.tight e.1 := tight_of_mem_failed s hvalid hη0 hη1 hC h1
    have hnadj := fl_not_adjacent heA hnot
    have htarget : s.target e.1 e.2 = 1 := by
      unfold Estimator.Setup.target
      rw [if_pos (And.intro hnadj (Or.inl ht))]
    unfold sep_w
    by_cases hab : a = b
    · rw [if_pos hab, htarget]
    · rw [if_neg hab]
  rw [pfOn_sub s.g.L (sep_w s) C hsub hone]
  unfold hardZ pfOn
  refine Finset.sum_congr rfl fun x _ => Finset.prod_congr rfl fun e he => ?_
  obtain ⟨heH, -, -⟩ := (pf_mem_onSet _ _ e).mp he
  have hadj : adjacent s.hardEdges e.1 e.2 := Or.inl heH
  have htarget : s.target e.1 e.2 = s.g.β e.1 e.2 := by
    unfold Estimator.Setup.target
    rw [if_neg (fun h => h.1 hadj)]
  unfold sep_w
  rw [htarget]

/-! ## The number of one-blank colourings does not depend on the blank -/

/-- The blank exchange of `exchange_blank`, written as a function. -/
def fl_swap (s : Estimator.Setup) (v u : Fin s.g.n) (x : Fin s.g.n → ℕ) : Fin s.g.n → ℕ :=
  Function.update (Function.update x v (x u)) u 0

/-- Off the domain of a one-blank colouring the value is the dummy `0`. -/
theorem fl_eq_zero_of_notMem {s : Estimator.Setup} {S : Finset (Fin s.g.n)}
    {x : Fin s.g.n → ℕ} (hx : x ∈ s.proper S) {i : Fin s.g.n} (hi : i ∉ S) : x i = 0 := by
  have h := (mem_proper_iff.mp hx).1 i
  rw [if_neg hi] at h
  exact Finset.mem_singleton.mp h

/-- **Exchanging the blank with a hard neighbour is injective.** -/
theorem fl_card_le_of_nbr (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η)
    (hη1 : s.η < 1) {C : Finset (Fin s.g.n)} (hC : C ∈ s.failed) {v : Fin s.g.n} (hv : v ∈ C)
    {u : Fin s.g.n} (hu : u ∈ hardNbr s v) :
    (s.proper (C.erase v)).card ≤ (s.proper (C.erase u)).card := by
  have huv : u ≠ v := fun h => notMem_hardNbr_self s v (h ▸ hu)
  refine Finset.card_le_card_of_injOn (fl_swap s v u) ?_ ?_
  · intro x hx
    have hx' : x ∈ s.proper (C.erase v) := hx
    obtain ⟨x', hx'mem, hx'v, hx'o⟩ := exchange_blank s hvalid hη0 hη1 hC hv hx' hu
    have heq : fl_swap s v u x = x' := by
      funext i
      unfold fl_swap
      by_cases hiu : i = u
      · subst hiu
        rw [Function.update_self]
        exact (fl_eq_zero_of_notMem hx'mem (Finset.notMem_erase i C)).symm
      · rw [Function.update_of_ne hiu]
        by_cases hiv : i = v
        · subst hiv
          rw [Function.update_self, hx'v]
        · rw [Function.update_of_ne hiv, hx'o i hiv hiu]
    show fl_swap s v u x ∈ s.proper (C.erase u)
    rw [heq]
    exact hx'mem
  · intro x hx y hy hxy
    have hx' : x ∈ s.proper (C.erase v) := hx
    have hy' : y ∈ s.proper (C.erase v) := hy
    funext i
    by_cases hiv : i = v
    · subst hiv
      rw [fl_eq_zero_of_notMem hx' (Finset.notMem_erase i C),
        fl_eq_zero_of_notMem hy' (Finset.notMem_erase i C)]
    · by_cases hiu : i = u
      · subst hiu
        have h := congrFun hxy v
        unfold fl_swap at h
        rw [Function.update_of_ne (Ne.symm huv), Function.update_of_ne (Ne.symm huv),
          Function.update_self, Function.update_self] at h
        exact h
      · have h := congrFun hxy i
        unfold fl_swap at h
        rw [Function.update_of_ne hiu, Function.update_of_ne hiu, Function.update_of_ne hiv,
          Function.update_of_ne hiv] at h
        exact h

/-- Equal counts across a hard edge. -/
theorem fl_card_eq_of_nbr (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η)
    (hη1 : s.η < 1) {C : Finset (Fin s.g.n)} (hC : C ∈ s.failed) {v : Fin s.g.n} (hv : v ∈ C)
    {u : Fin s.g.n} (hu : u ∈ hardNbr s v) :
    (s.proper (C.erase v)).card = (s.proper (C.erase u)).card := by
  have hCcomp := (Finset.mem_filter.mp hC).1
  have huC : u ∈ C := hardNbr_subset_component s hCcomp hv hu
  have hvu : v ∈ hardNbr s u := mem_hardNbr.mpr (hard_adj_symm s (mem_hardNbr.mp hu))
  exact le_antisymm (fl_card_le_of_nbr s hvalid hη0 hη1 hC hv hu)
    (fl_card_le_of_nbr s hvalid hη0 hη1 hC huC hvu)

/-- Equal counts along a hard path, which stays in the component. -/
theorem fl_card_eq_of_reach (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η)
    (hη1 : s.η < 1) {C : Finset (Fin s.g.n)} (hC : C ∈ s.failed) {i j : Fin s.g.n} (hi : i ∈ C)
    (h : Relation.ReflTransGen (adjacent s.hardEdges) i j) :
    j ∈ C ∧ (s.proper (C.erase i)).card = (s.proper (C.erase j)).card := by
  have hCcomp := (Finset.mem_filter.mp hC).1
  induction h with
  | refl => exact ⟨hi, rfl⟩
  | @tail b c _ hbc ih =>
    obtain ⟨hb, heq⟩ := ih
    have hcN : c ∈ hardNbr s b := mem_hardNbr.mpr hbc
    exact ⟨hardNbr_subset_component s hCcomp hb hcN,
      heq.trans (fl_card_eq_of_nbr s hvalid hη0 hη1 hC hb hcN)⟩

/-- Equal counts for any two blanks of a failed component. -/
theorem fl_card_eq_of_mem (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η)
    (hη1 : s.η < 1) {C : Finset (Fin s.g.n)} (hC : C ∈ s.failed) {i j : Fin s.g.n} (hi : i ∈ C)
    (hj : j ∈ C) : (s.proper (C.erase i)).card = (s.proper (C.erase j)).card := by
  obtain ⟨k, hk⟩ := exists_cls_of_mem_components s (Finset.mem_filter.mp hC).1
  have hki : Relation.ReflTransGen (adjacent s.hardEdges) k i := mem_cls.mp (hk ▸ hi)
  have hkj : Relation.ReflTransGen (adjacent s.hardEdges) k j := mem_cls.mp (hk ▸ hj)
  exact (fl_card_eq_of_reach s hvalid hη0 hη1 hC hi ((reach_symm s hki).trans hkj)).2

/-- **The one-blank count is `P_C` whatever the blank.** -/
theorem card_proper_erase_eq (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η)
    (hη1 : s.η < 1) {C : Finset (Fin s.g.n)} (hC : C ∈ s.failed) {i : Fin s.g.n} (hi : i ∈ C) :
    (s.proper (C.erase i)).card = s.partialCount C := by
  have hne : C.Nonempty := ⟨i, hi⟩
  unfold Estimator.Setup.partialCount
  rw [dif_pos hne]
  exact fl_card_eq_of_mem s hvalid hη0 hη1 hC hi (Finset.min'_mem C hne)

/-! ## Assignments with a single monochromatic hard edge -/

/-- Fill the blank `e.1` with the colour of `e.2`. -/
def fl_fill {n : ℕ} (e : Fin n × Fin n) (z : Fin n → ℕ) : Fin n → ℕ :=
  Function.update z e.1 (z e.2)

/-- The weight of an assignment under the original factors of the hard edges of `C`. -/
def fl_wt (s : Estimator.Setup) (C : Finset (Fin s.g.n)) (x : Fin s.g.n → ℕ) : ℚ :=
  ∏ f ∈ onSet s.hardEdges C, if x f.1 = x f.2 then s.g.β f.1 f.2 else 1

theorem fl_hardZ_eq (s : Estimator.Setup) (C : Finset (Fin s.g.n)) :
    hardZ s C = ∑ x ∈ Fintype.piFinset (fun i => if i ∈ C then s.g.L i else ({0} : Finset ℕ)),
      fl_wt s C x := rfl

/-- **The filled assignment has `e` as its sole monochromatic hard edge.** -/
theorem fl_mono_unique (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η)
    (hη1 : s.η < 1) {C : Finset (Fin s.g.n)} (hC : C ∈ s.failed) {e : Fin s.g.n × Fin s.g.n}
    (he : e ∈ onSet s.hardEdges C) {z : Fin s.g.n → ℕ} (hz : z ∈ s.proper (C.erase e.1))
    {f : Fin s.g.n × Fin s.g.n} (hf : f ∈ onSet s.hardEdges C)
    (hmono : fl_fill e z f.1 = fl_fill e z f.2) : f = e := by
  obtain ⟨heH, he1, he2⟩ := (pf_mem_onSet _ _ e).mp he
  obtain ⟨hfH, hf1, hf2⟩ := (pf_mem_onSet _ _ f).mp hf
  have hinj := injOn_hardNbr s hvalid hη0 hη1 hC he1 hz
  have he2N : e.2 ∈ hardNbr s e.1 := mem_hardNbr.mpr (Or.inl heH)
  have hfne : f.1 ≠ f.2 := hard_loopless s f hfH
  unfold fl_fill at hmono
  by_cases h1 : f.1 = e.1
  · -- `f` leaves the blank `e.1`
    have h2 : f.2 ≠ e.1 := fun h => hfne (h1.trans h.symm)
    have hf2N : f.2 ∈ hardNbr s e.1 := by
      refine mem_hardNbr.mpr (Or.inl ?_)
      have hpair : ((e.1, f.2) : Fin s.g.n × Fin s.g.n) = f := by rw [← h1]
      rw [hpair]
      exact hfH
    rw [h1, Function.update_self, Function.update_of_ne h2] at hmono
    have h22 : e.2 = f.2 := hinj he2N hf2N hmono
    exact Prod.ext h1 h22.symm
  · by_cases h2 : f.2 = e.1
    · -- `f` enters the blank `e.1`: then `f` is `e` reversed, impossible
      have hf1N : f.1 ∈ hardNbr s e.1 := by
        refine mem_hardNbr.mpr (Or.inr ?_)
        have hpair : ((f.1, e.1) : Fin s.g.n × Fin s.g.n) = f := by rw [← h2]
        rw [hpair]
        exact hfH
      rw [h2, Function.update_self, Function.update_of_ne h1] at hmono
      have h12 : f.1 = e.2 := hinj hf1N he2N hmono
      have hlt1 : e.1 < e.2 := fl_hard_lt heH
      have hlt2 : f.1 < f.2 := fl_hard_lt hfH
      rw [h12, h2] at hlt2
      exact absurd (hlt1.trans hlt2) (lt_irrefl _)
    · -- `f` avoids the blank: `z` is proper there
      rw [Function.update_of_ne h1, Function.update_of_ne h2] at hmono
      have hfS : f ∈ onSet s.hardEdges (C.erase e.1) :=
        (pf_mem_onSet _ _ f).mpr
          ⟨hfH, Finset.mem_erase.mpr ⟨h1, hf1⟩, Finset.mem_erase.mpr ⟨h2, hf2⟩⟩
      exact absurd hmono ((mem_proper_iff.mp hz).2 f hfS)

/-- The edge `e` is monochromatic in the filled assignment. -/
theorem fl_mono_self {s : Estimator.Setup} {C : Finset (Fin s.g.n)} {e : Fin s.g.n × Fin s.g.n}
    (he : e ∈ onSet s.hardEdges C) (z : Fin s.g.n → ℕ) : fl_fill e z e.1 = fl_fill e z e.2 := by
  have heH := ((pf_mem_onSet _ _ e).mp he).1
  have hne : e.2 ≠ e.1 := fun h => hard_loopless s e heH h.symm
  unfold fl_fill
  rw [Function.update_self, Function.update_of_ne hne]

/-- The filled assignment is an assignment of `C`. -/
theorem fl_fill_mem (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η)
    (hη1 : s.η < 1) {C : Finset (Fin s.g.n)} (hC : C ∈ s.failed) {e : Fin s.g.n × Fin s.g.n}
    (he : e ∈ onSet s.hardEdges C) {z : Fin s.g.n → ℕ} (hz : z ∈ s.proper (C.erase e.1)) :
    fl_fill e z ∈
      Fintype.piFinset (fun i => if i ∈ C then s.g.L i else ({0} : Finset ℕ)) := by
  obtain ⟨heH, he1, -⟩ := (pf_mem_onSet _ _ e).mp he
  have he2N : e.2 ∈ hardNbr s e.1 := mem_hardNbr.mpr (Or.inl heH)
  have hcol : z e.2 ∈ s.g.L e.1 := by
    rw [← image_hardNbr s hvalid hη0 hη1 hC he1 hz]
    exact Finset.mem_image_of_mem _ he2N
  rw [Fintype.mem_piFinset]
  intro i
  unfold fl_fill
  by_cases hi : i = e.1
  · subst hi
    rw [Function.update_self, if_pos he1]
    exact hcol
  · rw [Function.update_of_ne hi]
    have h := (mem_proper_iff.mp hz).1 i
    by_cases hiC : i ∈ C
    · rw [if_pos (Finset.mem_erase.mpr ⟨hi, hiC⟩)] at h
      rw [if_pos hiC]
      exact h
    · rw [if_neg (fun hm => hiC (Finset.mem_of_mem_erase hm))] at h
      rw [if_neg hiC]
      exact h

/-- The filled assignment has weight `β_e`. -/
theorem fl_wt_fill (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η)
    (hη1 : s.η < 1) {C : Finset (Fin s.g.n)} (hC : C ∈ s.failed) {e : Fin s.g.n × Fin s.g.n}
    (he : e ∈ onSet s.hardEdges C) {z : Fin s.g.n → ℕ} (hz : z ∈ s.proper (C.erase e.1)) :
    fl_wt s C (fl_fill e z) = s.g.β e.1 e.2 := by
  unfold fl_wt
  rw [Finset.prod_eq_single_of_mem e he]
  · rw [if_pos (fl_mono_self he z)]
  · intro f hf hfe
    have hne : fl_fill e z f.1 ≠ fl_fill e z f.2 :=
      fun hm => hfe (fl_mono_unique s hvalid hη0 hη1 hC he hz hf hm)
    rw [if_neg hne]

/-- Filling the blank is injective on the one-blank colourings. -/
theorem fl_fill_injOn {s : Estimator.Setup} {C : Finset (Fin s.g.n)} (e : Fin s.g.n × Fin s.g.n) :
    Set.InjOn (fl_fill e) ↑(s.proper (C.erase e.1)) := by
  intro x hx y hy hxy
  have hx' : x ∈ s.proper (C.erase e.1) := hx
  have hy' : y ∈ s.proper (C.erase e.1) := hy
  funext i
  by_cases hi : i = e.1
  · subst hi
    rw [fl_eq_zero_of_notMem hx' (Finset.notMem_erase _ C),
      fl_eq_zero_of_notMem hy' (Finset.notMem_erase _ C)]
  · have h := congrFun hxy i
    unfold fl_fill at h
    rw [Function.update_of_ne hi, Function.update_of_ne hi] at h
    exact h

/-- The assignments with sole monochromatic hard edge `e`. -/
def fl_A (s : Estimator.Setup) (C : Finset (Fin s.g.n)) (e : Fin s.g.n × Fin s.g.n) :
    Finset (Fin s.g.n → ℕ) :=
  (s.proper (C.erase e.1)).image (fl_fill e)

theorem fl_card_A (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η)
    (hη1 : s.η < 1) {C : Finset (Fin s.g.n)} (hC : C ∈ s.failed) {e : Fin s.g.n × Fin s.g.n}
    (he : e ∈ onSet s.hardEdges C) : (fl_A s C e).card = s.partialCount C := by
  unfold fl_A
  rw [Finset.card_image_of_injOn (fl_fill_injOn e)]
  exact card_proper_erase_eq s hvalid hη0 hη1 hC ((pf_mem_onSet _ _ e).mp he).2.1

theorem fl_A_disjoint (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η)
    (hη1 : s.η < 1) {C : Finset (Fin s.g.n)} (hC : C ∈ s.failed) :
    (↑(onSet s.hardEdges C) : Set (Fin s.g.n × Fin s.g.n)).PairwiseDisjoint (fl_A s C) := by
  intro e he f hf hef
  rw [Function.onFun, Finset.disjoint_left]
  intro x hxe hxf
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hxe
  obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hxf
  have hfmono : fl_fill e z f.1 = fl_fill e z f.2 := by
    rw [← hyx]
    exact fl_mono_self hf y
  exact hef (fl_mono_unique s hvalid hη0 hη1 hC he hz hf hfmono).symm

theorem fl_wt_nonneg (s : Estimator.Setup) (hvalid : s.g.valid) (C : Finset (Fin s.g.n))
    (x : Fin s.g.n → ℕ) : 0 ≤ fl_wt s C x := by
  unfold fl_wt
  refine Finset.prod_nonneg fun f hf => ?_
  by_cases hx : x f.1 = x f.2
  · rw [if_pos hx]
    exact beta_nonneg_of_hard hvalid.1 ((pf_mem_onSet _ _ f).mp hf).1
  · rw [if_neg hx]
    exact zero_le_one

/-- **The lower bound `P_C S_C ≤ Z_C`** of Lemma 11.2 (`count:failed`). -/
theorem partialCount_mul_sumFactors_le (s : Estimator.Setup) (hvalid : s.g.valid)
    (hη0 : 0 < s.η) (hη1 : s.η < 1) {C : Finset (Fin s.g.n)} (hC : C ∈ s.failed) :
    (s.partialCount C : ℚ) * s.sumFactors C ≤ hardZ s C := by
  have hsum : ∀ e ∈ onSet s.hardEdges C,
      ∑ x ∈ fl_A s C e, fl_wt s C x = (s.partialCount C : ℚ) * s.g.β e.1 e.2 := by
    intro e he
    have hconst : ∀ x ∈ fl_A s C e, fl_wt s C x = s.g.β e.1 e.2 := by
      intro x hx
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
      exact fl_wt_fill s hvalid hη0 hη1 hC he hz
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, fl_card_A s hvalid hη0 hη1 hC he,
      nsmul_eq_mul]
  have hsubD : (onSet s.hardEdges C).biUnion (fl_A s C) ⊆
      Fintype.piFinset (fun i => if i ∈ C then s.g.L i else ({0} : Finset ℕ)) := by
    intro x hx
    obtain ⟨e, he, hxe⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hxe
    exact fl_fill_mem s hvalid hη0 hη1 hC he hz
  calc (s.partialCount C : ℚ) * s.sumFactors C
      = ∑ e ∈ onSet s.hardEdges C, (s.partialCount C : ℚ) * s.g.β e.1 e.2 := by
        unfold Estimator.Setup.sumFactors
        rw [Finset.mul_sum]
    _ = ∑ e ∈ onSet s.hardEdges C, ∑ x ∈ fl_A s C e, fl_wt s C x :=
        (Finset.sum_congr rfl hsum).symm
    _ = ∑ x ∈ (onSet s.hardEdges C).biUnion (fl_A s C), fl_wt s C x :=
        (Finset.sum_biUnion (fl_A_disjoint s hvalid hη0 hη1 hC)).symm
    _ ≤ ∑ x ∈ Fintype.piFinset (fun i => if i ∈ C then s.g.L i else ({0} : Finset ℕ)),
          fl_wt s C x :=
        Finset.sum_le_sum_of_subset_of_nonneg hsubD
          (fun x _ _ => fl_wt_nonneg s hvalid C x)
    _ = hardZ s C := (fl_hardZ_eq s C).symm

end Forest.Est
