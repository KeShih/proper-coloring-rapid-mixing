import Proofs.EstMGraph
import Proofs.EstProduct

/-!
# Est: the numbers of §11 attached to the failed components, computed by one fixed program

Given the parsed data `d : CData` (`Proofs/EstMGraph.lean`) and the failed hard components as
a list `F : List (List ℕ)` of sorted vertex lists, this file computes, in polynomial time,

* `cLater d r j`, the factor `t_j` of Lemma 11.2, and `cPartial d C`, the one-blank count
  `P_C = ∏_{j < |C| - 1} t_j` by the product formula (`partialCount_prod`), the blank being the
  head of the sorted list `C`, i.e. its least vertex;
* `cSumFactors d C = ∑_{hard e ⊆ C} β_e`;
* `cCorrection d F = ∏_{C ∈ F} P_C · (∑_{hard e ⊆ C} β_e)` and the test `cZeroCase d F`;
* the remainder `cRemainder d F` (vertices in no failed component) and its size `cH d F`;
* the sorted color names `cNames d` and their number `cQ d`.

Each is identified with its specification in `Targets/Preparation.lean` on `cdata s`.  The
statements about `F` assume that `F` lists exactly the `vlist C` of the failed components `C`,
without repetition, and inside `cComps`.  Polynomial time holds for every input: products of
naturals and sums and products of rationals are handled by `PT.natProd`, `PT.ratSum_map`,
`PT.ratProd_map`, whose bit-length bounds need no hypothesis.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Est
open Forest Forest.Estimator Forest.BitLib

/-! ## The factors `t_j` and the one-blank counts `P_C` -/

/-- The factor `t_j` of Lemma 11.2: the hard neighbours of the `j`-th vertex of the order
from `r` that are not among its first `j` entries. -/
def cLater (d : CData) (r j : ℕ) : ℕ :=
  ((cHardNbr d ((cHardOrder d r).getD j r)).filter
    fun u => !decide (u ∈ (cHardOrder d r).take j)).length

/-- `P_C` by the product formula; the blank is the head (the least vertex) of `C`. -/
def cPartial (d : CData) (C : List ℕ) : ℕ :=
  ((List.range ((cHardOrder d (C.headD 0)).length - 1)).map
    fun j => cLater d (C.headD 0) j).prod

theorem mc_getD_map_val {n : ℕ} (l : List (Fin n)) (j : ℕ) (r : Fin n) :
    (l.map Fin.val).getD j r.val = (l.getD j r).val := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[j]? <;> rfl

theorem cLater_spec (s : Estimator.Setup) (r : Fin s.g.n) (j : ℕ) :
    cLater (cdata s) r.val j = later s r j := by
  unfold cLater later laterNbr
  rw [cHardOrder_spec, mc_getD_map_val, cHardNbr_spec, ← mg_vlist_length]
  congr 1
  refine mg_eq_vlist ((mg_vlist_pairwise _).filter _) fun x => ?_
  rw [List.mem_filter, mg_mem_vlist]
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨hx, hxH⟩, hxT⟩
    refine ⟨hx, hxH, fun hP => hxT ?_⟩
    rw [← List.map_take]
    exact List.mem_map.mpr ⟨⟨x, hx⟩, (mem_prefixSet_iff s r j _).mp hP, rfl⟩
  · rintro ⟨hx, hxH, hxP⟩
    refine ⟨⟨hx, hxH⟩, fun hT => hxP ?_⟩
    rw [← List.map_take] at hT
    obtain ⟨v, hv, hvx⟩ := List.mem_map.mp hT
    have e : v = ⟨x, hx⟩ := Fin.ext hvx
    subst e
    exact (mem_prefixSet_iff s r j _).mpr hv

theorem mc_headD_vlist {n : ℕ} {S : Finset (Fin n)} (h : S.Nonempty) :
    (vlist S).headD 0 = (S.min' h).val := by
  have e := mg_vlist_head? h
  cases hl : vlist S with
  | nil => rw [hl] at e; simp at e
  | cons a t =>
    rw [hl, List.head?_cons, Option.some.injEq] at e
    exact e

theorem mc_prod_range {M : Type*} [CommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range n).map f).prod = ∏ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih, Finset.prod_range_succ]
    simp

theorem mc_failed_comp {s : Estimator.Setup} {C : Finset (Fin s.g.n)} (hC : C ∈ s.failed) :
    C ∈ components Finset.univ s.hardEdges :=
  (Finset.mem_filter.mp hC).1

theorem mc_comp_nonempty (s : Estimator.Setup) {C : Finset (Fin s.g.n)}
    (hC : C ∈ components Finset.univ s.hardEdges) : C.Nonempty := by
  obtain ⟨i, rfl⟩ := exists_cls_of_mem_components s hC
  exact ⟨i, mem_cls_self s i⟩

/-- **`P_C` from the product formula.** -/
theorem cPartial_spec (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η)
    (hη1 : s.η < 1) {C : Finset (Fin s.g.n)} (hC : C ∈ s.failed) :
    cPartial (cdata s) (vlist C) = s.partialCount C := by
  have hne := mc_comp_nonempty s (mc_failed_comp hC)
  rw [partialCount_prod s hvalid hη0 hη1 hC hne]
  unfold cPartial
  rw [mc_headD_vlist hne, cHardOrder_spec, List.length_map, ← mc_prod_range]
  congr 1
  exact List.map_congr_left fun j _ => cLater_spec s _ j

/-! ## Sums of the hard factors inside a component -/

/-- The sum of the factors of the hard edges with both ends in `C`. -/
def cSumFactors (d : CData) (C : List ℕ) : ℚ :=
  (((cHard d).filter fun e => decide (e.1 ∈ C) && decide (e.2 ∈ C)).map
    fun e => cBetaAt d e.1 e.2).sum

theorem cSumFactors_spec (s : Estimator.Setup) (C : Finset (Fin s.g.n)) :
    cSumFactors (cdata s) (vlist C) = s.sumFactors C := by
  let φ : Fin s.g.n × Fin s.g.n → ℕ × ℕ := fun e => (e.1.val, e.2.val)
  have hφ : Function.Injective φ := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [φ, Prod.mk.injEq] at h
    rw [Fin.ext h.1, Fin.ext h.2]
  have hnd := (mg_cHard_nodup (cdata s)).filter
    (fun e : ℕ × ℕ => decide (e.1 ∈ vlist C) && decide (e.2 ∈ vlist C))
  have hset : ((cHard (cdata s)).filter
      (fun e : ℕ × ℕ => decide (e.1 ∈ vlist C) && decide (e.2 ∈ vlist C))).toFinset =
      (onSet s.hardEdges C).image φ := by
    ext ⟨i, j⟩
    rw [List.mem_toFinset, List.mem_filter, mem_cHard, Finset.mem_image]
    simp only [Bool.and_eq_true, decide_eq_true_eq, mg_mem_vlist]
    unfold onSet
    constructor
    · rintro ⟨⟨hi, hj, he⟩, ⟨_, hiC⟩, ⟨_, hjC⟩⟩
      exact ⟨(⟨i, hi⟩, ⟨j, hj⟩), Finset.mem_filter.mpr ⟨he, hiC, hjC⟩, rfl⟩
    · rintro ⟨⟨a, b⟩, he, hab⟩
      simp only [φ, Prod.mk.injEq] at hab
      obtain ⟨rfl, rfl⟩ := hab
      obtain ⟨he, haC, hbC⟩ := Finset.mem_filter.mp he
      exact ⟨⟨a.2, b.2, he⟩, ⟨a.2, haC⟩, ⟨b.2, hbC⟩⟩
  unfold cSumFactors Estimator.Setup.sumFactors
  rw [← List.sum_toFinset _ hnd, hset, Finset.sum_image fun x _ y _ h => hφ h]
  refine Finset.sum_congr rfl fun e he => ?_
  have hh : e ∈ s.hardEdges := (Finset.mem_filter.mp he).1
  have ha : e ∈ s.g.activeEdges := (Finset.mem_filter.mp hh).1
  exact cBetaAt_spec s e.1.2 e.2.2 ha

/-! ## The list of failed components -/

/-- Under the hypotheses on `F`, its members are the `vlist C` of the failed `C`. -/
theorem mc_mem_F (s : Estimator.Setup) {F : List (List ℕ)}
    (hF : ∀ C : Finset (Fin s.g.n), vlist C ∈ F ↔ C ∈ s.failed) (hsub : F ⊆ cComps (cdata s))
    (L : List ℕ) : L ∈ F ↔ ∃ C ∈ s.failed, vlist C = L := by
  constructor
  · intro hL
    obtain ⟨C, _, rfl⟩ := (mg_mem_cComps s L).mp (hsub hL)
    exact ⟨C, (hF C).mp hL, rfl⟩
  · rintro ⟨C, hC, rfl⟩
    exact (hF C).mpr hC

/-- Products over `F` are products over the failed components. -/
theorem mc_prod_F (s : Estimator.Setup) {M : Type*} [CommMonoid M] {F : List (List ℕ)}
    (hF : ∀ C : Finset (Fin s.g.n), vlist C ∈ F ↔ C ∈ s.failed) (hnd : F.Nodup)
    (hsub : F ⊆ cComps (cdata s)) (g : List ℕ → M) :
    (F.map g).prod = ∏ C ∈ s.failed, g (vlist C) := by
  rw [← List.prod_toFinset g hnd]
  have himg : F.toFinset = s.failed.image vlist := by
    ext L
    rw [List.mem_toFinset, mc_mem_F s hF hsub, Finset.mem_image]
  rw [himg, Finset.prod_image fun C _ D _ h => mg_vlist_injective h]

/-! ## The correction factor and the zero case -/

/-- The correction `∏_{C failed} P_C · ∑_{hard e ⊆ C} β_e`. -/
def cCorrection (d : CData) (F : List (List ℕ)) : ℚ :=
  (F.map fun C => (cPartial d C : ℚ) * cSumFactors d C).prod

theorem cCorrection_spec (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η)
    (hη1 : s.η < 1) {F : List (List ℕ)}
    (hF : ∀ C : Finset (Fin s.g.n), vlist C ∈ F ↔ C ∈ s.failed) (hnd : F.Nodup)
    (hsub : F ⊆ cComps (cdata s)) :
    cCorrection (cdata s) F = s.correction := by
  unfold cCorrection Estimator.Setup.correction
  rw [mc_prod_F s hF hnd hsub]
  refine Finset.prod_congr rfl fun C hC => ?_
  rw [cPartial_spec s hvalid hη0 hη1 hC, cSumFactors_spec]

/-- Some failed component has vanishing factor sum. -/
def cZeroCase (d : CData) (F : List (List ℕ)) : Bool :=
  F.any fun C => decide (cSumFactors d C = 0)

theorem cZeroCase_spec (s : Estimator.Setup) {F : List (List ℕ)}
    (hF : ∀ C : Finset (Fin s.g.n), vlist C ∈ F ↔ C ∈ s.failed)
    (hsub : F ⊆ cComps (cdata s)) :
    cZeroCase (cdata s) F = true ↔ s.zeroCase := by
  unfold cZeroCase Estimator.Setup.zeroCase
  rw [List.any_eq_true]
  constructor
  · rintro ⟨L, hL, h⟩
    obtain ⟨C, hC, rfl⟩ := (mc_mem_F s hF hsub L).mp hL
    rw [decide_eq_true_eq, cSumFactors_spec] at h
    exact ⟨C, hC, h⟩
  · rintro ⟨C, hC, h⟩
    refine ⟨vlist C, (hF C).mpr hC, ?_⟩
    rw [decide_eq_true_eq, cSumFactors_spec]
    exact h

/-! ## The remainder -/

/-- The vertices in no member of `F`, increasing. -/
def cRemainder (d : CData) (F : List (List ℕ)) : List ℕ :=
  (List.range (cAdj d).length).filter fun v => !F.any fun C => decide (v ∈ C)

/-- The number `h` of remaining vertices. -/
def cH (d : CData) (F : List (List ℕ)) : ℕ := (cRemainder d F).length

theorem cRemainder_spec (s : Estimator.Setup) {F : List (List ℕ)}
    (hF : ∀ C : Finset (Fin s.g.n), vlist C ∈ F ↔ C ∈ s.failed)
    (hsub : F ⊆ cComps (cdata s)) :
    cRemainder (cdata s) F = vlist s.remainder := by
  refine mg_eq_vlist (List.pairwise_lt_range.filter _) fun x => ?_
  unfold cRemainder Estimator.Setup.remainder
  rw [List.mem_filter, List.mem_range, cAdj_length]
  simp only [Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq, Finset.mem_sdiff,
    Finset.mem_univ, true_and, Finset.mem_biUnion, id, not_exists, not_and]
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨hx, fun C hC hxC => h (vlist C) ((hF C).mpr hC) (mg_mem_vlist_val.mpr hxC)⟩
  · rintro ⟨hx, h⟩
    refine ⟨hx, fun L hL hxL => ?_⟩
    obtain ⟨C, hC, rfl⟩ := (mc_mem_F s hF hsub L).mp hL
    obtain ⟨_, hxC⟩ := mg_mem_vlist.mp hxL
    exact h C hC hxC

theorem cH_spec (s : Estimator.Setup) {F : List (List ℕ)}
    (hF : ∀ C : Finset (Fin s.g.n), vlist C ∈ F ↔ C ∈ s.failed)
    (hsub : F ⊆ cComps (cdata s)) :
    cH (cdata s) F = s.h := by
  unfold cH Estimator.Setup.h
  rw [cRemainder_spec s hF hsub, mg_vlist_length]

/-! ## The color names -/

/-- The sorted duplicate-free union of the lists: drop repetitions in one pass, then sort. -/
def cNames (d : CData) : List ℕ :=
  ((cLists d).flatten.foldl (fun acc x => if x ∈ acc then acc else x :: acc) []).insertionSort
    (· ≤ ·)

/-- The number `Q` of color names. -/
def cQ (d : CData) : ℕ := (cNames d).length

theorem mc_dedup_spec (l acc : List ℕ) (h : acc.Nodup) :
    (l.foldl (fun acc x => if x ∈ acc then acc else x :: acc) acc).Nodup ∧
      ∀ x, x ∈ l.foldl (fun acc x => if x ∈ acc then acc else x :: acc) acc ↔
        x ∈ acc ∨ x ∈ l := by
  induction l generalizing acc with
  | nil => simp [h]
  | cons y l ih =>
    rw [List.foldl_cons]
    by_cases hy : y ∈ acc
    · rw [if_pos hy]
      obtain ⟨h1, h2⟩ := ih acc h
      refine ⟨h1, fun x => ?_⟩
      rw [h2, List.mem_cons]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl h
        · exact Or.inl hy
        · exact Or.inr h
    · rw [if_neg hy]
      obtain ⟨h1, h2⟩ := ih (y :: acc) (List.nodup_cons.mpr ⟨hy, h⟩)
      refine ⟨h1, fun x => ?_⟩
      rw [h2, List.mem_cons, List.mem_cons]
      tauto

theorem mc_cNames_mem (d : CData) (x : ℕ) : x ∈ cNames d ↔ x ∈ (cLists d).flatten := by
  unfold cNames
  rw [(List.perm_insertionSort _ _).mem_iff, (mc_dedup_spec _ [] List.nodup_nil).2]
  simp

theorem mc_cNames_pairwise (d : CData) : (cNames d).Pairwise (· < ·) := by
  unfold cNames
  have hnd := (mc_dedup_spec (cLists d).flatten [] List.nodup_nil).1
  have hp := List.perm_insertionSort (fun a b : ℕ => a ≤ b)
    ((cLists d).flatten.foldl (fun acc x => if x ∈ acc then acc else x :: acc) [])
  have hle := List.pairwise_insertionSort (fun a b : ℕ => a ≤ b)
    ((cLists d).flatten.foldl (fun acc x => if x ∈ acc then acc else x :: acc) [])
  have hnd' := hp.nodup_iff.mpr hnd
  exact (hle.and hnd').imp fun h => lt_of_le_of_ne h.1 h.2

theorem cNames_spec (s : Estimator.Setup) : cNames (cdata s) = s.names.sort (· ≤ ·) := by
  refine List.Pairwise.eq_of_mem_iff (mc_cNames_pairwise _)
    (List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort _)) fun x => ?_
  rw [Finset.mem_sort, mc_cNames_mem, cLists_cdata]
  unfold Estimator.Setup.names parsedLists
  simp only [List.mem_flatten, List.mem_ofFn, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨L, ⟨i, rfl⟩, hx⟩
    exact ⟨i, (Finset.mem_sort _).mp hx⟩
  · rintro ⟨i, hx⟩
    exact ⟨_, ⟨i, rfl⟩, (Finset.mem_sort _).mpr hx⟩

theorem cQ_spec (s : Estimator.Setup) : cQ (cdata s) = s.g.Q := by
  unfold cQ
  rw [cNames_spec, Finset.length_sort]
  rfl

/-! ## Polynomial time -/

section PTs
variable {α : Type*} [Code α]

@[fun_prop] theorem mc_cLater_comp {f : α → CData} {r j : α → ℕ} (h : PT f) (hr : PT r)
    (hj : PT j) : PT (fun a => cLater (f a) (r a) (j a)) := by
  have hO : PT (fun a => cHardOrder (f a) (r a)) := mg_cHardOrder_comp h hr
  have hv : PT (fun a => (cHardOrder (f a) (r a)).getD (j a) (r a)) := PT.listGetD hO hj hr
  have hN : PT (fun a => cHardNbr (f a) ((cHardOrder (f a) (r a)).getD (j a) (r a))) :=
    mg_cHardNbr_comp h hv
  have hT : PT (fun a => (cHardOrder (f a) (r a)).take (j a)) := PT.take hj hO
  have q1 : PT (fun q : α × ℕ => q.1) := PT.fst PT.id
  have q2 : PT (fun q : α × ℕ => q.2) := PT.snd PT.id
  have hp : PT (fun q : α × ℕ => !decide (q.2 ∈ (cHardOrder (f q.1) (r q.1)).take (j q.1))) :=
    PT.not (mg_dec_mem_nat q2 (hT.comp q1))
  have hfil := PT.filter
    (xs := fun a => cHardNbr (f a) ((cHardOrder (f a) (r a)).getD (j a) (r a)))
    (p := fun (a : α) (u : ℕ) => !decide (u ∈ (cHardOrder (f a) (r a)).take (j a))) hN hp
  exact PT.length hfil

theorem mc_headD_pt {C : α → List ℕ} (hC : PT C) : PT (fun a => (C a).headD 0) :=
  (PT.getD (PT.head? hC) (PT.const 0)).congr fun a => by cases C a <;> rfl

@[fun_prop] theorem mc_cPartial_comp {f : α → CData} {C : α → List ℕ} (h : PT f)
    (hC : PT C) : PT (fun a => cPartial (f a) (C a)) := by
  have hr := mc_headD_pt hC
  have hO : PT (fun a => cHardOrder (f a) ((C a).headD 0)) := mg_cHardOrder_comp h hr
  have hn : PT (fun a => (cHardOrder (f a) ((C a).headD 0)).length - 1) :=
    PT.sub (PT.length hO) (PT.const 1)
  have hw : PT (fun a => Word.unary (size (cHardOrder (f a) ((C a).headD 0)))) :=
    PT.unary_size hO
  have hR : PT (fun a => List.range ((cHardOrder (f a) ((C a).headD 0)).length - 1)) :=
    PT.range hn hw fun a => by
      rw [Word.len_unary]
      exact (Nat.sub_le _ _).trans (length_le_size _)
  have q1 : PT (fun q : α × ℕ => q.1) := PT.fst PT.id
  have q2 : PT (fun q : α × ℕ => q.2) := PT.snd PT.id
  have hL : PT (fun q : α × ℕ => cLater (f q.1) ((C q.1).headD 0) q.2) :=
    mc_cLater_comp (h.comp q1) (hr.comp q1) q2
  have hm := PT.map
    (xs := fun a => List.range ((cHardOrder (f a) ((C a).headD 0)).length - 1))
    (f := fun (a : α) (j : ℕ) => cLater (f a) ((C a).headD 0) j) hR hL
  exact PT.natProd hm

@[fun_prop] theorem mc_cSumFactors_comp {f : α → CData} {C : α → List ℕ} (h : PT f)
    (hC : PT C) : PT (fun a => cSumFactors (f a) (C a)) := by
  have q1 : PT (fun q : α × (ℕ × ℕ) => q.1) := PT.fst PT.id
  have q21 : PT (fun q : α × (ℕ × ℕ) => q.2.1) := PT.fst (PT.snd PT.id)
  have q22 : PT (fun q : α × (ℕ × ℕ) => q.2.2) := PT.snd (PT.snd PT.id)
  have hp : PT (fun q : α × (ℕ × ℕ) => decide (q.2.1 ∈ C q.1) && decide (q.2.2 ∈ C q.1)) :=
    PT.and (mg_dec_mem_nat q21 (hC.comp q1)) (mg_dec_mem_nat q22 (hC.comp q1))
  have hfil := PT.filter (xs := fun a => cHard (f a))
    (p := fun (a : α) (e : ℕ × ℕ) => decide (e.1 ∈ C a) && decide (e.2 ∈ C a))
    (mg_cHard_comp h) hp
  have hg : PT (fun q : α × (ℕ × ℕ) => cBetaAt (f q.1) q.2.1 q.2.2) :=
    mg_cBetaAt_comp (h.comp q1) q21 q22
  exact PT.ratSum_map (f := fun (a : α) (e : ℕ × ℕ) => cBetaAt (f a) e.1 e.2) hfil hg

@[fun_prop] theorem mc_cCorrection_comp {f : α → CData} {F : α → List (List ℕ)} (h : PT f)
    (hF : PT F) : PT (fun a => cCorrection (f a) (F a)) := by
  have q1 : PT (fun q : α × List ℕ => q.1) := PT.fst PT.id
  have q2 : PT (fun q : α × List ℕ => q.2) := PT.snd PT.id
  have hg : PT (fun q : α × List ℕ => (cPartial (f q.1) q.2 : ℚ) * cSumFactors (f q.1) q.2) :=
    PT.rat_mul (PT.natCast_rat (mc_cPartial_comp (h.comp q1) q2))
      (mc_cSumFactors_comp (h.comp q1) q2)
  exact PT.ratProd_map
    (f := fun (a : α) (C : List ℕ) => (cPartial (f a) C : ℚ) * cSumFactors (f a) C) hF hg

@[fun_prop] theorem mc_cZeroCase_comp {f : α → CData} {F : α → List (List ℕ)} (h : PT f)
    (hF : PT F) : PT (fun a => cZeroCase (f a) (F a)) := by
  have q1 : PT (fun q : α × List ℕ => q.1) := PT.fst PT.id
  have q2 : PT (fun q : α × List ℕ => q.2) := PT.snd PT.id
  have hp : PT (fun q : α × List ℕ => decide (cSumFactors (f q.1) q.2 = 0)) :=
    PT.rat_dec_eq (mc_cSumFactors_comp (h.comp q1) q2) (PT.const 0)
  exact PT.any (xs := F) (p := fun (a : α) (C : List ℕ) => decide (cSumFactors (f a) C = 0))
    hF hp

@[fun_prop] theorem mc_cRemainder_comp {f : α → CData} {F : α → List (List ℕ)} (h : PT f)
    (hF : PT F) : PT (fun a => cRemainder (f a) (F a)) := by
  have q1 : PT (fun q : α × ℕ => q.1) := PT.fst PT.id
  have r12 : PT (fun q : (α × ℕ) × List ℕ => q.1.2) := PT.snd (PT.fst PT.id)
  have r2 : PT (fun q : (α × ℕ) × List ℕ => q.2) := PT.snd PT.id
  have hany := PT.any (xs := fun q : α × ℕ => F q.1)
    (p := fun (q : α × ℕ) (C : List ℕ) => decide (q.2 ∈ C)) (hF.comp q1)
    (mg_dec_mem_nat r12 r2)
  have hR : PT (fun a => List.range (cAdj (f a)).length) := PT.range_length (mg_cAdj_comp h)
  exact PT.filter (xs := fun a => List.range (cAdj (f a)).length)
    (p := fun (a : α) (v : ℕ) => !(F a).any fun C => decide (v ∈ C)) hR (PT.not hany)

@[fun_prop] theorem mc_cH_comp {f : α → CData} {F : α → List (List ℕ)} (h : PT f)
    (hF : PT F) : PT (fun a => cH (f a) (F a)) :=
  PT.length (mc_cRemainder_comp h hF)

@[fun_prop] theorem mc_cNames_comp {f : α → CData} (h : PT f) : PT (fun a => cNames (f a)) := by
  have hl : PT (fun a => (cLists (f a)).flatten) := PT.flatten (mg_cLists_comp h)
  have p1 : PT (fun p : α × List ℕ × ℕ => p.2.1) := PT.fst (PT.snd PT.id)
  have p2 : PT (fun p : α × List ℕ × ℕ => p.2.2) := PT.snd (PT.snd PT.id)
  have hstep : PT (fun p : α × List ℕ × ℕ =>
      if p.2.2 ∈ p.2.1 then p.2.1 else p.2.2 :: p.2.1) :=
    PT.ite (mg_dec_mem_nat p2 p1) p1 (PT.cons p2 p1)
  obtain ⟨B, hB⟩ := hl.size_le.add (PB.const 3)
  have hfold := PT.foldl_growth (xs := fun a => (cLists (f a)).flatten)
    (s₀ := fun _ => ([] : List ℕ))
    (f := fun (_ : α) (acc : List ℕ) (x : ℕ) => if x ∈ acc then acc else x :: acc) hl
    (PT.const []) hstep
    ⟨B, fun a acc x hx => by
      have h1 := size_cons_le x acc
      have h2 := size_elem_le hx
      have h3 := hB a
      beta_reduce at h3
      split_ifs <;> omega⟩
  have hR : PT (fun p : ℕ × ℕ => decide (p.1 ≤ p.2)) := PT.dec_le (PT.fst PT.id) (PT.snd PT.id)
  exact PT.insertionSort (fun a b : ℕ => a ≤ b) hR hfold

@[fun_prop] theorem mc_cQ_comp {f : α → CData} (h : PT f) : PT (fun a => cQ (f a)) :=
  PT.length (mc_cNames_comp h)

end PTs

theorem cLater_pt : PT (fun p : CData × ℕ × ℕ => cLater p.1 p.2.1 p.2.2) :=
  mc_cLater_comp (PT.fst PT.id) (PT.fst (PT.snd PT.id)) (PT.snd (PT.snd PT.id))

theorem cPartial_pt : PT (fun p : CData × List ℕ => cPartial p.1 p.2) :=
  mc_cPartial_comp (PT.fst PT.id) (PT.snd PT.id)

theorem cSumFactors_pt : PT (fun p : CData × List ℕ => cSumFactors p.1 p.2) :=
  mc_cSumFactors_comp (PT.fst PT.id) (PT.snd PT.id)

theorem cCorrection_pt : PT (fun p : CData × List (List ℕ) => cCorrection p.1 p.2) :=
  mc_cCorrection_comp (PT.fst PT.id) (PT.snd PT.id)

theorem cZeroCase_pt : PT (fun p : CData × List (List ℕ) => cZeroCase p.1 p.2) :=
  mc_cZeroCase_comp (PT.fst PT.id) (PT.snd PT.id)

theorem cRemainder_pt : PT (fun p : CData × List (List ℕ) => cRemainder p.1 p.2) :=
  mc_cRemainder_comp (PT.fst PT.id) (PT.snd PT.id)

theorem cH_pt : PT (fun p : CData × List (List ℕ) => cH p.1 p.2) :=
  mc_cH_comp (PT.fst PT.id) (PT.snd PT.id)

theorem cNames_pt : PT (fun d : CData => cNames d) := mc_cNames_comp PT.id

theorem cQ_pt : PT (fun d : CData => cQ d) := mc_cQ_comp PT.id

end Forest.Est
