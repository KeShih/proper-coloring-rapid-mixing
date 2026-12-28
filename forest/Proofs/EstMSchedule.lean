import Proofs.EstMParams

/-!
# Est: the stage schedule and the site sums of §11, computed by one fixed program

On the parsed data `d : CData` (`Proofs/EstMGraph.lean`) this file computes, in polynomial
time, the remaining numerical data of `Targets/Preparation.lean` used by one stage of the
estimator (`Targets/Estimator.lean`), and identifies them on `cdata s`:

* tightness `cTight` and the modified targets `cTarget` (hard degree and hard adjacency from
  `cHardNbr`, edge factors from `cBetaAt`);
* the interpolation weights `cU` and the stage factors `cSchedule`;
* the remainder `cRem`, the site sums `cSiteSum` (the ratio terms of `meanRatio`);
* the blank labels `cBlankOf`, the label list `cLabels`, the all-blank state `cBlankState`;
* the initial product `cZ0` of `oneBatch`;
* the factor table `cGammaTable` of one stage on the active edges, in the form read by the
  concrete sampler context (`ctxOf` of `Proofs/EstMSampler.lean`).

The parsed data contain the edge factors only on the ordered adjacent pairs `i < j`.  So the
specs of `cTarget` and `cSchedule` hold on active edges as they are, and on all adjacent pairs
under `s.g.factors` (symmetry of `β` on edges); this is all that `siteSum` and the sampler read.
The specs that involve the remainder need `s.g.valid`, `0 < s.η`, `s.η < 1` (as `mem_cFailed`).

All values are rationals obtained from parsed rationals by a bounded number of field
operations, list sums and list products, except `cU`, which contains `2 ^ cK d`; its exponent
is at most the bit length of `1 + Q / blankWeight` (`mp_cLogQ_le_size`).
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Est
open Forest Forest.Estimator Forest.BitLib

/-! ## Tight vertices and modified targets -/

/-- `i` is tight: its list is as long as its hard neighbourhood. -/
def cTight (d : CData) (i : ℕ) : Bool :=
  decide (((cLists d).getD i []).length = (cHardNbr d i).length)

/-- The modified target of the pair `(i, j)`: `1` on pairs that are not hard and touch a
tight vertex, the parsed factor otherwise. -/
def cTarget (d : CData) (i j : ℕ) : ℚ :=
  bif (!decide (j ∈ cHardNbr d i)) && (cTight d i || cTight d j) then 1 else cBetaAt d i j

theorem cTight_spec (s : Estimator.Setup) (i : Fin s.g.n) :
    cTight (cdata s) i.val = decide (s.tight i) := by
  unfold cTight
  refine decide_eq_decide.2 ?_
  rw [md_lists_cdata, cHardNbr_spec, mg_vlist_length, Finset.length_sort]
  exact Iff.rfl

theorem sc_hardAdj (s : Estimator.Setup) (i j : Fin s.g.n) :
    decide (j.val ∈ cHardNbr (cdata s) i.val) = decide (adjacent s.hardEdges i j) := by
  refine decide_eq_decide.2 ?_
  rw [cHardNbr_spec, mg_mem_vlist_val, mem_hardNbr]

/-- The target agrees with the specification wherever the parsed factor does. -/
theorem sc_target_eq (s : Estimator.Setup) (i j : Fin s.g.n)
    (hβ : cBetaAt (cdata s) i.val j.val = s.g.β i j) :
    cTarget (cdata s) i.val j.val = s.target i j := by
  unfold cTarget Estimator.Setup.target
  rw [sc_hardAdj, cTight_spec, cTight_spec, hβ]
  by_cases h1 : adjacent s.hardEdges i j <;> by_cases h2 : s.tight i <;>
    by_cases h3 : s.tight j <;> simp [h1, h2, h3]

/-- The parsed factor of an active edge. -/
theorem sc_cBetaAt_active (s : Estimator.Setup) {i j : Fin s.g.n}
    (h : (i, j) ∈ s.g.activeEdges) : cBetaAt (cdata s) i.val j.val = s.g.β i j :=
  cBetaAt_spec s i.2 j.2 h

/-- The parsed factor of an adjacent pair, under symmetry of the factors on edges. -/
theorem sc_cBetaAt_adj (s : Estimator.Setup) {i j : Fin s.g.n} (hf : s.g.factors)
    (hadj : s.g.graph.Adj i j) : cBetaAt (cdata s) i.val j.val = s.g.β i j := by
  rcases lt_trichotomy i j with hij | hij | hij
  · refine sc_cBetaAt_active s ?_
    unfold CountInput.activeEdges edges
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hij, hadj⟩
  · subst hij
    exact absurd hadj (SimpleGraph.irrefl _)
  · rw [mg_cBetaAt_comm, (hf i j hadj).1]
    refine sc_cBetaAt_active s ?_
    unfold CountInput.activeEdges edges
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hij, hadj.symm⟩

/-- The target of an active edge. -/
theorem cTarget_spec_active (s : Estimator.Setup) {i j : Fin s.g.n}
    (h : (i, j) ∈ s.g.activeEdges) : cTarget (cdata s) i.val j.val = s.target i j :=
  sc_target_eq s i j (sc_cBetaAt_active s h)

/-- The target of an adjacent pair. -/
theorem cTarget_spec (s : Estimator.Setup) {i j : Fin s.g.n} (hf : s.g.factors)
    (hadj : s.g.graph.Adj i j) : cTarget (cdata s) i.val j.val = s.target i j :=
  sc_target_eq s i j (sc_cBetaAt_adj s hf hadj)

/-! ## The schedule -/

/-- The interpolation weight `u j = (2^(k-j) - 1) / (2^k - 1)`. -/
def cU (d : CData) (j : ℕ) : ℚ := ((2 : ℚ) ^ (cK d - j) - 1) / ((2 : ℚ) ^ cK d - 1)

theorem cU_spec (s : Estimator.Setup) (j : ℕ) : cU (cdata s) j = s.u j := by
  unfold cU Estimator.Setup.u
  rw [cK_spec]

/-- The factor of the pair `(a, b)` at stage `j` of site `v`; the smaller endpoint owns it. -/
def cSchedule (d : CData) (v j a b : ℕ) : ℚ :=
  if min a b < v then cTarget d a b
  else if min a b = v then cTarget d a b + (1 - cTarget d a b) * cU d j
  else 1

/-- The schedule agrees with the specification wherever the target does. -/
theorem sc_schedule_eq (s : Estimator.Setup) (v : Fin s.g.n) (j : ℕ) (a b : Fin s.g.n)
    (hT : cTarget (cdata s) a.val b.val = s.target a b) :
    cSchedule (cdata s) v.val j a.val b.val = s.schedule v j a b := by
  unfold cSchedule Estimator.Setup.schedule
  dsimp only
  have e1 : min a.val b.val < v.val ↔ min a b < v := by
    rw [Fin.lt_def, Fin.coe_min]
  have e2 : min a.val b.val = v.val ↔ min a b = v := by
    rw [Fin.ext_iff, Fin.coe_min]
  by_cases h1 : min a b < v
  · rw [if_pos (e1.mpr h1), if_pos h1, hT]
  · rw [if_neg (mt e1.mp h1), if_neg h1]
    by_cases h2 : min a b = v
    · rw [if_pos (e2.mpr h2), if_pos h2, hT, cU_spec]
    · rw [if_neg (mt e2.mp h2), if_neg h2]

/-- The schedule on an active edge. -/
theorem cSchedule_spec_active (s : Estimator.Setup) (v : Fin s.g.n) (j : ℕ) {a b : Fin s.g.n}
    (h : (a, b) ∈ s.g.activeEdges) :
    cSchedule (cdata s) v.val j a.val b.val = s.schedule v j a b :=
  sc_schedule_eq s v j a b (cTarget_spec_active s h)

/-- The schedule on an adjacent pair. -/
theorem cSchedule_spec (s : Estimator.Setup) (v : Fin s.g.n) (j : ℕ) {a b : Fin s.g.n}
    (hf : s.g.factors) (hadj : s.g.graph.Adj a b) :
    cSchedule (cdata s) v.val j a.val b.val = s.schedule v j a b :=
  sc_schedule_eq s v j a b (cTarget_spec s hf hadj)

/-! ## The remainder and the site sums -/

/-- The remaining vertices, increasing. -/
def cRem (d : CData) : List ℕ := cRemainder d (cFailed d)

theorem cRem_spec {s : Estimator.Setup} (hvalid : s.g.valid) (hη0 : 0 < s.η) (hη1 : s.η < 1) :
    cRem (cdata s) = vlist s.remainder :=
  cRemainder_spec s (mem_cFailed s hvalid hη0 hη1) List.filter_sublist.subset

/-- The graph neighbours of `v` in the remainder, increasing. -/
def sc_nbrRem (d : CData) (v : ℕ) : List ℕ := (cRem d).filter fun w => mg_adj d v w

theorem sc_nbrRem_spec {s : Estimator.Setup} (hvalid : s.g.valid) (hη0 : 0 < s.η)
    (hη1 : s.η < 1) (v : Fin s.g.n) :
    sc_nbrRem (cdata s) v.val = vlist (nbr s.g.graph v ∩ s.remainder) := by
  unfold sc_nbrRem
  rw [cRem_spec hvalid hη0 hη1]
  refine mg_eq_vlist ((mg_vlist_pairwise _).filter _) fun x => ?_
  rw [List.mem_filter, mg_mem_vlist]
  constructor
  · rintro ⟨⟨hx, hxR⟩, hadj⟩
    have e : mg_adj (cdata s) v.val x = decide (s.g.graph.Adj v ⟨x, hx⟩) :=
      mg_adj_cdata s v ⟨x, hx⟩
    rw [e, decide_eq_true_eq] at hadj
    refine ⟨hx, Finset.mem_inter.mpr ⟨?_, hxR⟩⟩
    unfold nbr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hadj
  · rintro ⟨hx, hxS⟩
    obtain ⟨hN, hR⟩ := Finset.mem_inter.mp hxS
    refine ⟨⟨hx, hR⟩, ?_⟩
    have e : mg_adj (cdata s) v.val x = decide (s.g.graph.Adj v ⟨x, hx⟩) :=
      mg_adj_cdata s v ⟨x, hx⟩
    rw [e, decide_eq_true_eq]
    unfold nbr at hN
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hN
    exact hN

/-- The site sum of `v` at stage `j` on the state `x`: the blank weight plus, for every color
`c` of `v`, the product of the stage factors of the remaining neighbours colored `c`. -/
def cSiteSum (d : CData) (v j : ℕ) (x : List ℕ) : ℚ :=
  cBlankWeight d + (((cLists d).getD v []).map fun c =>
    ((sc_nbrRem d v).map fun w => if x.getD w 0 = c then cSchedule d v j v w else 1).prod).sum

theorem sc_sum_sort {M : Type*} [AddCommMonoid M] (S : Finset ℕ) (F : ℕ → M) :
    ((S.sort (· ≤ ·)).map F).sum = ∑ c ∈ S, F c := by
  rw [← List.sum_toFinset F (Finset.sort_nodup _ _), Finset.sort_toFinset]

theorem sc_prod_vlist {n : ℕ} {M : Type*} [CommMonoid M] (S : Finset (Fin n)) (F : ℕ → M) :
    ((vlist S).map F).prod = ∏ w ∈ S, F w.val := by
  unfold vlist
  rw [List.map_map, ← List.prod_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
  rfl

theorem cSiteSum_spec {s : Estimator.Setup} (hvalid : s.g.valid) (hη0 : 0 < s.η)
    (hη1 : s.η < 1) (v : Fin s.g.n) (j : ℕ) (x : Fin s.g.n → ℕ) :
    cSiteSum (cdata s) v.val j (List.ofFn x) = s.siteSum v j x := by
  unfold cSiteSum Estimator.Setup.siteSum
  rw [cBlankWeight_spec, md_lists_cdata, sc_nbrRem_spec hvalid hη0 hη1, ← sc_sum_sort]
  congr 1
  refine congrArg List.sum (List.map_congr_left fun c _ => ?_)
  rw [sc_prod_vlist]
  refine Finset.prod_congr rfl fun w hw => ?_
  have hadj : s.g.graph.Adj v w := by
    have hN := (Finset.mem_inter.mp hw).1
    unfold nbr at hN
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hN
    exact hN
  have e1 : (List.ofFn x).getD w.val 0 = x w := md_getD_ofFn' x 0 w.2
  rw [e1, cSchedule_spec s v j hvalid.1 hadj]

/-! ## Labels -/

/-- The blank label of vertex `i`: `names.sup id + 1 + i`, the maximum of the sorted names
being their last entry (`0` if there is none). -/
def cBlankOf (d : CData) (i : ℕ) : ℕ := (cNames d).getLast?.getD 0 + 1 + i

theorem sc_top_spec (s : Estimator.Setup) :
    (cNames (cdata s)).getLast?.getD 0 = s.names.sup id := by
  have hp := mc_cNames_pairwise (cdata s)
  have hmem : ∀ x, x ∈ cNames (cdata s) ↔ x ∈ s.names := fun x => by
    rw [cNames_spec, Finset.mem_sort]
  cases hl : (cNames (cdata s)).getLast? with
  | none =>
    rw [List.getLast?_eq_none_iff] at hl
    have h0 : s.names = ∅ := by
      ext x
      rw [← hmem, hl]
      simp
    rw [h0]
    rfl
  | some m =>
    obtain ⟨l', hl'⟩ := List.getLast?_eq_some_iff.mp hl
    rw [Option.getD_some]
    apply le_antisymm
    · exact Finset.le_sup (f := id) ((hmem m).mp (by rw [hl']; simp))
    · refine Finset.sup_le fun y hy => ?_
      have hy' := (hmem y).mpr hy
      rw [hl'] at hy' hp
      rcases List.mem_append.mp hy' with h | h
      · exact le_of_lt ((List.pairwise_append.mp hp).2.2 y h m (List.mem_singleton_self m))
      · rw [List.mem_singleton] at h
        exact le_of_eq h

theorem cBlankOf_spec (s : Estimator.Setup) (i : Fin s.g.n) :
    cBlankOf (cdata s) i.val = s.blank i := by
  unfold cBlankOf Estimator.Setup.blank
  rw [sc_top_spec]

/-- The labels: the sorted names, then the blanks of the remaining vertices. -/
def cLabels (d : CData) : List ℕ := cNames d ++ (cRem d).map (cBlankOf d)

theorem cLabels_spec {s : Estimator.Setup} (hvalid : s.g.valid) (hη0 : 0 < s.η)
    (hη1 : s.η < 1) : cLabels (cdata s) = s.labels := by
  unfold cLabels Estimator.Setup.labels
  rw [cNames_spec, cRem_spec hvalid hη0 hη1]
  unfold vlist
  rw [List.map_map]
  congr 1
  exact List.map_congr_left fun i _ => cBlankOf_spec s i

/-- The all-blank state, the start of every sample. -/
def cBlankState (d : CData) : List ℕ := (List.range (cAdj d).length).map (cBlankOf d)

theorem cBlankState_spec (s : Estimator.Setup) : cBlankState (cdata s) = List.ofFn s.blank := by
  unfold cBlankState
  rw [cAdj_length]
  apply List.ext_getElem
  · simp
  · intro k h1 h2
    rw [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    exact cBlankOf_spec s ⟨k, by simpa using h1⟩

/-! ## The initial product and the factor table -/

/-- `z₀ = ∏_{i ∈ R} (|L(i)| + blankWeight)`. -/
def cZ0 (d : CData) : ℚ :=
  ((cRem d).map fun i => ((((cLists d).getD i []).length : ℚ) + cBlankWeight d)).prod

theorem cZ0_spec {s : Estimator.Setup} (hvalid : s.g.valid) (hη0 : 0 < s.η) (hη1 : s.η < 1) :
    cZ0 (cdata s) = ∏ i ∈ s.remainder, (((s.g.L i).card : ℚ) + s.blankWeight) := by
  unfold cZ0
  rw [cRem_spec hvalid hη0 hη1, sc_prod_vlist]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [md_lists_cdata, Finset.length_sort, cBlankWeight_spec]

/-- The factor table of stage `j` of site `v` on the active edges, lexicographically. -/
def cGammaTable (d : CData) (v j : ℕ) : List ((ℕ × ℕ) × ℚ) :=
  (cActive d).map fun e => (e, cSchedule d v j e.1 e.2)

/-- The table is the table of `ctxOf s (s.schedule v j)` (`Proofs/EstMSampler.lean`): its
entries are `(e, ms_gamN s (s.schedule v j) e)` over the active edges. -/
theorem cGammaTable_spec (s : Estimator.Setup) (v : Fin s.g.n) (j : ℕ) :
    cGammaTable (cdata s) v.val j = (cActive (cdata s)).map fun e =>
      (e, if h : e.1 < s.g.n ∧ e.2 < s.g.n then s.schedule v j ⟨e.1, h.1⟩ ⟨e.2, h.2⟩ else 0) := by
  unfold cGammaTable
  refine List.map_congr_left fun e he => ?_
  obtain ⟨hi, hj, ha⟩ := (mem_cActive s e.1 e.2).mp he
  rw [dif_pos ⟨hi, hj⟩]
  exact congrArg (Prod.mk e) (cSchedule_spec_active s v j ha)

theorem sc_find_eq {β : Type*} [DecidableEq β] {l : List β} {e : β} (h : e ∈ l) :
    l.find? (fun x => decide (x = e)) = some e := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    by_cases hy : y = e
    · subst hy
      simp
    · rw [List.find?_cons_of_neg (by simpa using hy)]
      exact ih ((List.mem_cons.mp h).resolve_left (Ne.symm hy))

/-- Looking up an active edge in the table (as `ms_gam` does) gives the schedule. -/
theorem cGammaTable_find (s : Estimator.Setup) (v : Fin s.g.n) (j : ℕ) {a b : Fin s.g.n}
    (h : (a, b) ∈ s.g.activeEdges) :
    (((cGammaTable (cdata s) v.val j).find? fun p => decide (p.1 = (a.val, b.val))).map
      Prod.snd).getD 0 = s.schedule v j a b := by
  have hm : (a.val, b.val) ∈ cActive (cdata s) := (mem_cActive s _ _).mpr ⟨a.2, b.2, h⟩
  unfold cGammaTable
  rw [List.find?_map]
  have hc : ((fun p : (ℕ × ℕ) × ℚ => decide (p.1 = (a.val, b.val))) ∘
      fun e : ℕ × ℕ => (e, cSchedule (cdata s) v.val j e.1 e.2)) =
      fun e => decide (e = (a.val, b.val)) := rfl
  rw [hc, sc_find_eq hm]
  exact cSchedule_spec_active s v j h

/-! ## Polynomial time

Composition forms for `fun_prop`, then the plain statements. -/

section PTs
variable {α : Type*} [Code α] {f : α → CData}

@[fun_prop] theorem sc_cTight_comp {i : α → ℕ} (h : PT f) (hi : PT i) :
    PT (fun a => cTight (f a) (i a)) := by
  unfold cTight
  exact PT.dec_eq (PT.length (PT.listGetD (mg_cLists_comp h) hi (PT.const [])))
    (PT.length (mg_cHardNbr_comp h hi))

@[fun_prop] theorem sc_cTarget_comp {i j : α → ℕ} (h : PT f) (hi : PT i) (hj : PT j) :
    PT (fun a => cTarget (f a) (i a) (j a)) := by
  unfold cTarget
  exact PT.cond (PT.and (PT.not (mg_dec_mem_nat hj (mg_cHardNbr_comp h hi)))
    (PT.or (sc_cTight_comp h hi) (sc_cTight_comp h hj))) (PT.const 1) (mg_cBetaAt_comp h hi hj)

@[fun_prop] theorem sc_cU_comp {j : α → ℕ} (h : PT f) (hj : PT j) :
    PT (fun a => cU (f a) (j a)) := by
  unfold cU
  have hx : PT (fun a => 1 + (cQ (f a) : ℚ) / cBlankWeight (f a)) :=
    PT.rat_add (PT.const 1) (PT.rat_div (PT.natCast_rat (mc_cQ_comp h)) (mp_cBlankWeight_comp h))
  have hk : PT (fun a => cK (f a)) := mp_cK_comp h
  have hw := PT.unary_size hx
  have hle : ∀ a, cK (f a) ≤
      (Word.unary (size (1 + (cQ (f a) : ℚ) / cBlankWeight (f a)))).len := fun a => by
    rw [Word.len_unary]
    exact mp_cLogQ_le_size _
  have h1 : PT (fun a => (2 : ℚ) ^ (cK (f a) - j a)) :=
    PT.rat_pow (PT.const 2) (PT.sub hk hj) hw fun a => (Nat.sub_le _ _).trans (hle a)
  have h2 : PT (fun a => (2 : ℚ) ^ cK (f a)) := PT.rat_pow (PT.const 2) hk hw hle
  exact PT.rat_div (PT.rat_sub h1 (PT.const 1)) (PT.rat_sub h2 (PT.const 1))

@[fun_prop] theorem sc_cSchedule_comp {v j p q : α → ℕ} (h : PT f) (hv : PT v) (hj : PT j)
    (hp : PT p) (hq : PT q) : PT (fun a => cSchedule (f a) (v a) (j a) (p a) (q a)) := by
  unfold cSchedule
  have hm : PT (fun a => min (p a) (q a)) := PT.min hp hq
  have hT := sc_cTarget_comp h hp hq
  exact PT.ite (PT.dec_lt hm hv) hT (PT.ite (PT.dec_eq hm hv)
    (PT.rat_add hT (PT.rat_mul (PT.rat_sub (PT.const 1) hT) (sc_cU_comp h hj))) (PT.const 1))

@[fun_prop] theorem sc_cRem_comp (h : PT f) : PT (fun a => cRem (f a)) :=
  mc_cRemainder_comp h (md_cFailed_comp h)

@[fun_prop] theorem sc_nbrRem_comp {v : α → ℕ} (h : PT f) (hv : PT v) :
    PT (fun a => sc_nbrRem (f a) (v a)) := by
  have q1 : PT (fun q : α × ℕ => q.1) := PT.fst PT.id
  have q2 : PT (fun q : α × ℕ => q.2) := PT.snd PT.id
  exact PT.filter (xs := fun a => cRem (f a)) (p := fun (a : α) (w : ℕ) => mg_adj (f a) (v a) w)
    (sc_cRem_comp h) (mg_adj_comp (h.comp q1) (hv.comp q1) q2)

@[fun_prop] theorem sc_cSiteSum_comp {v j : α → ℕ} {x : α → List ℕ} (h : PT f) (hv : PT v)
    (hj : PT j) (hx : PT x) : PT (fun a => cSiteSum (f a) (v a) (j a) (x a)) := by
  have r11 : PT (fun q : (α × ℕ) × ℕ => q.1.1) := PT.fst (PT.fst PT.id)
  have r12 : PT (fun q : (α × ℕ) × ℕ => q.1.2) := PT.snd (PT.fst PT.id)
  have r2 : PT (fun q : (α × ℕ) × ℕ => q.2) := PT.snd PT.id
  have hfac : PT (fun q : (α × ℕ) × ℕ =>
      if (x q.1.1).getD q.2 0 = q.1.2 then
        cSchedule (f q.1.1) (v q.1.1) (j q.1.1) (v q.1.1) q.2 else 1) :=
    PT.ite (PT.dec_eq (PT.listGetD (hx.comp r11) r2 (PT.const 0)) r12)
      (sc_cSchedule_comp (h.comp r11) (hv.comp r11) (hj.comp r11) (hv.comp r11) r2) (PT.const 1)
  have q1 : PT (fun q : α × ℕ => q.1) := PT.fst PT.id
  have hprod := PT.ratProd_map (xs := fun q : α × ℕ => sc_nbrRem (f q.1) (v q.1))
    (f := fun (q : α × ℕ) (w : ℕ) =>
      if (x q.1).getD w 0 = q.2 then cSchedule (f q.1) (v q.1) (j q.1) (v q.1) w else 1)
    (sc_nbrRem_comp (h.comp q1) (hv.comp q1)) hfac
  have hsum := PT.ratSum_map (xs := fun a => (cLists (f a)).getD (v a) [])
    (f := fun (a : α) (c : ℕ) => ((sc_nbrRem (f a) (v a)).map fun w =>
      if (x a).getD w 0 = c then cSchedule (f a) (v a) (j a) (v a) w else 1).prod)
    (PT.listGetD (mg_cLists_comp h) hv (PT.const [])) hprod
  exact PT.rat_add (mp_cBlankWeight_comp h) hsum

@[fun_prop] theorem sc_cBlankOf_comp {i : α → ℕ} (h : PT f) (hi : PT i) :
    PT (fun a => cBlankOf (f a) (i a)) := by
  unfold cBlankOf
  exact PT.add (PT.add (PT.getD (PT.getLast? (mc_cNames_comp h)) (PT.const 0)) (PT.const 1)) hi

@[fun_prop] theorem sc_cLabels_comp (h : PT f) : PT (fun a => cLabels (f a)) := by
  have q1 : PT (fun q : α × ℕ => q.1) := PT.fst PT.id
  have q2 : PT (fun q : α × ℕ => q.2) := PT.snd PT.id
  exact PT.append (mc_cNames_comp h) (PT.map (xs := fun a => cRem (f a))
    (f := fun (a : α) (i : ℕ) => cBlankOf (f a) i) (sc_cRem_comp h)
    (sc_cBlankOf_comp (h.comp q1) q2))

@[fun_prop] theorem sc_cBlankState_comp (h : PT f) : PT (fun a => cBlankState (f a)) := by
  have q1 : PT (fun q : α × ℕ => q.1) := PT.fst PT.id
  have q2 : PT (fun q : α × ℕ => q.2) := PT.snd PT.id
  exact PT.map (xs := fun a => List.range (cAdj (f a)).length)
    (f := fun (a : α) (i : ℕ) => cBlankOf (f a) i) (PT.range_length (mg_cAdj_comp h))
    (sc_cBlankOf_comp (h.comp q1) q2)

@[fun_prop] theorem sc_cZ0_comp (h : PT f) : PT (fun a => cZ0 (f a)) := by
  have q1 : PT (fun q : α × ℕ => q.1) := PT.fst PT.id
  have q2 : PT (fun q : α × ℕ => q.2) := PT.snd PT.id
  exact PT.ratProd_map (xs := fun a => cRem (f a))
    (f := fun (a : α) (i : ℕ) => ((((cLists (f a)).getD i []).length : ℚ) + cBlankWeight (f a)))
    (sc_cRem_comp h)
    (PT.rat_add (PT.natCast_rat (PT.length (PT.listGetD (mg_cLists_comp (h.comp q1)) q2
      (PT.const [])))) (mp_cBlankWeight_comp (h.comp q1)))

@[fun_prop] theorem sc_cGammaTable_comp {v j : α → ℕ} (h : PT f) (hv : PT v) (hj : PT j) :
    PT (fun a => cGammaTable (f a) (v a) (j a)) := by
  have q1 : PT (fun q : α × (ℕ × ℕ) => q.1) := PT.fst PT.id
  have q2 : PT (fun q : α × (ℕ × ℕ) => q.2) := PT.snd PT.id
  have q21 : PT (fun q : α × (ℕ × ℕ) => q.2.1) := PT.fst (PT.snd PT.id)
  have q22 : PT (fun q : α × (ℕ × ℕ) => q.2.2) := PT.snd (PT.snd PT.id)
  exact PT.map (xs := fun a => cActive (f a))
    (f := fun (a : α) (e : ℕ × ℕ) => (e, cSchedule (f a) (v a) (j a) e.1 e.2))
    (mg_cActive_comp h)
    (PT.prodMk q2 (sc_cSchedule_comp (h.comp q1) (hv.comp q1) (hj.comp q1) q21 q22))

end PTs

theorem cTight_pt : PT (fun p : CData × ℕ => cTight p.1 p.2) :=
  sc_cTight_comp (PT.fst PT.id) (PT.snd PT.id)

theorem cTarget_pt : PT (fun p : CData × ℕ × ℕ => cTarget p.1 p.2.1 p.2.2) :=
  sc_cTarget_comp (PT.fst PT.id) (PT.fst (PT.snd PT.id)) (PT.snd (PT.snd PT.id))

theorem cU_pt : PT (fun p : CData × ℕ => cU p.1 p.2) :=
  sc_cU_comp (PT.fst PT.id) (PT.snd PT.id)

theorem cSchedule_pt :
    PT (fun p : CData × ℕ × ℕ × ℕ × ℕ => cSchedule p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) :=
  sc_cSchedule_comp (PT.fst PT.id) (PT.fst (PT.snd PT.id)) (PT.fst (PT.snd (PT.snd PT.id)))
    (PT.fst (PT.snd (PT.snd (PT.snd PT.id)))) (PT.snd (PT.snd (PT.snd (PT.snd PT.id))))

theorem cRem_pt : PT (fun d : CData => cRem d) := sc_cRem_comp PT.id

theorem cSiteSum_pt :
    PT (fun p : CData × ℕ × ℕ × List ℕ => cSiteSum p.1 p.2.1 p.2.2.1 p.2.2.2) :=
  sc_cSiteSum_comp (PT.fst PT.id) (PT.fst (PT.snd PT.id)) (PT.fst (PT.snd (PT.snd PT.id)))
    (PT.snd (PT.snd (PT.snd PT.id)))

theorem cBlankOf_pt : PT (fun p : CData × ℕ => cBlankOf p.1 p.2) :=
  sc_cBlankOf_comp (PT.fst PT.id) (PT.snd PT.id)

theorem cLabels_pt : PT (fun d : CData => cLabels d) := sc_cLabels_comp PT.id

theorem cBlankState_pt : PT (fun d : CData => cBlankState d) := sc_cBlankState_comp PT.id

theorem cZ0_pt : PT (fun d : CData => cZ0 d) := sc_cZ0_comp PT.id

theorem cGammaTable_pt : PT (fun p : CData × ℕ × ℕ => cGammaTable p.1 p.2.1 p.2.2) :=
  sc_cGammaTable_comp (PT.fst PT.id) (PT.fst (PT.snd PT.id)) (PT.snd (PT.snd PT.id))

end Forest.Est
