import Endpoint.External.RouteVisitsNode
import Endpoint.External.DiscoveryGrowth

/-! # Summing over discovered blocks: the replay of the successful stages

Fix the visited colouring `y` and a finite set `src` of marked source colourings
(`X_j ∈ p`). The layers of the replay are the prefixes `cut n` of the discovery
records of the sources (`rlayer`); the parent of a prefix is its prefix with one
event less, exactly as in `DiscoveryGrowth`. The weight of a record is the
product of the normalised block weights `psi` (`RouteVisitsNode`) of its nodes.

At event `k` of a record, the *new positions* `newPos r k` are the positions tested
at `k` not tested at an earlier successful stage (`route.tex`: `V_β^new`); every
original hit of stage `k` lies there (`later_untested`). For every core block `β`
either `newPos ∩ β` contains a visible user (then all its records cost at most one,
`psi_sum`; these are counted by `visCount`), or it contains none, and the records
with a hit there cost at most `C₇ (|V'|/q + A_β(V'; y))` (`psi_hidden`), summed in
`stageH`. Hence the offered children of a stage weigh at most
`visCount + stageH` (`rlayer_allowance`), and with the potential
`pot r n = Σ_{k < n} (visCount r k + stageH r k)` the record costs
`rcost r = Π psi · e^{-pot}` form a `Growth` (`replay`). Backward induction
(`Endpoint.Explore.Growth.total`) and the root count (`rlayer0_sum`: at most
`64^W` patterns at fixed `W`, `pattern_count`) give `replay_bound`:

`Σ_{records r of src} Π_{nodes} psi ≤ e^{B} (L + 1) 64^L`

whenever `W ≤ L` and the potential of every complete record is at most `B`
(the potential bound is `RouteVisitsPotential.pot_le`).
-/

open Finset ColoringFiveQuarters Endpoint.External.Route Endpoint.External.RouteModel
  Endpoint.External.Compression Endpoint.External.Discovery Endpoint.External.Fine
  Endpoint.Explore

noncomputable section

namespace Endpoint.External.RouteVisits

universe u

variable {W : Type u} [Fintype W] [LinearOrder W] {G : SimpleGraph W} [DecidableRel G.Adj]
  {q : ℕ} (E : Explorer G q) (A : ℕ) (y : W → ℕ) (af : ℝ)

/-- The positions first tested at event `k` (`V^new`). -/
def newPos (r : Record E.F.N W) (k : ℕ) : Finset W :=
  E.testedRec r k \ (range k).biUnion fun k' => E.testedRec r k'

/-- The number of blocks with a visible user among the new positions of event `k`. -/
def visCount (r : Record E.F.N W) (k : ℕ) : ℕ :=
  (E.coreBlocks.filter fun β => (newPos E r k ∩ E.bset β ∩ vis E.a E.b y).Nonempty).card

/-- The stage sum `H_stage = C₇ Σ_β (|V_β^new|/q + A_β(V_β^new; y))`. -/
def stageH (r : Record E.F.N W) (k : ℕ) : ℝ :=
  C7 E af * ∑ β ∈ E.coreBlocks,
    (((newPos E r k ∩ E.bset β).card : ℝ) / q + E.A β (newPos E r k ∩ E.bset β) y)

/-- The potential of the first `n` events. -/
def pot (r : Record E.F.N W) (n : ℕ) : ℝ :=
  ∑ k ∈ range n, ((visCount E y r k : ℝ) + stageH E y af r k)

/-- The cost of a (partial) record. -/
def rcost (r : Record E.F.N W) : ℝ :=
  (r.nodes.map fun nd => psi E A y af nd.1 nd.2).prod * Real.exp (-pot E y af r r.steps)

/-- The layers: prefixes of the records of the sources. -/
def rlayer (src : Finset (W → ℕ)) (j : W) (n : ℕ) : Finset (Record E.F.N W) :=
  src.image fun X => (E.fullRecord X j).cut n

/-- The possible children of event `n`: block records with an original user among the
new positions. -/
def roffered (n : ℕ) (r : Record E.F.N W) : Finset (Node E.F.N W) :=
  if r.steps = n then
    E.coreBlocks.biUnion fun β =>
      ((supps E β).filter fun z => (rows z ∩ newPos E r n).Nonempty).image fun z => (β, z)
  else ∅

/-- The factor of the next event. -/
def rA (n : ℕ) (r : Record E.F.N W) : ℝ :=
  if r.steps = n then
    rcost E A y af r * Real.exp (-((visCount E y r n : ℝ) + stageH E y af r n))
  else rcost E A y af r

variable {E A y af}

private theorem rv_kids_append (l₁ l₂ : List Event) : kids (l₁ ++ l₂) = kids l₁ + kids l₂ := by
  induction l₁ with
  | nil => simp [kids]
  | cons e l ih =>
    cases e with
    | finish => simp only [List.cons_append, kids, ih]
    | add σ c => simp only [List.cons_append, kids, ih]; omega

private theorem rv_kids_take_le (l : List Event) {n m : ℕ} (h : n ≤ m) :
    kids (l.take n) ≤ kids (l.take m) := by
  have e : l.take m = l.take n ++ (l.take m).drop n := by
    conv_lhs => rw [← List.take_append_drop n (l.take m)]
    rw [List.take_take, min_eq_left h]
  rw [e, rv_kids_append]
  omega

omit [Fintype W] [LinearOrder W] in
private theorem rv_cut_cut {N : ℕ} (r : Record N W) {n m : ℕ} (h : n ≤ m) :
    (r.cut m).cut n = r.cut n := by
  obtain ⟨t, P, nodes, s⟩ := r
  simp only [Record.cut, List.take_take, Record.mk.injEq, true_and]
  refine ⟨?_, by omega⟩
  rw [min_eq_left]
  have := rv_kids_take_le P h
  omega

omit [Fintype W] [LinearOrder W] in
private theorem rv_rec_ext {N : ℕ} {r r' : Record N W} (h1 : r.total = r'.total)
    (h2 : r.pattern = r'.pattern) (h3 : r.nodes = r'.nodes) (h4 : r.steps = r'.steps) :
    r = r' := by
  obtain ⟨⟩ := r
  obtain ⟨⟩ := r'
  simp only at h1 h2 h3 h4
  subst h1 h2 h3 h4
  rfl

omit [Fintype W] in
private theorem rv_before_cut {N : ℕ} (r : Record N W) {k m : ℕ} (h : k ≤ m) :
    (r.cut m).before k = r.before k := by
  unfold Record.before Record.cut
  simp only [List.take_take]
  rw [min_eq_left (by have := rv_kids_take_le r.pattern h; omega)]

private theorem rv_flatMap_drop_take {α β : Type*} (L : List α) (f : α → List β) (m : ℕ)
    (hm : m < L.length) :
    ((L.flatMap f).drop ((L.take m).map fun a => (f a).length).sum).take (f L[m]).length =
      f L[m] := by
  have e : L.flatMap f = (L.take m).flatMap f ++ (f L[m] ++ (L.drop (m+1)).flatMap f) := by
    rw [← List.flatMap_cons, ← List.drop_eq_getElem_cons hm, ← List.flatMap_append,
      List.take_append_drop]
  rw [e, List.drop_left' (by rw [List.length_flatMap]), List.take_left' rfl]

private theorem rv_take_flatMap_sum {α β : Type*} (f : α → List β) (l : List α) (m : ℕ) :
    (l.flatMap f).take (((l.take m).map fun a => (f a).length).sum) = (l.take m).flatMap f := by
  have e := List.take_append_drop m l
  generalize l.take m = l1 at e ⊢
  generalize l.drop m = l2 at e
  subst e
  rw [List.flatMap_append, List.take_left' List.length_flatMap]

private theorem rv_cut_nodes (X : W → ℕ) (j : W) (m : ℕ) :
    ((E.fullRecord X j).cut m).nodes =
      ((E.found X j).take (1 + kids ((E.pattern X j).take m))).map fun β => (β, E.label X β) := by
  simp only [Record.cut, Explorer.fullRecord]
  rw [List.map_take]

private theorem rv_cut_steps (X : W → ℕ) (j : W) (m : ℕ) :
    ((E.fullRecord X j).cut m).steps = min m (E.pattern X j).length := rfl

private theorem rv_cut_pattern (X : W → ℕ) (j : W) (m : ℕ) :
    ((E.fullRecord X j).cut m).pattern = E.pattern X j := rfl

private theorem rv_kids_le_found (X : W → ℕ) (j : W) (n : ℕ) :
    1 + kids ((E.pattern X j).take n) ≤ (E.found X j).length := by
  rw [← E.nodes_length X j]
  have h := rv_kids_take_le (E.pattern X j) (le_max_left n (E.pattern X j).length)
  rw [List.take_of_length_le (le_max_right _ _)] at h
  omega

private theorem rv_eventAt_cut (X : W → ℕ) (j : W) {k m : ℕ} (hkm : k ≤ m) :
    ((E.fullRecord X j).cut m).eventAt k = (E.fullRecord X j).eventAt k := by
  by_cases hk : k < (E.pattern X j).length
  · rcases E.event_log X j hk with h | ⟨hm, h, -, -, hcur, -⟩
    · simp [Record.eventAt, Record.cut, Explorer.fullRecord, List.getElem?_eq_getElem hk, h]
    · simp only [Record.eventAt, Record.cut, Explorer.fullRecord, List.getElem?_eq_getElem hk, h]
      rw [List.getElem?_take_of_lt]
      have := rv_kids_take_le (E.pattern X j) hkm
      omega
  · have : (E.pattern X j)[k]? = none := List.getElem?_eq_none_iff.mpr (by omega)
    simp [Record.eventAt, Record.cut, Explorer.fullRecord, this]

private theorem rv_testedRec_cut (X : W → ℕ) (j : W) {k m : ℕ} (hkm : k ≤ m) :
    E.testedRec ((E.fullRecord X j).cut m) k = E.testedRec (E.fullRecord X j) k := by
  unfold Explorer.testedRec
  rw [rv_eventAt_cut X j hkm, rv_before_cut _ hkm]

private theorem rv_newPos_cut (X : W → ℕ) (j : W) {k m : ℕ} (hkm : k ≤ m) :
    newPos E ((E.fullRecord X j).cut m) k = newPos E (E.fullRecord X j) k := by
  unfold newPos
  rw [rv_testedRec_cut X j hkm]
  congr 1
  refine biUnion_congr rfl fun k' hk' => rv_testedRec_cut X j ?_
  rw [mem_range] at hk'
  omega

private theorem rv_visCount_cut (X : W → ℕ) (j : W) {k m : ℕ} (hkm : k ≤ m) :
    visCount E y ((E.fullRecord X j).cut m) k = visCount E y (E.fullRecord X j) k := by
  unfold visCount
  rw [rv_newPos_cut X j hkm]

private theorem rv_stageH_cut (X : W → ℕ) (j : W) {k m : ℕ} (hkm : k ≤ m) :
    stageH E y af ((E.fullRecord X j).cut m) k = stageH E y af (E.fullRecord X j) k := by
  unfold stageH
  rw [rv_newPos_cut X j hkm]

private theorem rv_pot_cut (X : W → ℕ) (j : W) {n m : ℕ} (h : n ≤ m + 1) :
    pot E y af ((E.fullRecord X j).cut m) n = pot E y af (E.fullRecord X j) n := by
  unfold pot
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  rw [rv_visCount_cut X j (by omega : k ≤ m), rv_stageH_cut X j (by omega : k ≤ m)]

private theorem rv_pot_succ (r : Record E.F.N W) (n : ℕ) :
    pot E y af r (n + 1) = pot E y af r n + ((visCount E y r n : ℝ) + stageH E y af r n) :=
  sum_range_succ _ _

private theorem rv_testedRec_none (X : W → ℕ) (j : W) {k : ℕ} (hk : (E.pattern X j).length ≤ k) :
    E.testedRec (E.fullRecord X j) k = ∅ := by
  have h : (E.pattern X j)[k]? = none := List.getElem?_eq_none_iff.mpr hk
  simp [Explorer.testedRec, Record.eventAt, Explorer.fullRecord, h]

private theorem rv_testedRec_finish (X : W → ℕ) (j : W) {k : ℕ}
    (hk : k < (E.pattern X j).length) (h : (E.pattern X j)[k] = Event.finish) :
    E.testedRec (E.fullRecord X j) k = ∅ := by
  have h' : (E.pattern X j)[k]? = some Event.finish := by rw [List.getElem?_eq_getElem hk, h]
  simp [Explorer.testedRec, Record.eventAt, Explorer.fullRecord, h']

private theorem rv_newPos_none (X : W → ℕ) (j : W) {k : ℕ} (hk : (E.pattern X j).length ≤ k) :
    newPos E (E.fullRecord X j) k = ∅ := by
  unfold newPos
  rw [rv_testedRec_none X j hk, empty_sdiff]

private theorem rv_visCount_empty (r : Record E.F.N W) (k : ℕ) (h : newPos E r k = ∅) :
    visCount E y r k = 0 := by
  unfold visCount
  rw [h]
  simp

private theorem rv_stageH_empty (r : Record E.F.N W) (k : ℕ) (h : newPos E r k = ∅) :
    stageH E y af r k = 0 := by
  unfold stageH
  rw [h]
  simp [Explorer.A, Endpoint.Explore.shadow]

private theorem rv_before_eq (X : W → ℕ) (j : W) {k m : ℕ}
    (hkids : kids ((E.pattern X j).take k) =
          (((E.log X j).take m).map fun r => r.children.length).sum) :
    (E.fullRecord X j).before k =
      (E.blk j :: ((E.log X j).take m).flatMap (·.children)).toFinset := by
  unfold Record.before
  simp only [Explorer.fullRecord]
  rw [hkids, List.map_take, List.map_map]
  have hid : (Prod.fst ∘ fun β => (β, E.label X β)) = id := rfl
  rw [hid, List.map_id]
  congr 1
  conv_lhs => rw [E.found_eq X j]
  rw [Nat.add_comm, List.take_succ_cons, rv_take_flatMap_sum]

private theorem rv_testedRec_add (X : W → ℕ) (j : W) {k m : ℕ}
    (hk : k < (E.pattern X j).length) (hm : m < (E.log X j).length)
    (hPk : (E.pattern X j)[k] =
      Event.add (E.log X j)[m].stage ((E.log X j)[m].children.length - 1))
    (hkids : kids ((E.pattern X j).take k) =
          (((E.log X j).take m).map fun r => r.children.length).sum)
    (hfound : (E.found X j)[cur ((E.pattern X j).take k)]? = some (E.log X j)[m].parent) :
    E.testedRec (E.fullRecord X j) k = (E.log X j)[m].tested := by
  have hls := E.log_spec X j m hm
  dsimp only at hls
  rw [hls.1]
  have hPk' : (E.pattern X j)[k]? =
      some (Event.add (E.log X j)[m].stage ((E.log X j)[m].children.length - 1)) := by
    rw [List.getElem?_eq_getElem hk, hPk]
  unfold Explorer.testedRec
  rw [rv_before_eq X j hkids]
  unfold Record.eventAt
  simp only [Explorer.fullRecord]
  rw [hPk']
  simp only [List.getElem?_map, hfound, Option.map_some, E.rows_label]

/-- The effect of one pattern event, with the index of its successful stage. -/
private theorem rv_step_data (X : W → ℕ) (j : W) {n : ℕ} (hn : n < (E.pattern X j).length) :
    ((E.pattern X j)[n] = Event.finish ∧
      kids ((E.pattern X j).take (n + 1)) = kids ((E.pattern X j).take n)) ∨
    ∃ hm : ((E.pattern X j).take n).countP isAdd < (E.log X j).length,
      (E.found X j).take (1 + kids ((E.pattern X j).take (n + 1))) =
        (E.found X j).take (1 + kids ((E.pattern X j).take n)) ++
          (E.log X j)[((E.pattern X j).take n).countP isAdd].children ∧
      E.testedRec (E.fullRecord X j) n =
        (E.log X j)[((E.pattern X j).take n).countP isAdd].tested := by
  rcases E.event_log X j hn with h | ⟨hm, hev, hne, hk, -, hpar⟩
  · left
    refine ⟨h, ?_⟩
    rw [List.take_add_one, List.getElem?_eq_getElem hn, h, Option.toList_some, rv_kids_append]
    simp [kids]
  · right
    refine ⟨hm, ?_, rv_testedRec_add X j hn hm hev hk hpar⟩
    have hc := List.length_pos_of_ne_nil hne
    have hk1 : kids ((E.pattern X j).take (n + 1)) = kids ((E.pattern X j).take n) +
        (E.log X j)[((E.pattern X j).take n).countP isAdd].children.length := by
      rw [List.take_add_one, List.getElem?_eq_getElem hn, hev, Option.toList_some, rv_kids_append]
      simp only [kids]
      omega
    rw [hk1, ← add_assoc, List.take_add]
    congr 1
    rw [E.found_eq X j, hk, add_comm 1, List.drop_succ_cons]
    exact rv_flatMap_drop_take _ _ _ hm

private theorem rv_newNodes_eq (X : W → ℕ) (j : W) {n : ℕ} (hn : n < (E.pattern X j).length)
    {D : List (Fin E.F.N ⊕ W)}
    (hfa : (E.found X j).take (1 + kids ((E.pattern X j).take (n + 1))) =
      (E.found X j).take (1 + kids ((E.pattern X j).take n)) ++ D) :
    ((E.fullRecord X j).cut (n + 1)).newNodes n =
      (D.map fun β => (β, E.label X β)).toFinset := by
  have hb := rv_kids_le_found (E := E) X j n
  unfold Record.newNodes
  rw [if_pos (by rw [rv_cut_steps]; omega), rv_cut_nodes, rv_cut_pattern, hfa, List.map_append,
    List.drop_left' (by simp; omega)]

private theorem rv_log_tested (X : W → ℕ) (j : W) {r : StageRec E.F.N W} (hr : r ∈ E.log X j) :
    r.tested ⊆ E.testSet r.parent (E.usersIn X r.parent) r.stage := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
  rw [(E.log_spec X j k hk).1]
  exact filter_subset _ _

private theorem rv_testSet_sub (β : Fin E.F.N ⊕ W) (us : Finset W) (σ : Stage) :
    E.testSet β us σ ⊆ E.core := by
  cases σ with
  | direct => exact filter_subset _ _
  | large =>
    cases β with
    | inl i => exact filter_subset _ _
    | inr _ => exact empty_subset _
  | bin ℓ =>
    cases β with
    | inl i => exact filter_subset _ _
    | inr _ => exact empty_subset _

private theorem rv_countP_lt (P : List Event) {k n : ℕ} (hkn : k < n) (hk : k < P.length)
    (h : isAdd P[k] = true) : (P.take k).countP isAdd < (P.take n).countP isAdd := by
  have h1 : (P.take (k + 1)).countP isAdd = (P.take k).countP isAdd + 1 := by
    rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.countP_append]
    simp [h]
  have h2 : (P.take (k + 1)).countP isAdd ≤ (P.take n).countP isAdd := by
    have e : P.take (k + 1) = (P.take n).take (k + 1) := by
      rw [List.take_take, min_eq_left (by omega)]
    rw [e]
    exact (List.take_sublist _ _).countP_le
  omega

/-- A hit of the successful stage of event `n` lies among the new positions. -/
private theorem rv_hit_new (X : W → ℕ) (j : W) {n : ℕ} (hn : n < (E.pattern X j).length)
    (hm : ((E.pattern X j).take n).countP isAdd < (E.log X j).length)
    (htn : E.testedRec (E.fullRecord X j) n =
      (E.log X j)[((E.pattern X j).take n).countP isAdd].tested)
    {v : W} (hv : v ∈ (E.log X j)[((E.pattern X j).take n).countP isAdd].tested)
    (hvX : E.IsUser X v) :
    v ∈ newPos E (E.fullRecord X j) n := by
  unfold newPos
  rw [mem_sdiff, htn]
  refine ⟨hv, ?_⟩
  rw [mem_biUnion]
  rintro ⟨k, hk, hvk⟩
  rw [mem_range] at hk
  have hkl : k < (E.pattern X j).length := by omega
  rcases E.event_log X j hkl with h | ⟨hm', hev, -, hkids, -, hpar⟩
  · rw [rv_testedRec_finish X j hkl h] at hvk
    simp at hvk
  · rw [rv_testedRec_add X j hkl hm' hev hkids hpar] at hvk
    have hlt := rv_countP_lt (E.pattern X j) hk hkl (by rw [hev]; rfl)
    exact E.later_untested X j hlt hm hvk hvX hv

private theorem rv_rcost_nonneg (hq : 4 ≤ q) (haf : 0 < af) (r : Record E.F.N W) :
    0 ≤ rcost E A y af r := by
  unfold rcost
  refine mul_nonneg (List.prod_nonneg ?_) (Real.exp_pos _).le
  intro x hx
  obtain ⟨nd, -, rfl⟩ := List.mem_map.mp hx
  exact psi_nonneg hq haf nd.1 nd.2

private theorem rv_cut_zero (X : W → ℕ) (j : W) :
    (E.fullRecord X j).cut 0 =
      ⟨E.Wc X j, E.pattern X j, [(E.blk j, E.label X (E.blk j))], 0⟩ := by
  refine rv_rec_ext rfl rfl ?_ ?_
  · rw [rv_cut_nodes]
    simp [kids, E.found_eq X j]
  · rw [rv_cut_steps]
    simp

private theorem rv_C7_nonneg (haf : 0 < af) : 0 ≤ C7 E af := by
  unfold C7
  have h := releaseC_pos.{u}
  rw [zero_mul, add_zero]
  exact add_nonneg (div_nonneg (by norm_num) haf.le)
    (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (Real.exp_pos _).le)

/-- Cutting twice. -/
theorem cut_cut' {N : ℕ} (r : Record N W) (n : ℕ) : (r.cut (n + 1)).cut n = r.cut n := by
  exact rv_cut_cut r (Nat.le_succ n)

theorem rlayer_prev {src : Finset (W → ℕ)} {j : W} (n : ℕ) {r : Record E.F.N W}
    (hr : r ∈ rlayer E src j (n + 1)) : r.cut n ∈ rlayer E src j n := by
  obtain ⟨X, hX, rfl⟩ := mem_image.mp hr
  exact mem_image.mpr ⟨X, hX, (cut_cut' _ n).symm⟩

/-- Siblings enter in the fixed order (`layer_uniq` on the larger layers of all marked
colourings). -/
theorem rlayer_uniq {src : Finset (W → ℕ)} {j : W} (hsrc : src ⊆ E.marked j) (hj : j ∈ E.core)
    (n : ℕ) (p : Record E.F.N W) :
    Set.InjOn (fun r : Record E.F.N W => r.newNodes n)
      (↑((rlayer E src j (n + 1)).filter fun r => r.cut n = p) : Set (Record E.F.N W)) := by
  have hsub : rlayer E src j (n + 1) ⊆ E.layer j (n + 1) := image_subset_image hsrc
  exact (Explorer.layer_uniq hj n p).mono (coe_subset.mpr (filter_subset_filter _ hsub))

/-- The actual children are offered: they have an original hit among the new positions
(`child_hit`, `later_untested`). -/
theorem rlayer_avail {src : Finset (W → ℕ)} {j : W} (hsrc : src ⊆ E.marked j) (hj : j ∈ E.core)
    (n : ℕ) {r : Record E.F.N W} (hr : r ∈ rlayer E src j (n + 1)) :
    r.newNodes n ⊆ roffered E n (r.cut n) := by
  obtain ⟨X, hX, rfl⟩ := mem_image.mp hr
  rw [cut_cut']
  by_cases hs : ((E.fullRecord X j).cut (n + 1)).steps = n + 1
  swap
  · unfold Record.newNodes
    rw [if_neg hs]
    exact empty_subset _
  have hn : n < (E.pattern X j).length := by
    rw [rv_cut_steps] at hs
    omega
  rcases rv_step_data X j hn with ⟨h, hk⟩ | ⟨hm, hfa, htn⟩
  · have hfa : (E.found X j).take (1 + kids ((E.pattern X j).take (n + 1))) =
        (E.found X j).take (1 + kids ((E.pattern X j).take n)) ++ [] := by
      rw [hk, List.append_nil]
    rw [rv_newNodes_eq X j hn hfa]
    simp
  · rw [rv_newNodes_eq X j hn hfa]
    have hsteps : ((E.fullRecord X j).cut n).steps = n := by
      rw [rv_cut_steps]
      omega
    unfold roffered
    rw [if_pos hsteps, rv_newPos_cut X j le_rfl]
    intro x hx
    rw [List.mem_toFinset, List.mem_map] at hx
    obtain ⟨γ, hγ, rfl⟩ := hx
    have hrec := List.getElem_mem hm
    obtain ⟨v, -, hvγ, hvt, hvu⟩ := E.child_hit X j hrec hγ
    have hvc := rv_testSet_sub _ _ _ (rv_log_tested X j hrec hvt)
    have hvβ : v ∈ E.bset γ := by
      rw [← hvγ]
      exact (E.blk_mem hvc).2
    have hγc : γ ∈ E.coreBlocks := by
      apply E.found_core X hj
      rw [E.found_eq X j]
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_, hrec, hγ⟩)
    rw [mem_biUnion]
    refine ⟨γ, hγc, mem_image.mpr ⟨E.label X γ, mem_filter.mpr ⟨?_, v, ?_⟩, rfl⟩⟩
    · exact mem_product.mpr ⟨mem_powerset.mpr (filter_subset _ _),
        mem_powerset.mpr (filter_subset _ _)⟩
    · rw [mem_inter, E.rows_label]
      exact ⟨mem_filter.mpr ⟨hvβ, hvu⟩, rv_hit_new X j hn hm htn hvt hvu⟩

theorem rA_nonneg (hq : 4 ≤ q) (haf : 0 < af) (n : ℕ) (r : Record E.F.N W) :
    0 ≤ rA E A y af n r := by
  unfold rA
  split_ifs
  · exact mul_nonneg (rv_rcost_nonneg hq haf r) (Real.exp_pos _).le
  · exact rv_rcost_nonneg hq haf r

/-- Extending a prefix multiplies its cost by the factor of the event and the weights of
the new nodes (the potential of the earlier events is read from the prefix). -/
theorem rlayer_local {src : Finset (W → ℕ)} {j : W} (hsrc : src ⊆ E.marked j) (hj : j ∈ E.core)
    (n : ℕ) {r : Record E.F.N W} (hr : r ∈ rlayer E src j (n + 1)) :
    rcost E A y af r ≤ rA E A y af n (r.cut n) * ∏ nd ∈ r.newNodes n, psi E A y af nd.1 nd.2 := by
  obtain ⟨X, hX, rfl⟩ := mem_image.mp hr
  rw [cut_cut']
  by_cases hn : n < (E.pattern X j).length
  · have hb := rv_kids_le_found (E := E) X j n
    have hmono := rv_kids_take_le (E.pattern X j) (by omega : n ≤ n + 1)
    obtain ⟨D, hfa⟩ : ∃ D, (E.found X j).take (1 + kids ((E.pattern X j).take (n + 1))) =
        (E.found X j).take (1 + kids ((E.pattern X j).take n)) ++ D := by
      refine ⟨((E.found X j).drop (1 + kids ((E.pattern X j).take n))).take
        (kids ((E.pattern X j).take (n + 1)) - kids ((E.pattern X j).take n)), ?_⟩
      rw [← List.take_add]
      congr 1
      omega
    have hnd : (D.map fun β => (β, E.label X β)).Nodup := by
      have h1 : ((E.found X j).take (1 + kids ((E.pattern X j).take (n + 1)))).Nodup :=
        (E.found_nodup X j).sublist (List.take_sublist _ _)
      rw [hfa, List.nodup_append] at h1
      exact h1.2.1.map (fun x y h => congrArg Prod.fst h)
    rw [rv_newNodes_eq X j hn hfa, List.prod_toFinset _ hnd]
    unfold rA rcost
    rw [if_pos (by rw [rv_cut_steps]; omega)]
    rw [rv_cut_nodes, rv_cut_nodes, rv_cut_steps, rv_cut_steps, hfa,
      min_eq_left hn.le, min_eq_left (by omega : n + 1 ≤ (E.pattern X j).length),
      rv_pot_cut (n := n + 1) (m := n + 1) X j (by omega),
      rv_pot_cut (n := n) (m := n) X j (by omega),
      rv_visCount_cut X j (le_refl n), rv_stageH_cut X j (le_refl n), rv_pot_succ]
    have e : Real.exp (-(pot E y af (E.fullRecord X j) n +
        ((visCount E y (E.fullRecord X j) n : ℝ) + stageH E y af (E.fullRecord X j) n))) =
        Real.exp (-pot E y af (E.fullRecord X j) n) *
          Real.exp (-((visCount E y (E.fullRecord X j) n : ℝ) +
            stageH E y af (E.fullRecord X j) n)) := by
      rw [neg_add, Real.exp_add]
    rw [e]
    simp only [List.map_append, List.prod_append]
    apply le_of_eq
    ring
  · rw [E.cut_full X j (by omega : (E.pattern X j).length ≤ n + 1),
      E.cut_full X j (by omega : (E.pattern X j).length ≤ n)]
    have hnew : (E.fullRecord X j).newNodes n = ∅ := by
      unfold Record.newNodes
      rw [if_neg (by show ¬ (E.pattern X j).length = n + 1; omega)]
    rw [hnew, prod_empty, mul_one]
    unfold rA
    split_ifs with hs
    · have h0 := rv_newPos_none (E := E) X j (by omega : (E.pattern X j).length ≤ n)
      rw [rv_visCount_empty _ _ h0, rv_stageH_empty _ _ h0]
      simp
    · exact le_rfl

/-- The allowance of a stage pays for all its possible children (`psi_sum`, `psi_hidden`). -/
theorem rlayer_allowance (hq : 8 ≤ q) (ha : E.a < q) (hb : E.b < q) (haf : 0 < af)
    (hA : af * q ≤ 2 * A) (hA0 : 0 < A) {src : Finset (W → ℕ)} {j : W} (n : ℕ)
    {p : Record E.F.N W} (hp : p ∈ rlayer E src j n) :
    rA E A y af n p * Real.exp (∑ nd ∈ roffered E n p, psi E A y af nd.1 nd.2) ≤
      rcost E A y af p := by
  have hc := rv_rcost_nonneg (A := A) (y := y) (by omega) haf p
  have hC7 := rv_C7_nonneg (E := E) haf
  unfold rA roffered
  split_ifs with hs
  swap
  · simp
  have key : ∀ β ∈ E.coreBlocks,
      ∑ z ∈ (supps E β).filter (fun z => (rows z ∩ newPos E p n).Nonempty), psi E A y af β z ≤
        (if (newPos E p n ∩ E.bset β ∩ vis E.a E.b y).Nonempty then (1 : ℝ) else 0) +
          C7 E af * (((newPos E p n ∩ E.bset β).card : ℝ) / q +
            E.A β (newPos E p n ∩ E.bset β) y) := by
    intro β hβ
    have hC : 0 ≤ C7 E af * (((newPos E p n ∩ E.bset β).card : ℝ) / q +
        E.A β (newPos E p n ∩ E.bset β) y) :=
      mul_nonneg hC7 (add_nonneg (by positivity) (E.A_nonneg _ _ _))
    split_ifs with hv
    · have h1 : ∑ z ∈ (supps E β).filter (fun z => (rows z ∩ newPos E p n).Nonempty),
            psi E A y af β z ≤ ∑ z ∈ supps E β, psi E A y af β z :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun z _ _ => psi_nonneg (by omega) haf β z
      have h2 := psi_sum (A := A) (y := y) hq ha hb haf hA hA0 hβ
      linarith
    · have hdisj : Disjoint (newPos E p n ∩ E.bset β) (vis E.a E.b y) := by
        rw [disjoint_left]
        intro v hv1 hv2
        exact hv ⟨v, mem_inter.mpr ⟨hv1, hv2⟩⟩
      have hfeq : (supps E β).filter (fun z => (rows z ∩ newPos E p n).Nonempty) =
          (supps E β).filter (fun z => (rows z ∩ (newPos E p n ∩ E.bset β)).Nonempty) := by
        refine filter_congr fun z hz => ?_
        have hzs : rows z ⊆ E.bset β := by
          obtain ⟨h1, h2⟩ := mem_product.mp hz
          exact union_subset (mem_powerset.mp h1) (mem_powerset.mp h2)
        constructor
        · rintro ⟨v, hv⟩
          rw [mem_inter] at hv
          exact ⟨v, mem_inter.mpr ⟨hv.1, mem_inter.mpr ⟨hv.2, hzs hv.1⟩⟩⟩
        · rintro ⟨v, hv⟩
          rw [mem_inter, mem_inter] at hv
          exact ⟨v, mem_inter.mpr ⟨hv.1, hv.2.1⟩⟩
      rw [hfeq]
      have := psi_hidden (A := A) hq ha hb haf hA hA0 hβ inter_subset_right hdisj
      linarith
  have hpd : (↑E.coreBlocks : Set (Fin E.F.N ⊕ W)).PairwiseDisjoint fun β =>
      ((supps E β).filter fun z => (rows z ∩ newPos E p n).Nonempty).image fun z => (β, z) := by
    intro β _ β' _ hne
    simp only [Function.onFun]
    rw [disjoint_left]
    intro nd h1 h2
    obtain ⟨z, -, rfl⟩ := mem_image.mp h1
    obtain ⟨z', -, he⟩ := mem_image.mp h2
    exact hne (congrArg Prod.fst he).symm
  have hsum : ∑ nd ∈ E.coreBlocks.biUnion (fun β =>
        ((supps E β).filter fun z => (rows z ∩ newPos E p n).Nonempty).image fun z => (β, z)),
        psi E A y af nd.1 nd.2 ≤ (visCount E y p n : ℝ) + stageH E y af p n := by
    rw [sum_biUnion hpd]
    calc _ = ∑ β ∈ E.coreBlocks,
          ∑ z ∈ (supps E β).filter (fun z => (rows z ∩ newPos E p n).Nonempty),
            psi E A y af β z := by
          refine sum_congr rfl fun β _ => ?_
          rw [sum_image fun z _ z' _ h => (Prod.ext_iff.mp h).2]
      _ ≤ ∑ β ∈ E.coreBlocks,
          ((if (newPos E p n ∩ E.bset β ∩ vis E.a E.b y).Nonempty then (1 : ℝ) else 0) +
            C7 E af * (((newPos E p n ∩ E.bset β).card : ℝ) / q +
              E.A β (newPos E p n ∩ E.bset β) y)) := sum_le_sum key
      _ = _ := by
          rw [sum_add_distrib, sum_boole, ← mul_sum]
          rfl
  calc rcost E A y af p * Real.exp (-((visCount E y p n : ℝ) + stageH E y af p n)) *
        Real.exp (∑ nd ∈ E.coreBlocks.biUnion (fun β =>
          ((supps E β).filter fun z => (rows z ∩ newPos E p n).Nonempty).image fun z => (β, z)),
          psi E A y af nd.1 nd.2)
      = rcost E A y af p * Real.exp (∑ nd ∈ E.coreBlocks.biUnion (fun β =>
          ((supps E β).filter fun z => (rows z ∩ newPos E p n).Nonempty).image fun z => (β, z)),
          psi E A y af nd.1 nd.2 - ((visCount E y p n : ℝ) + stageH E y af p n)) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
    _ ≤ rcost E A y af p * 1 :=
        mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by linarith)) hc
    _ = _ := mul_one _

/-- The replay of the successful stages as a `Growth`. -/
def replay (hq : 8 ≤ q) (ha : E.a < q) (hb : E.b < q) (haf : 0 < af)
    (hA : af * q ≤ 2 * A) (hA0 : 0 < A) (src : Finset (W → ℕ)) (j : W)
    (hsrc : src ⊆ E.marked j) (hj : j ∈ E.core) :
    Growth (Record E.F.N W) (Node E.F.N W) where
  layer := rlayer E src j
  parent n r := r.cut n
  cost _ r := rcost E A y af r
  choices n r := r.newNodes n
  offered := roffered E
  price _ _ nd := psi E A y af nd.1 nd.2
  A := rA E A y af
  prev n _ hr := rlayer_prev n hr
  uniq n p := rlayer_uniq hsrc hj n p
  avail n _ hr := rlayer_avail hsrc hj n hr
  priced _ _ nd _ := psi_nonneg (by omega) haf nd.1 nd.2
  scale n p := rA_nonneg (by omega) haf n p
  local_cost n _ hr := rlayer_local hsrc hj n hr
  allowance n _ hp := rlayer_allowance hq ha hb haf hA hA0 n hp

/-- The roots: at most `64^W` patterns for each `W ≤ L`, and `Σ_z psi(β(j), z) ≤ 1`. -/
theorem rlayer0_sum (hq : 8 ≤ q) (ha : E.a < q) (hb : E.b < q) (haf : 0 < af)
    (hA : af * q ≤ 2 * A) (hA0 : 0 < A) {src : Finset (W → ℕ)} {j : W}
    (hsrc : src ⊆ E.marked j) (hj : j ∈ E.core) {L : ℕ} (hW : ∀ X ∈ src, E.Wc X j ≤ L) :
    ∑ r ∈ rlayer E src j 0, rcost E A y af r ≤ (L + 1) * 64 ^ L := by
  have hβ : E.blk j ∈ E.coreBlocks := (E.blk_mem hj).1
  have hS : (src.image fun X => (E.Wc X j, E.pattern X j)).card ≤ (L + 1) * 64 ^ L := by
    calc _ ≤ ((range (L + 1)).biUnion fun w =>
          (((E.marked j).filter fun X => E.Wc X j = w).image fun X => E.pattern X j).image
            fun P => (w, P)).card := by
          apply card_le_card
          intro s hs
          obtain ⟨X, hX, rfl⟩ := mem_image.mp hs
          rw [mem_biUnion]
          refine ⟨E.Wc X j, mem_range.mpr (by have := hW X hX; omega), mem_image.mpr
            ⟨E.pattern X j, mem_image.mpr ⟨X, mem_filter.mpr ⟨hsrc hX, rfl⟩, rfl⟩, rfl⟩⟩
      _ ≤ ∑ w ∈ range (L + 1), ((((E.marked j).filter fun X => E.Wc X j = w).image
            fun X => E.pattern X j).image fun P => (w, P)).card := card_biUnion_le
      _ ≤ ∑ w ∈ range (L + 1), 64 ^ L := by
          refine sum_le_sum fun w hw => ?_
          rw [mem_range] at hw
          calc _ ≤ _ := card_image_le
            _ ≤ 64 ^ w := E.pattern_count hj w
            _ ≤ 64 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = (L + 1) * 64 ^ L := by rw [sum_const, card_range, smul_eq_mul]
  have hmaps : ∀ r ∈ rlayer E src j 0,
      (r.total, r.pattern) ∈ src.image fun X => (E.Wc X j, E.pattern X j) := by
    intro r hr
    obtain ⟨X, hX, rfl⟩ := mem_image.mp hr
    exact mem_image.mpr ⟨X, hX, rfl⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ s ∈ src.image (fun X => (E.Wc X j, E.pattern X j)),
      ∑ r ∈ (rlayer E src j 0).filter (fun r => (r.total, r.pattern) = s),
        rcost E A y af r ≤ 1 := by
    intro s _
    have hsub : (rlayer E src j 0).filter (fun r => (r.total, r.pattern) = s) ⊆
        (supps E (E.blk j)).image
          fun z => (⟨s.1, s.2, [(E.blk j, z)], 0⟩ : Record E.F.N W) := by
      intro r hr
      obtain ⟨hr, hre⟩ := mem_filter.mp hr
      obtain ⟨X, -, rfl⟩ := mem_image.mp hr
      rw [rv_cut_zero] at hre ⊢
      subst hre
      exact mem_image.mpr ⟨E.label X (E.blk j), mem_product.mpr
        ⟨mem_powerset.mpr (filter_subset _ _), mem_powerset.mpr (filter_subset _ _)⟩, rfl⟩
    calc ∑ r ∈ (rlayer E src j 0).filter (fun r => (r.total, r.pattern) = s), rcost E A y af r
        ≤ ∑ r ∈ (supps E (E.blk j)).image
            (fun z => (⟨s.1, s.2, [(E.blk j, z)], 0⟩ : Record E.F.N W)), rcost E A y af r :=
          sum_le_sum_of_subset_of_nonneg hsub fun r _ _ => rv_rcost_nonneg (by omega) haf r
      _ = ∑ z ∈ supps E (E.blk j), psi E A y af (E.blk j) z := by
          rw [sum_image fun z _ z' _ h => by simpa using h]
          refine sum_congr rfl fun z _ => ?_
          simp [rcost, pot]
      _ ≤ 1 := psi_sum hq ha hb haf hA hA0 hβ
  calc _ ≤ ∑ s ∈ src.image (fun X => (E.Wc X j, E.pattern X j)), (1 : ℝ) := sum_le_sum hfib
    _ = ((src.image (fun X => (E.Wc X j, E.pattern X j))).card : ℝ) := by
        rw [sum_const, nsmul_eq_mul, mul_one]
    _ ≤ (L + 1) * 64 ^ L := by exact_mod_cast hS

/-- **Summing over discovered blocks.** If every source has `W ≤ L` and the potential of
its complete record is at most `B`, the normalised record weights of all sources sum to
at most `e^B (L + 1) 64^L`. -/
theorem replay_bound (hq : 8 ≤ q) (ha : E.a < q) (hb : E.b < q) (haf : 0 < af)
    (hA : af * q ≤ 2 * A) (hA0 : 0 < A) {src : Finset (W → ℕ)} {j : W}
    (hsrc : src ⊆ E.marked j) (hj : j ∈ E.core) {L : ℕ} (hW : ∀ X ∈ src, E.Wc X j ≤ L)
    {B : ℝ} (hpot : ∀ X ∈ src, pot E y af (E.fullRecord X j) (E.pattern X j).length ≤ B) :
    ∑ r ∈ src.image (fun X => E.fullRecord X j),
        (r.nodes.map fun nd => psi E A y af nd.1 nd.2).prod ≤
      Real.exp B * ((L + 1) * 64 ^ L) := by
  have htot := (replay (y := y) hq ha hb haf hA hA0 src j hsrc hj).total
    (src.sup fun X => (E.pattern X j).length)
  have hlayer : rlayer E src j (src.sup fun X => (E.pattern X j).length) =
      src.image fun X => E.fullRecord X j := by
    unfold rlayer
    refine image_congr fun X hX => ?_
    exact E.cut_full X j (le_sup (f := fun X => (E.pattern X j).length) hX)
  have h0 := rlayer0_sum (A := A) (y := y) hq ha hb haf hA hA0 hsrc hj hW
  have hmain : ∑ r ∈ src.image (fun X => E.fullRecord X j), rcost E A y af r ≤
      (L + 1) * 64 ^ L := by
    rw [← hlayer]
    exact htot.trans h0
  calc ∑ r ∈ src.image (fun X => E.fullRecord X j),
        (r.nodes.map fun nd => psi E A y af nd.1 nd.2).prod
      ≤ ∑ r ∈ src.image (fun X => E.fullRecord X j), Real.exp B * rcost E A y af r := by
        refine sum_le_sum fun r hr => ?_
        obtain ⟨X, hX, rfl⟩ := mem_image.mp hr
        have hP : 0 ≤ ((E.fullRecord X j).nodes.map fun nd => psi E A y af nd.1 nd.2).prod := by
          refine List.prod_nonneg fun x hx => ?_
          obtain ⟨nd, -, rfl⟩ := List.mem_map.mp hx
          exact psi_nonneg (by omega) haf nd.1 nd.2
        have hpX : pot E y af (E.fullRecord X j) (E.fullRecord X j).steps ≤ B := hpot X hX
        unfold rcost
        calc ((E.fullRecord X j).nodes.map fun nd => psi E A y af nd.1 nd.2).prod
            = ((E.fullRecord X j).nodes.map fun nd => psi E A y af nd.1 nd.2).prod *
                (Real.exp B * Real.exp (-B)) := by
              rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
          _ ≤ ((E.fullRecord X j).nodes.map fun nd => psi E A y af nd.1 nd.2).prod *
                (Real.exp B * Real.exp (-pot E y af (E.fullRecord X j) (E.fullRecord X j).steps)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (neg_le_neg hpX)) (Real.exp_pos _).le) hP
          _ = _ := by ring
    _ = Real.exp B * ∑ r ∈ src.image (fun X => E.fullRecord X j), rcost E A y af r :=
        (mul_sum _ _ _).symm
    _ ≤ Real.exp B * ((L + 1) * 64 ^ L) :=
        mul_le_mul_of_nonneg_left hmain (Real.exp_pos _).le

end Endpoint.External.RouteVisits
