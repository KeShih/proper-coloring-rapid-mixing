import Potts.Rotor.Witness

/-! # Blocks without witnesses are cliques or induced cycles (note 03, §2.2)

Let `G[U]` be connected, without cut vertex, with at least three vertices
and without a witness configuration. Then `G[U]` is complete or it is an
induced cycle.

* (`three_attachments`) A vertex `w ∉ c` adjacent to an induced cycle `c`
  has exactly three neighbours on `c`: from a neighbour `v` the count on
  `c - v` must be `0` or `2`, and a single attachment `v` is excluded by a
  path from `w` back to `c - v` avoiding `v`.
* With a triangle, a maximum clique `Q ⊇` triangle absorbs every vertex
  adjacent to it, hence `Q = U`.
* Without a triangle, an induced cycle exists (a shortest path between
  two neighbours of a vertex, cut at the first return). If it misses a
  vertex, some `w` has three pairwise nonconsecutive attachments, and the
  secondary cycle formed by `w` and one arc gives a witness with count one.
-/

open Finset

set_option linter.unusedSectionVars false

namespace Potts.Rotor

variable {V : Type*} [Fintype V] [DecidableEq V]

section Defs

variable (G : SimpleGraph V)

/-- `G[U]` is complete. -/
def IsCliqueOn (U : Finset V) : Prop := ∀ a ∈ U, ∀ b ∈ U, a ≠ b → G.Adj a b

/-- `G[U]` has no cut vertex. -/
def NoCut (U : Finset V) : Prop := ∀ c ∈ U, ConnIn G (U.erase c)

end Defs

variable {G : SimpleGraph V} [DecidableRel G.Adj] {U : Finset V}

/-! ### Building induced cycles and witnesses -/

/-- A vertex adjacent exactly to the two ends of an induced path closes an induced cycle. -/
theorem indCyc_of_path {u : V} {P : List V} (hP : P.Nodup) (hlen : 2 ≤ P.length) (huP : u ∉ P)
    (hpath : ∀ i l (hi : i < P.length) (hl : l < P.length),
      G.Adj P[i] P[l] ↔ (l = i + 1 ∨ i = l + 1))
    (hu : ∀ i (hi : i < P.length), G.Adj u P[i] ↔ (i = 0 ∨ i + 1 = P.length)) :
    IndCyc G (u :: P) := by
  refine ⟨List.nodup_cons.mpr ⟨huP, hP⟩, by simp; omega, ?_⟩
  intro i l hi hl
  simp only [List.length_cons] at hi hl ⊢
  rcases i with _ | m <;> rcases l with _ | l
  · simp only [List.getElem_cons_zero, SimpleGraph.irrefl, false_iff]
    unfold CycAdj; omega
  · simp only [List.getElem_cons_zero, List.getElem_cons_succ]
    rw [hu l (by omega)]
    unfold CycAdj; omega
  · simp only [List.getElem_cons_zero, List.getElem_cons_succ]
    rw [G.adj_comm, hu m (by omega)]
    unfold CycAdj; omega
  · simp only [List.getElem_cons_succ]
    rw [hpath m l (by omega) (by omega)]
    unfold CycAdj; omega

/-- A triangle is an induced cycle. -/
theorem indCyc_triangle {a b d : V} (hab : G.Adj a b) (hbd : G.Adj b d) (had : G.Adj a d) :
    IndCyc G [a, b, d] := by
  refine ⟨?_, by simp, ?_⟩
  · simp [hab.ne, hbd.ne, had.ne]
  · intro i j hi hj
    simp only [List.length_cons, List.length_nil] at hi hj ⊢
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hi' with rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl <;>
      simp [CycAdj, hab, hbd, had, hab.symm, hbd.symm, had.symm]

/-- A witness configuration from any vertex of an induced cycle. -/
theorem wit_of_cycle {c : List V} (hc : IndCyc G c) (hcU : ∀ u ∈ c, u ∈ U) {v w : V}
    (hv : v ∈ c) (hwc : w ∉ c) {q : List V} (hq : IsWalk G U q v w) (hnd : q.Nodup)
    (havoid : ∀ u ∈ q.tail, u ∉ c)
    (hcnt : ((c.toFinset.erase v).filter (G.Adj w)).card = 1 ∨
      3 ≤ ((c.toFinset.erase v).filter (G.Adj w)).card) : Wit G U := by
  obtain ⟨c', hc', hhead, hmem, -, htail⟩ := hc.exists_rotate hv
  refine ⟨c', q, v, w, hc', hhead, fun u hu => hcU u ((hmem u).mp hu), hq, hnd,
    fun u hu h => havoid u hu ((hmem u).mp h), fun h => hwc ((hmem w).mp h), ?_⟩
  unfold tailCount
  rw [htail]
  exact hcnt

/-- A vertex outside an induced cycle and adjacent to it has three attachments. -/
theorem three_attachments {c : List V} (hc : IndCyc G c) (hcU : ∀ u ∈ c, u ∈ U)
    (hcut : NoCut G U) (hnw : ¬ Wit G U) {w v : V} (hw : w ∈ U) (hwc : w ∉ c) (hv : v ∈ c)
    (hwv : G.Adj w v) : (c.toFinset.filter (G.Adj w)).card = 3 := by
  classical
  set A := c.toFinset.filter (G.Adj w) with hA
  have hvA : v ∈ A := mem_filter.mpr ⟨List.mem_toFinset.mpr hv, hwv⟩
  have hvw : v ≠ w := fun h => hwc (h ▸ hv)
  -- from each attachment, the count on the rest of the cycle is `0` or `2`
  have key : ∀ v' ∈ A, (A.erase v').card ≠ 1 ∧ (A.erase v').card < 3 := by
    intro v' hv'
    obtain ⟨hv'c, hwv'⟩ := mem_filter.mp hv'
    have hv'c' := List.mem_toFinset.mp hv'c
    have hq : IsWalk G U [v', w] v' w := (IsWalk.single hw).cons hwv'.symm (hcU v' hv'c')
    have hnd : [v', w].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        and_true, not_false_eq_true]
      exact fun h => hwc (h ▸ hv'c')
    have heq : (c.toFinset.erase v').filter (G.Adj w) = A.erase v' := by
      rw [hA, filter_erase]
    by_contra hcon
    rw [not_and_or, not_not, not_lt] at hcon
    exact hnw (wit_of_cycle hc hcU hv'c' hwc hq hnd (by simp [hwc]) (heq ▸ hcon))
  obtain ⟨k1, k2⟩ := key v hvA
  rw [card_erase_of_mem hvA] at k1 k2
  have hpos : 0 < A.card := card_pos.mpr ⟨v, hvA⟩
  by_contra h3
  have hA1 : A.card = 1 := by omega
  have hAv : A = {v} := by
    obtain ⟨a, ha⟩ := card_eq_one.mp hA1
    rw [ha] at hvA ⊢
    rw [mem_singleton.mp hvA]
  -- a vertex of `c` other than `v`
  have h3c := hc.three
  obtain ⟨v2, hv2c, hv2v⟩ : ∃ v2 ∈ c, v2 ≠ v := by
    by_cases h0 : c[0] = v
    · refine ⟨c[1], List.getElem_mem _, fun h => ?_⟩
      have := (hc.nodup.getElem_inj_iff).mp (h.trans h0.symm)
      omega
    · exact ⟨c[0], List.getElem_mem _, h0⟩
  have hvU := hcU v hv
  obtain ⟨p, hp⟩ := hcut v hvU w (mem_erase.mpr ⟨hvw.symm, hw⟩) v2
    (mem_erase.mpr ⟨hv2v, hcU v2 hv2c⟩)
  obtain ⟨q, t, hq, ht, hdl, -⟩ := hp.first_hit (T := c.toFinset) (List.mem_toFinset.mpr hv2c)
  have htc := List.mem_toFinset.mp ht
  have htv : t ≠ v := (mem_erase.mp hq.end_mem_set).1
  set S := insert t ((U.erase v).filter (· ∉ c)) with hS
  have hqlast : q.getLast hq.ne_nil = t := by
    have := hq.2.1
    rw [List.getLast?_eq_some_getLast hq.ne_nil] at this
    exact Option.some.inj this
  have hqS : IsWalk G S q.reverse t w := by
    refine ⟨hq.reverse.1, hq.reverse.2.1, hq.reverse.2.2.1, fun u hu => ?_⟩
    rw [List.mem_reverse] at hu
    rw [← List.dropLast_append_getLast hq.ne_nil, List.mem_append, List.mem_singleton] at hu
    rcases hu with hu | hu
    · refine mem_insert_of_mem (mem_filter.mpr ⟨?_, ?_⟩)
      · exact hq.2.2.2 u (List.mem_of_mem_dropLast hu)
      · intro huc; exact hdl u hu (List.mem_toFinset.mpr huc)
    · rw [hu, hqlast]; exact mem_insert_self _ _
  obtain ⟨q', hq', hnd', -⟩ := exists_shortest hqS
  have hSU : S ⊆ U := by
    intro u hu
    rcases mem_insert.mp hu with rfl | hu
    · exact hcU _ htc
    · exact (mem_erase.mp (mem_filter.mp hu).1).2
  apply hnw
  refine wit_of_cycle hc hcU htc hwc (hq'.mono hSU) hnd' ?_ ?_
  · intro u hu huc
    obtain ⟨t', rest, hq'eq⟩ := List.exists_cons_of_ne_nil hq'.ne_nil
    have ht' : t' = t := by have := hq'.1; rw [hq'eq] at this; simpa using this
    rw [hq'eq, List.tail_cons] at hu
    have hut : u ≠ t := by
      rintro rfl
      rw [hq'eq, ht'] at hnd'
      exact (List.nodup_cons.mp hnd').1 hu
    have huS := hq'.2.2.2 u (by rw [hq'eq]; exact List.mem_cons_of_mem _ hu)
    rcases mem_insert.mp huS with h | h
    · exact hut h
    · exact (mem_filter.mp h).2 huc
  · left
    have heq : (c.toFinset.erase t).filter (G.Adj w) = A.erase t := by rw [hA, filter_erase]
    rw [heq, erase_eq_of_notMem (by rw [hAv]; simpa using htv), hA1]

/-- With a triangle, a block without witness is complete. -/
theorem clique_of_triangle (hconn : ConnIn G U) (hcut : NoCut G U) (hnw : ¬ Wit G U)
    {a b d : V} (ha : a ∈ U) (hb : b ∈ U) (hd : d ∈ U) (hab : G.Adj a b) (hbd : G.Adj b d)
    (had : G.Adj a d) : IsCliqueOn G U := by
  classical
  -- a vertex adjacent to a triangle of `U` is complete to it
  have tri : ∀ x y z, x ∈ U → y ∈ U → z ∈ U → G.Adj x y → G.Adj y z → G.Adj x z →
      ∀ t ∈ U, t ≠ x → t ≠ y → t ≠ z → G.Adj t x → G.Adj t y := by
    intro x y z hx hy hz hxy hyz hxz t ht htx hty htz htx'
    have hc := indCyc_triangle hxy hyz hxz
    have hcU : ∀ u ∈ [x, y, z], u ∈ U := by
      intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl <;> assumption
    have htc : t ∉ [x, y, z] := by simp [htx, hty, htz]
    have h3 := three_attachments hc hcU hcut hnw ht htc (by simp) htx'
    have hcard : ([x, y, z].toFinset).card = 3 := by
      rw [List.toFinset_card_of_nodup hc.nodup]; rfl
    have heq : [x, y, z].toFinset.filter (G.Adj t) = [x, y, z].toFinset :=
      eq_of_subset_of_card_le (filter_subset _ _) (by rw [hcard, h3])
    have hy' : y ∈ [x, y, z].toFinset.filter (G.Adj t) := by rw [heq]; simp
    exact (mem_filter.mp hy').2
  -- a maximum clique of `U`
  set cl := U.powerset.filter (fun Q => IsCliqueOn G Q) with hcl
  have hmemcl : ∀ Q, Q ∈ cl ↔ Q ⊆ U ∧ IsCliqueOn G Q := by
    intro Q; rw [hcl, mem_filter, mem_powerset]
  have hT : ({a, b, d} : Finset V) ∈ cl := by
    refine (hmemcl _).mpr ⟨?_, ?_⟩
    · intro u hu
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> assumption
    · intro x hx y hy hxy
      simp only [mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        first | exact absurd rfl hxy | assumption | exact hab.symm | exact hbd.symm |
          exact had.symm
  have hTcard : ({a, b, d} : Finset V).card = 3 := by
    rw [card_insert_of_notMem (by simp [hab.ne, had.ne]),
      card_insert_of_notMem (by simp [hbd.ne]), card_singleton]
  obtain ⟨Q, hQ, hmax⟩ := exists_max_image cl card ⟨_, hT⟩
  obtain ⟨hQU, hQc⟩ := (hmemcl Q).mp hQ
  have hQ3 : 3 ≤ Q.card := hTcard ▸ hmax _ hT
  -- no vertex outside `Q` is adjacent to `Q`
  have hout : ∀ z ∈ U, z ∉ Q → ∀ q ∈ Q, ¬ G.Adj z q := by
    intro z hz hzQ q hq hzq
    have hall : ∀ q' ∈ Q, G.Adj z q' := by
      intro q' hq'
      by_cases hqq : q' = q
      · exact hqq ▸ hzq
      obtain ⟨q'', hq''⟩ : ((Q.erase q).erase q').Nonempty := card_pos.mp (by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hqq, hq'⟩), card_erase_of_mem hq]; omega)
      obtain ⟨hq''q', hq''q, hq''Q⟩ : q'' ≠ q' ∧ q'' ≠ q ∧ q'' ∈ Q := by
        simp only [mem_erase] at hq''; tauto
      have hzne : ∀ y ∈ Q, z ≠ y := fun y hy h => hzQ (h ▸ hy)
      exact tri q q' q'' (hQU hq) (hQU hq') (hQU hq''Q) (hQc q hq q' hq' (Ne.symm hqq))
        (hQc q' hq' q'' hq''Q (Ne.symm hq''q')) (hQc q hq q'' hq''Q (Ne.symm hq''q)) z hz
        (hzne q hq) (hzne q' hq') (hzne q'' hq''Q) hzq
    have hcl' : insert z Q ∈ cl := by
      refine (hmemcl _).mpr ⟨insert_subset hz hQU, ?_⟩
      intro x hx y hy hxy
      rcases mem_insert.mp hx with hx' | hx' <;> rcases mem_insert.mp hy with hy' | hy'
      · exact absurd (hx'.trans hy'.symm) hxy
      · rw [hx']; exact hall y hy'
      · rw [hy']; exact (hall x hx').symm
      · exact hQc x hx' y hy' hxy
    have := hmax _ hcl'
    rw [card_insert_of_notMem hzQ] at this
    omega
  have hUQ : ∀ u ∈ U, u ∈ Q := by
    intro u hu
    by_contra huQ
    obtain ⟨q0, hq0⟩ : Q.Nonempty := card_pos.mp (by omega)
    obtain ⟨p, hp⟩ := hconn q0 (hQU hq0) u hu
    obtain ⟨s, t, hs, ht, hst, -, htp⟩ := hp.first_exit hq0 huQ
    exact hout t (hp.2.2.2 t htp) ht s hs hst.symm
  intro x hx y hy hxy
  exact hQc x (hUQ x hx) y (hUQ y hy) hxy

/-- A triangle-free block with at least three vertices contains an induced cycle. -/
theorem exists_indCyc (hconn : ConnIn G U) (hcut : NoCut G U) (h3 : 3 ≤ U.card)
    (htf : ∀ a ∈ U, ∀ b ∈ U, ∀ d ∈ U, G.Adj a b → G.Adj b d → ¬ G.Adj a d) :
    ∃ c, IndCyc G c ∧ ∀ u ∈ c, u ∈ U := by
  classical
  obtain ⟨u, hu⟩ : U.Nonempty := card_pos.mp (by omega)
  obtain ⟨t, ht⟩ : (U.erase u).Nonempty := card_pos.mp (by rw [card_erase_of_mem hu]; omega)
  obtain ⟨htu, htU⟩ := mem_erase.mp ht
  obtain ⟨a, ha, hua⟩ := hconn.exists_adj hu htU (Ne.symm htu)
  have hau : a ≠ u := hua.ne.symm
  -- a second neighbour of `u`
  obtain ⟨b, hb, hub, hba⟩ : ∃ b ∈ U, G.Adj u b ∧ b ≠ a := by
    by_contra hno
    push Not at hno
    obtain ⟨t', ht'⟩ : ((U.erase u).erase a).Nonempty := card_pos.mp (by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hau, ha⟩), card_erase_of_mem hu]; omega)
    simp only [mem_erase] at ht'
    obtain ⟨ht'a, ht'u, ht'U⟩ := ht'
    obtain ⟨d, hd, hud⟩ := (hcut a ha).exists_adj (mem_erase.mpr ⟨Ne.symm hau, hu⟩)
      (mem_erase.mpr ⟨ht'a, ht'U⟩) (Ne.symm ht'u)
    exact (mem_erase.mp hd).1 (hno d (mem_erase.mp hd).2 hud)
  have hab : ¬ G.Adj a b := htf a ha u hu b hb hua.symm hub
  obtain ⟨p, hp⟩ := hcut u hu a (mem_erase.mpr ⟨hau, ha⟩) b (mem_erase.mpr ⟨hub.ne.symm, hb⟩)
  obtain ⟨q, hq, hnd, hind⟩ := exists_shortest hp
  have hq0 : q[0]'hq.length_pos = a := hq.getElem_zero
  have hqlast := hq.getElem_last
  have hqU : ∀ x ∈ q, x ∈ U.erase u := hq.2.2.2
  have hlen : 2 ≤ q.length := by
    by_contra h
    have hl1 : q.length = 1 := by have := hq.length_pos; omega
    have e : q[q.length - 1]'(by omega) = q[0]'(by omega) := by simp [hl1]
    exact hba (hqlast.symm.trans (e.trans hq0))
  have hex : ∃ j, 1 ≤ j ∧ ∃ hj : j < q.length, G.Adj u q[j] :=
    ⟨q.length - 1, by omega, by omega, by rw [hqlast]; exact hub⟩
  obtain ⟨j, ⟨hj1, hjl, hjadj⟩, hjmin⟩ : ∃ j, (1 ≤ j ∧ ∃ hj : j < q.length, G.Adj u q[j]) ∧
      ∀ m < j, ¬ (1 ≤ m ∧ ∃ hm : m < q.length, G.Adj u q[m]) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have hj2 : 2 ≤ j := by
    by_contra h
    have hj1' : j = 1 := by omega
    subst hj1'
    have h01 : G.Adj (q[0]'(by omega)) (q[1]'hjl) := hq.adj 0 hjl
    rw [hq0] at h01
    have hq1U := (mem_erase.mp (hqU _ (List.getElem_mem hjl))).2
    exact htf a ha u hu _ hq1U hua.symm hjadj h01
  have hPlen : (q.take (j + 1)).length = j + 1 := by simp; omega
  refine ⟨u :: q.take (j + 1), indCyc_of_path ?_ (by rw [hPlen]; omega) ?_ ?_ ?_, ?_⟩
  · exact hnd.sublist (List.take_sublist _ _)
  · intro h
    exact (mem_erase.mp (hqU u (List.mem_of_mem_take h))).1 rfl
  · intro i l hi hl
    have hi' : i < q.length := by simp at hi; omega
    have hl' : l < q.length := by simp at hl; omega
    simp only [List.getElem_take]
    constructor
    · intro h
      by_contra hn
      push Not at hn
      rcases lt_trichotomy i l with hil | rfl | hil
      · exact hind i l hi' hl' (by omega) h
      · exact G.loopless.irrefl _ h
      · exact hind l i hl' hi' (by omega) h.symm
    · rintro (rfl | rfl)
      · exact hq.adj i hl'
      · exact (hq.adj l hi').symm
  · intro i hi
    have hi' : i < q.length := by simp at hi; omega
    simp only [List.getElem_take, hPlen]
    constructor
    · intro h
      by_contra hn
      push Not at hn
      exact hjmin i (by omega) ⟨by omega, hi', h⟩
    · rintro (rfl | h)
      · rw [hq0]; exact hua
      · have : i = j := by omega
        subst this; exact hjadj
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hu
    · exact (mem_erase.mp (hqU x (List.mem_of_mem_take hx))).2

/-- In a triangle-free block without witness, an induced cycle covers the block. -/
theorem cycle_covers (hconn : ConnIn G U) (hcut : NoCut G U) (hnw : ¬ Wit G U)
    (htf : ∀ a ∈ U, ∀ b ∈ U, ∀ d ∈ U, G.Adj a b → G.Adj b d → ¬ G.Adj a d)
    {c : List V} (hc : IndCyc G c) (hcU : ∀ u ∈ c, u ∈ U) : ∀ u, u ∈ U ↔ u ∈ c := by
  classical
  intro u
  refine ⟨fun hu => ?_, hcU u⟩
  by_contra huc
  have h3 := hc.three
  have hc0 : c[0] ∈ c := List.getElem_mem (by omega)
  obtain ⟨p, hp⟩ := hconn _ (hcU _ hc0) u hu
  obtain ⟨x, w, hx, hw, hxw, -, hwp⟩ :=
    hp.first_exit (T := c.toFinset) (List.mem_toFinset.mpr hc0) (by simpa using huc)
  have hwU := hp.2.2.2 w hwp
  have hwc : w ∉ c := by simpa using hw
  have hxc : x ∈ c := by simpa using hx
  have hA := three_attachments hc hcU hcut hnw hwU hwc hxc hxw.symm
  obtain ⟨c1, hc1, hhead, hmem, -, -⟩ := hc.exists_rotate hxc
  have hc1U : ∀ u ∈ c1, u ∈ U := fun u h => hcU u ((hmem u).mp h)
  have hwc1 : w ∉ c1 := fun h => hwc ((hmem w).mp h)
  have hb3 := hc1.three
  have hx0 : c1[0] = x := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hhead
    exact Option.some.inj hhead
  set A := c1.toFinset.filter (G.Adj w) with hAdef
  have hA3 : A.card = 3 := by
    have : c1.toFinset = c.toFinset := by ext; simp [hmem]
    rw [hAdef, this]; exact hA
  have hxA : x ∈ A := mem_filter.mpr ⟨List.mem_toFinset.mpr ((hmem x).mpr hxc), hxw.symm⟩
  obtain ⟨y1, y2, hy12, hAe⟩ :=
    card_eq_two.mp (show (A.erase x).card = 2 by rw [card_erase_of_mem hxA, hA3])
  have hy1 : y1 ∈ A.erase x := by rw [hAe]; simp
  have hy2 : y2 ∈ A.erase x := by rw [hAe]; simp
  have pos : ∀ y ∈ A.erase x, ∃ p, ∃ hp : p < c1.length, 1 ≤ p ∧ c1[p] = y ∧ G.Adj w c1[p] := by
    intro y hy
    obtain ⟨hyx, hyA⟩ := mem_erase.mp hy
    obtain ⟨hyc, hwy⟩ := mem_filter.mp hyA
    obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hyc)
    refine ⟨p, hp, ?_, rfl, hwy⟩
    by_contra h0
    have : p = 0 := by omega
    subst this
    exact hyx hx0
  obtain ⟨p1, hp1, hp1', rfl, hw1⟩ := pos y1 hy1
  obtain ⟨p2, hp2, hp2', rfl, hw2⟩ := pos y2 hy2
  have hp12 : p1 ≠ p2 := fun h => hy12 (by subst h; rfl)
  have honly : ∀ p (hp : p < c1.length), G.Adj w c1[p] → p = 0 ∨ p = p1 ∨ p = p2 := by
    intro p hp hwp
    have hpA : c1[p] ∈ A := mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem _), hwp⟩
    by_cases hpx : c1[p] = x
    · left; rw [← hx0] at hpx; exact (hc1.nodup.getElem_inj_iff).mp hpx
    · have : c1[p] ∈ A.erase x := mem_erase.mpr ⟨hpx, hpA⟩
      rw [hAe] at this
      simp only [mem_insert, mem_singleton] at this
      rcases this with h | h
      · right; left; exact (hc1.nodup.getElem_inj_iff).mp h
      · right; right; exact (hc1.nodup.getElem_inj_iff).mp h
  have hw0 : G.Adj w (c1[0]'(by omega)) := by rw [hx0]; exact hxw.symm
  have memU : ∀ m (hm : m < c1.length), c1[m] ∈ U := fun m hm => hc1U _ (List.getElem_mem _)
  -- the secondary cycle through `w` and the arc from `c1[0]` to `c1[i]`
  have main : ∀ i j (hi : i < c1.length) (hj : j < c1.length), 1 ≤ i → i < j →
      G.Adj w c1[i] → G.Adj w c1[j] →
      (∀ p (hp : p < c1.length), G.Adj w c1[p] → p = 0 ∨ p = i ∨ p = j) → False := by
    intro i j hi hj hi1 hij hwi hwj hon
    have cyc := hc1.adj
    have hi2 : 2 ≤ i := by
      by_contra h
      have : i = 1 := by omega
      subst this
      exact htf w hwU _ (memU 0 (by omega)) _ (memU 1 hi) hw0
        ((cyc 0 1 (by omega) hi).mpr (by unfold CycAdj; omega)) hwi
    have hij2 : i + 2 ≤ j := by
      by_contra h
      have : j = i + 1 := by omega
      subst this
      exact htf w hwU _ (memU i hi) _ (memU _ hj) hwi
        ((cyc i (i + 1) hi hj).mpr (by unfold CycAdj; omega)) hwj
    have hjb : j + 2 ≤ c1.length := by
      by_contra h
      have : j = c1.length - 1 := by omega
      subst this
      exact htf w hwU _ (memU _ hj) _ (memU 0 (by omega)) hwj
        ((cyc _ 0 hj (by omega)).mpr (by unfold CycAdj; omega)) hw0
    have hPlen : (c1.take (i + 1)).length = i + 1 := by simp; omega
    have hC' : IndCyc G (w :: c1.take (i + 1)) := by
      refine indCyc_of_path (hc1.nodup.sublist (List.take_sublist _ _)) (by rw [hPlen]; omega)
        (fun h => hwc1 (List.mem_of_mem_take h)) ?_ ?_
      · intro m l hm hl
        have hm' : m < c1.length := by simp at hm; omega
        have hl' : l < c1.length := by simp at hl; omega
        simp only [List.getElem_take]
        rw [cyc m l hm' hl']
        simp at hm hl
        unfold CycAdj; omega
      · intro m hm
        have hm' : m < c1.length := by simp at hm; omega
        simp only [List.getElem_take, hPlen]
        constructor
        · intro h
          simp at hm
          rcases hon m hm' h with h' | h' | h' <;> omega
        · rintro (rfl | h)
          · exact hw0
          · have : m = i := by omega
            subst this; exact hwi
    have hC'U : ∀ u ∈ w :: c1.take (i + 1), u ∈ U := by
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact hwU
      · exact hc1U u (List.mem_of_mem_take hu)
    have hnotC : ∀ p (hp : p < c1.length), i < p → c1[p] ∉ w :: c1.take (i + 1) := by
      intro p hp hip hmem'
      rcases List.mem_cons.mp hmem' with h | h
      · exact hwc1 (h ▸ List.getElem_mem _)
      · obtain ⟨m, hm, hme⟩ := List.mem_iff_getElem.mp h
        rw [List.getElem_take] at hme
        have := (hc1.nodup.getElem_inj_iff).mp hme
        simp at hm; omega
    have hRmem : ∀ u ∈ (c1.drop j).reverse, ∃ p, ∃ hp : p < c1.length, j ≤ p ∧ c1[p] = u := by
      intro u hu
      rw [List.mem_reverse] at hu
      obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hu
      exact ⟨j + m, by simp at hm; omega, by omega, List.getElem_drop.symm⟩
    have hRne : (c1.drop j).reverse ≠ [] := by simp; omega
    obtain ⟨e, R', hR'⟩ := List.exists_cons_of_ne_nil hRne
    have hq : IsWalk G U (c1[0] :: (c1.drop j).reverse) c1[0] c1[j] := by
      refine ⟨rfl, ?_, ?_, ?_⟩
      · rw [hR', List.getLast?_cons_cons, ← hR', List.getLast?_reverse, List.head?_drop,
          List.getElem?_eq_getElem hj]
      · refine List.IsChain.cons ?_ ?_
        · rw [List.isChain_reverse]
          exact (hc1.chain_adj.drop j).imp (fun _ _ h => h.symm)
        · intro y hy
          rw [List.head?_reverse, List.getLast?_drop, if_neg (by omega),
            List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hy
          obtain rfl := Option.mem_some_iff.mp hy
          exact (cyc 0 (c1.length - 1) (by omega) (by omega)).mpr (by unfold CycAdj; omega)
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact memU 0 (by omega)
        · obtain ⟨p, hp, -, rfl⟩ := hRmem u hu
          exact memU p hp
    have hnd : (c1[0] :: (c1.drop j).reverse).Nodup := by
      refine List.nodup_cons.mpr ⟨fun h => ?_,
        List.nodup_reverse.mpr (hc1.nodup.sublist (List.drop_sublist _ _))⟩
      obtain ⟨p, hp, hjp, hpe⟩ := hRmem _ h
      have := (hc1.nodup.getElem_inj_iff).mp hpe
      omega
    have hcount : (((w :: c1.take (i + 1)).toFinset.erase c1[0]).filter (G.Adj c1[j])) =
        {w} := by
      ext u
      simp only [mem_filter, mem_erase, List.mem_toFinset, mem_singleton]
      constructor
      · rintro ⟨⟨hu0, hu⟩, hadj⟩
        rcases List.mem_cons.mp hu with rfl | hu
        · rfl
        · exfalso
          obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hu
          rw [List.getElem_take] at hadj hu0
          have hm' : m < c1.length := by simp at hm; omega
          have hm0 : m ≠ 0 := fun h => hu0 (by subst h; rfl)
          rw [cyc j m hj hm'] at hadj
          simp at hm
          unfold CycAdj at hadj; omega
      · rintro rfl
        refine ⟨⟨fun h => hwc1 (h ▸ List.getElem_mem _), List.mem_cons_self ..⟩, hwj.symm⟩
    have hv0 : c1[0] ∈ w :: c1.take (i + 1) :=
      List.mem_cons_of_mem _ (List.mem_iff_getElem.mpr ⟨0, by rw [hPlen]; omega,
        by rw [List.getElem_take]⟩)
    refine hnw (wit_of_cycle hC' hC'U hv0 (hnotC j hj (by omega)) hq hnd ?_
      (Or.inl (by rw [hcount, card_singleton])))
    intro u hu
    obtain ⟨p, hp, hjp, rfl⟩ := hRmem u hu
    exact hnotC p hp (by omega)
  rcases lt_or_gt_of_ne hp12 with h | h
  · exact main p1 p2 hp1 hp2 hp1' h hw1 hw2 honly
  · exact main p2 p1 hp2 hp1 hp2' h hw2 hw1
      (fun p hp hwp => (honly p hp hwp).imp_right Or.symm)

/-- **Block structure.** A connected `G[U]` without cut vertex, with at least
three vertices and without a witness configuration, is complete or an
induced cycle. -/
theorem block_structure (hconn : ConnIn G U) (hcut : NoCut G U) (h3 : 3 ≤ U.card)
    (hnw : ¬ Wit G U) : IsCliqueOn G U ∨ ∃ c, IndCyc G c ∧ ∀ u, u ∈ U ↔ u ∈ c := by
  by_cases htf : ∀ a ∈ U, ∀ b ∈ U, ∀ d ∈ U, G.Adj a b → G.Adj b d → ¬ G.Adj a d
  · right
    obtain ⟨c, hc, hcU⟩ := exists_indCyc hconn hcut h3 htf
    exact ⟨c, hc, cycle_covers hconn hcut hnw htf hc hcU⟩
  · left
    push Not at htf
    obtain ⟨a, ha, b, hb, d, hd, hab, hbd, had⟩ := htf
    exact clique_of_triangle hconn hcut hnw ha hb hd hab hbd had

end Potts.Rotor
