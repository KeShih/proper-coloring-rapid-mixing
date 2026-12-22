import Endpoint.External.IslandPath

/-! # What a state on the marker path remembers

At every lexicographic time `(M, s)` the active rounds form an initial
segment of length `active ℓ M s`. The changed sites carry `a`, `b` or an
active marker; off `T` only the active holders differ from `x`, and they
sit at their temporary names; active rounds other than the last are
completely parked; and the outside neighbours of `T` avoid `a`, `b` and
all active markers.
-/

open Finset ColoringFiveQuarters Endpoint.Pinning

namespace Endpoint.External

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Timing of the events -/

private theorem facts_active_le (ℓ M s : ℕ) : active ℓ M s ≤ ℓ := by
  unfold active; split_ifs <;> omega

/-- Round `j` is active iff its first event has happened and its last has not. -/
private theorem facts_active_iff {ℓ M s m j : ℕ} (hj : j < ℓ) (hs : s ≤ m)
    (hM : M ≤ 2 * ℓ + 1) :
    j < active ℓ M s ↔ Before (j, 0) M s ∧ ¬ Before (2 * ℓ - j, m) M s := by
  unfold active Before
  simp only
  constructor
  · intro h; split_ifs at h <;> omega
  · intro h; split_ifs <;> omega

/-- Active rounds other than the last have all their group events done. -/
private theorem facts_parked_time {ℓ M s m j k : ℕ} (hj : j + 1 < active ℓ M s) (hk : k < m)
    (hM : M ≤ 2 * ℓ + 1) :
    Before (j, k + 1) M s ∧ ¬ Before (2 * ℓ - j, m - 1 - k) M s := by
  unfold active at hj
  unfold Before
  simp only
  split_ifs at hj <;> omega

/-- A group site parked at its marker belongs to an active round. -/
private theorem facts_active_of_parked {ℓ M s m j k : ℕ} (hj : j < ℓ) (hk : k < m)
    (hM : M ≤ 2 * ℓ + 1) (h1 : Before (j, k + 1) M s)
    (h2 : ¬ Before (2 * ℓ - j, m - 1 - k) M s) : j < active ℓ M s := by
  unfold active
  unfold Before at h1 h2
  simp only at h1 h2
  split_ifs <;> omega

omit [DecidableEq V] in
private theorem facts_slot_lt (v : V) : slot v < Fintype.card V :=
  (Fintype.equivFin V v).isLt

/-! ### Indices of groups and holders -/

omit [Fintype V] [DecidableEq V] in
private theorem facts_getD_eq {R : List (Round V)} {j : ℕ} (hj : j < R.length) :
    R.getD j default = R[j] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  rfl

omit [Fintype V] [DecidableEq V] in
private theorem facts_getD_mem {R : List (Round V)} {j : ℕ} (hj : j < R.length) :
    R.getD j default ∈ R := by
  rw [facts_getD_eq hj]
  exact List.getElem_mem hj

omit [Fintype V] in
private theorem facts_gidx_mem {R : List (Round V)} {v : V} (h : gidx R v < R.length) :
    v ∈ (R.getD (gidx R v) default).grp := by
  unfold gidx at h ⊢
  rw [facts_getD_eq h]
  simpa using List.findIdx_getElem (w := h)

omit [Fintype V] in
private theorem facts_hidx_hold {R : List (Round V)} {v : V} (h : hidx R v < R.length) :
    (R.getD (hidx R v) default).hold = some v := by
  unfold hidx at h ⊢
  rw [facts_getD_eq h]
  simpa using List.findIdx_getElem (w := h)

omit [Fintype V] in
private theorem facts_gidx_eq {R : List (Round V)}
    (hdisj : ∀ i j, i < R.length → j < R.length → i ≠ j →
      Disjoint (R.getD i default).grp (R.getD j default).grp)
    {j : ℕ} (hj : j < R.length) {v : V} (hv : v ∈ (R.getD j default).grp) : gidx R v = j := by
  unfold gidx
  rw [List.findIdx_eq hj]
  have hv' := hv
  rw [facts_getD_eq hj] at hv'
  refine ⟨by simpa using hv', fun i hi => ?_⟩
  have hd := hdisj i j (by omega) hj (by omega)
  rw [facts_getD_eq (by omega), facts_getD_eq hj] at hd
  simp only [decide_eq_false_iff_not]
  exact Finset.disjoint_right.mp hd hv'

variable {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset ℕ} {q : ℕ}
variable [Nonempty V] {e : (V → ℕ) × (V → ℕ)} {R : List (Round V)}


/-! ### Facts about one inversion and its rounds -/

omit [Nonempty V] in
/-- Membership in `Inv`, unfolded (proved here so that this file does not
depend on `mem_Inv`). -/
private theorem facts_mem_Inv (he : e ∈ Inv G L) :
    (e.1 ∈ Ω G L ∧ e.2 ∈ Ω G L) ∧ TreeFlip G univ e.1 e.2 := by
  classical
  unfold Inv at he
  simp only [mem_filter, mem_product] at he
  exact he

private theorem facts_root_mem (he : e ∈ Inv G L) : root e ∈ changed univ e.1 e.2 := by
  obtain ⟨⟨v, hv⟩⟩ := (facts_mem_Inv he).2.1.connected.nonempty
  exact Classical.epsilon_spec ⟨v, hv⟩

private theorem facts_a_ne_b (he : e ∈ Inv G L) : nameA e ≠ nameB e :=
  (mem_filter.mp (facts_root_mem he)).2

private theorem facts_on_T (he : e ∈ Inv G L) {v : V} (hv : v ∈ changed univ e.1 e.2) :
    e.1 v = nameA e ∨ e.1 v = nameB e := by
  rcases (facts_mem_Inv he).2.2 _ (facts_root_mem he) v hv with ⟨h, -⟩ | ⟨h, -⟩
  · exact Or.inl h
  · exact Or.inr h

/-- A neighbour of `T` outside `T` avoids both names (as `inv_outside`). -/
private theorem facts_outside (he : e ∈ Inv G L) {v w : V} (hv : v ∈ changed univ e.1 e.2)
    (hw : w ∉ changed univ e.1 e.2) (hvw : G.Adj v w) :
    e.1 w ≠ nameA e ∧ e.1 w ≠ nameB e := by
  have hxw : e.1 w = e.2 w := by
    by_contra h
    exact hw (mem_filter.mpr ⟨mem_univ _, h⟩)
  have hp := (facts_mem_Inv he).1
  have h1 : e.1 v ≠ e.1 w := ((mem_Ω_iff G L e.1).mp hp.1).2 v w hvw
  have h2 : e.2 v ≠ e.2 w := ((mem_Ω_iff G L e.2).mp hp.2).2 v w hvw
  rcases (facts_mem_Inv he).2.2 _ (facts_root_mem he) v hv with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact ⟨fun h => h1 (e1.trans h.symm), fun h => h2 (e2.trans (h.symm.trans hxw))⟩
  · exact ⟨fun h => h2 (e2.trans (h.symm.trans hxw)), fun h => h1 (e1.trans h.symm)⟩

omit [Nonempty V] in
private theorem facts_c_inj {x : V → ℕ} {a b : ℕ} {A : Finset V}
    (hR : GoodRounds G L q x a b A R) {i j : ℕ} (hi : i < R.length) (hj : j < R.length)
    (h : (R.getD i default).c = (R.getD j default).c) : i = j := by
  have hn := hR.nodup
  rw [facts_getD_eq hi, facts_getD_eq hj] at h
  have hi' : i < (R.map Round.c).length := by simpa using hi
  have hj' : j < (R.map Round.c).length := by simpa using hj
  exact (hn.getElem_inj_iff (hi := hi') (hj := hj')).mp (by simpa using h)

omit [Nonempty V] in
private theorem facts_hidx_eq {x : V → ℕ} {a b : ℕ} {A : Finset V}
    (hR : GoodRounds G L q x a b A R) {j : ℕ} (hj : j < R.length) {u : V}
    (hu : (R.getD j default).hold = some u) : hidx R u = j := by
  unfold hidx
  rw [List.findIdx_eq hj]
  have hu' := hu
  rw [facts_getD_eq hj] at hu'
  refine ⟨by simpa using hu', fun i hi => ?_⟩
  simp only [decide_eq_false_iff_not]
  intro hiu
  have hil : i < R.length := by omega
  rw [← facts_getD_eq hil] at hiu
  have h1 := (hR.hold_some _ (facts_getD_mem hil) u hiu).1
  have h2 := (hR.hold_some _ (facts_getD_mem hj) u hu).1
  have := facts_c_inj hR hil hj (h1.symm.trans h2)
  omega

/-- Off `T` the state follows the holder schedule. -/
private theorem facts_St_off
    (hR : GoodRounds G L q e.1 (nameA e) (nameB e) (clsA e) R) {M s : ℕ} {v : V}
    (hv : v ∉ changed univ e.1 e.2) :
    St e.1 (nameA e) (nameB e) (clsB e) R M s v =
      if hidx R v < R.length then
        (if Before (2 * R.length - hidx R v, Fintype.card V) M s then e.1 v
         else if Before (hidx R v, 0) M s then (R.getD (hidx R v) default).z else e.1 v)
      else e.1 v := by
  have hB : v ∉ clsB e := fun h => hv (mem_filter.mp h).1
  have hg : ¬ gidx R v < R.length := by
    intro hg
    exact hv (mem_filter.mp (hR.sub _ (facts_getD_mem hg) (facts_gidx_mem hg))).1
  unfold St
  rw [if_neg hB, if_neg hg]

section Facts

variable (hD : IslandDense G L q) (he : e ∈ Inv G L)
  (hR : GoodRounds G L q e.1 (nameA e) (nameB e) (clsA e) R)
  {M s : ℕ} (hM : M ≤ 2 * R.length + 1) (hs : s ≤ Fintype.card V)
include hD he hR hM hs

set_option linter.unusedSectionVars false in
/-- Changed sites carry `a`, `b` or an active marker. -/
theorem St_on_T {v : V} (hv : v ∈ changed univ e.1 e.2) :
    St e.1 (nameA e) (nameB e) (clsB e) R M s v = nameA e ∨
      St e.1 (nameA e) (nameB e) (clsB e) R M s v = nameB e ∨
      ∃ j < active R.length M s,
        St e.1 (nameA e) (nameB e) (clsB e) R M s v = (R.getD j default).c := by
  unfold St
  by_cases hB : v ∈ clsB e
  · rw [if_pos hB]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · rw [if_neg hB]
    have hva : e.1 v = nameA e := by
      rcases facts_on_T he hv with h | h
      · exact h
      · exact absurd (mem_filter.mpr ⟨hv, h⟩) hB
    obtain ⟨r, hrR, hvr⟩ := hR.cover v (mem_filter.mpr ⟨hv, hva⟩)
    have hg : gidx R v < R.length := by
      unfold gidx
      exact List.findIdx_lt_length_of_exists ⟨r, hrR, by simpa using hvr⟩
    rw [if_pos hg]
    split_ifs with h1 h2
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨gidx R v, facts_active_of_parked hg (facts_slot_lt v) hM h2 h1, rfl⟩)
    · exact Or.inl rfl

set_option linter.unusedSectionVars false in
/-- Off `T`, only the active holders differ from `x`. -/
theorem St_off_T {v : V} (hv : v ∉ changed univ e.1 e.2)
    (hh : ∀ j < active R.length M s, (R.getD j default).hold ≠ some v) :
    St e.1 (nameA e) (nameB e) (clsB e) R M s v = e.1 v := by
  rw [facts_St_off hR hv]
  split_ifs with h1 h2 h3
  · rfl
  · exact absurd (facts_hidx_hold h1) (hh _ ((facts_active_iff h1 hs hM).mpr ⟨h3, h2⟩))
  · rfl
  · rfl

set_option linter.unusedSectionVars false in
/-- Active holders sit at their temporary names. -/
theorem St_holder {j : ℕ} (hj : j < active R.length M s) {u : V}
    (hu : (R.getD j default).hold = some u) :
    St e.1 (nameA e) (nameB e) (clsB e) R M s u = (R.getD j default).z := by
  have hjl : j < R.length := lt_of_lt_of_le hj (facts_active_le _ _ _)
  have hjR := facts_getD_mem hjl
  have hxu := (hR.hold_some _ hjR u hu).1
  have huT : u ∉ changed univ e.1 e.2 := by
    intro huT
    rcases facts_on_T he huT with h | h
    · exact hR.c_ne_a _ hjR (hxu.symm.trans h)
    · exact hR.c_ne_b _ hjR (hxu.symm.trans h)
  rw [facts_St_off hR huT, facts_hidx_eq hR hjl hu, if_pos hjl]
  obtain ⟨h1, h2⟩ := (facts_active_iff hjl hs hM).mp hj
  rw [if_neg h2, if_pos h1]

set_option linter.unusedSectionVars false in
/-- Active rounds other than the last are completely parked. -/
theorem St_parked {j : ℕ} (hj : j + 1 < active R.length M s) {v : V}
    (hv : v ∈ (R.getD j default).grp) :
    St e.1 (nameA e) (nameB e) (clsB e) R M s v = (R.getD j default).c := by
  have hjl : j < R.length := by have := facts_active_le R.length M s; omega
  have hvA := hR.sub _ (facts_getD_mem hjl) hv
  have hva := (mem_filter.mp hvA).2
  have hB : v ∉ clsB e := fun h => facts_a_ne_b he (hva.symm.trans (mem_filter.mp h).2)
  unfold St
  rw [if_neg hB, facts_gidx_eq hR.disj hjl hv, if_pos hjl]
  obtain ⟨h1, h2⟩ := facts_parked_time hj (facts_slot_lt v) hM
  rw [if_neg h2, if_pos h1]

set_option linter.unusedSectionVars false in
/-- Outside neighbours of `T` avoid `a`, `b` and every active marker. -/
theorem St_closed {v w : V} (hv : v ∈ changed univ e.1 e.2) (hw : w ∉ changed univ e.1 e.2)
    (hvw : G.Adj v w) :
    St e.1 (nameA e) (nameB e) (clsB e) R M s w ≠ nameA e ∧
      St e.1 (nameA e) (nameB e) (clsB e) R M s w ≠ nameB e ∧
      ∀ j < active R.length M s,
        St e.1 (nameA e) (nameB e) (clsB e) R M s w ≠ (R.getD j default).c := by
  obtain ⟨hwa, hwb⟩ := facts_outside he hv hw hvw
  rw [facts_St_off hR hw]
  by_cases hl : hidx R w < R.length
  · rw [if_pos hl]
    have hhold := facts_hidx_hold hl
    have hjR := facts_getD_mem hl
    have hxw := (hR.hold_some _ hjR w hhold).1
    have hsome : (R.getD (hidx R w) default).hold.isSome := by rw [hhold]; rfl
    by_cases hact : hidx R w < active R.length M s
    · obtain ⟨h1, h2⟩ := (facts_active_iff hl hs hM).mp hact
      rw [if_neg h2, if_pos h1]
      refine ⟨hR.z_ne_a _ hjR hsome, hR.z_ne_b _ hjR hsome, fun i hi => ?_⟩
      have hil : i < R.length := lt_of_lt_of_le hi (facts_active_le _ _ _)
      rcases lt_trichotomy i (hidx R w) with hij | hij | hij
      · exact hR.z_ne_prev i _ hij hl hsome
      · rw [hij]; exact hR.z_ne_c _ hjR hsome
      · exact (hR.c_ne_prev _ i hij hil hsome).symm
    · have hval : (if Before (2 * R.length - hidx R w, Fintype.card V) M s then e.1 w
          else if Before (hidx R w, 0) M s then (R.getD (hidx R w) default).z else e.1 w)
          = e.1 w := by
        rw [facts_active_iff hl hs hM] at hact
        split_ifs with h1 h2
        · rfl
        · exact absurd ⟨h2, h1⟩ hact
        · rfl
      rw [hval]
      refine ⟨hwa, hwb, fun i hi h => ?_⟩
      have hil : i < R.length := lt_of_lt_of_le hi (facts_active_le _ _ _)
      have := facts_c_inj hR hil hl (h.symm.trans hxw)
      rw [this] at hi
      exact hact hi
  · rw [if_neg hl]
    refine ⟨hwa, hwb, fun i hi h => ?_⟩
    have hil : i < R.length := lt_of_lt_of_le hi (facts_active_le _ _ _)
    have hiR := facts_getD_mem hil
    have hwmem : w ∈ univ.filter fun v => e.1 v = (R.getD i default).c :=
      mem_filter.mpr ⟨mem_univ _, h⟩
    cases hho : (R.getD i default).hold with
    | none =>
      have h0 := hR.hold_none _ hiR hho
      unfold mult at h0
      rw [card_eq_zero] at h0
      rw [h0] at hwmem
      exact absurd hwmem (Finset.notMem_empty _)
    | some u =>
      obtain ⟨hxu, h1⟩ := hR.hold_some _ hiR u hho
      unfold mult at h1
      obtain ⟨y, hy⟩ := card_eq_one.mp h1
      have humem : u ∈ univ.filter fun v => e.1 v = (R.getD i default).c :=
        mem_filter.mpr ⟨mem_univ _, hxu⟩
      rw [hy, mem_singleton] at hwmem humem
      have hwu : w = u := hwmem.trans humem.symm
      rw [← hwu] at hho
      exact hl (by rw [facts_hidx_eq hR hil hho]; exact hil)

end Facts

end Endpoint.External
