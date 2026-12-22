import Endpoint.External.IslandPath

/-! # Every state of the marker path is proper

Each site takes few colours along the path: `B` takes `b, a`; a site of
`A_j` takes `a, c_j, b`; the holder of round `j` takes `c_j, z_j`; other
sites keep their colour. Lists contain all of these (`x`, `x'` proper,
groups list their marker, `z_j` legal at its holder). For adjacent sites
the possible colours are distinct except in three timed cases:

* `A`–`B` on `a`: every site of `B` moves to `a` after all of `A` is parked;
* `A`–`B` on `b`: every site of `A` returns to `b` after all of `B` left it;
* holder `u_j` and `A_j` on `c_j`: the group is parked after the holder is
  displaced and returns before the holder is restored.

Two displaced holders are distinct at a common time because the later
temporary name was legal with the earlier holder displaced. Outside
neighbours of `T` avoid `a, b` and every marker (unused or held once by
its holder), and avoid temporary names by legality.
-/

open Finset ColoringFiveQuarters Endpoint.Pinning

namespace Endpoint.External

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset ℕ} {q : ℕ}
variable [Nonempty V] {e : (V → ℕ) × (V → ℕ)} {R : List (Round V)}

/-! ### Indices of groups and holders -/

omit [Fintype V] [DecidableEq V] [Nonempty V] in
private theorem proper_getD_eq {R : List (Round V)} {j : ℕ} (hj : j < R.length) :
    R.getD j default = R[j] := by
  simp [List.getD_eq_getElem?_getD, hj]

omit [Fintype V] [DecidableEq V] [Nonempty V] in
private theorem proper_getD_mem {R : List (Round V)} {j : ℕ} (hj : j < R.length) :
    R.getD j default ∈ R := by
  rw [proper_getD_eq hj]; exact List.getElem_mem hj

omit [Fintype V] [Nonempty V] in
private theorem proper_gidx_mem {R : List (Round V)} {v : V} (h : gidx R v < R.length) :
    v ∈ (R.getD (gidx R v) default).grp := by
  rw [proper_getD_eq h]
  unfold gidx at h ⊢
  have := List.findIdx_getElem (w := h)
  simpa using this

omit [Fintype V] [Nonempty V] in
private theorem proper_gidx_none {R : List (Round V)} {v : V} (h : ¬ gidx R v < R.length) :
    ∀ r ∈ R, v ∉ r.grp := by
  intro r hr hv
  exact h (List.findIdx_lt_length_of_exists ⟨r, hr, by simpa using hv⟩)

omit [Fintype V] [Nonempty V] in
private theorem proper_hidx_mem {R : List (Round V)} {v : V} (h : hidx R v < R.length) :
    (R.getD (hidx R v) default).hold = some v := by
  rw [proper_getD_eq h]
  unfold hidx at h ⊢
  have := List.findIdx_getElem (w := h)
  simpa using this

omit [Fintype V] [Nonempty V] in
private theorem proper_hidx_none {R : List (Round V)} {v : V} (h : ¬ hidx R v < R.length) :
    ∀ r ∈ R, r.hold ≠ some v := by
  intro r hr hv
  exact h (List.findIdx_lt_length_of_exists ⟨r, hr, by simpa using hv⟩)

omit [Fintype V] [Nonempty V] in
private theorem proper_hidx_lt {R : List (Round V)} {v : V} {j : ℕ} (hj : j < R.length)
    (h : (R.getD j default).hold = some v) : hidx R v ≤ j := by
  unfold hidx
  by_contra hlt
  have := List.not_of_lt_findIdx (Nat.lt_of_not_le hlt)
  rw [proper_getD_eq hj] at h
  simp [h] at this

omit [Fintype V] [DecidableEq V] [Nonempty V] in
private theorem proper_c_inj {R : List (Round V)} (hn : (R.map Round.c).Nodup) {i j : ℕ}
    (hi : i < R.length) (hj : j < R.length)
    (h : (R.getD i default).c = (R.getD j default).c) : i = j := by
  rw [proper_getD_eq hi, proper_getD_eq hj] at h
  have h' : (R.map Round.c)[i]'(by simpa using hi) = (R.map Round.c)[j]'(by simpa using hj) := by
    simpa using h
  exact (List.Nodup.getElem_inj_iff hn).mp h'

/-! ### The configuration with earlier rounds parked -/

omit [Fintype V] [Nonempty V] in
private theorem proper_fwd_other {x : V → ℕ} {R : List (Round V)} {w : V} (k : ℕ)
    (hg : ∀ r ∈ R, w ∉ r.grp) (hh : ∀ r ∈ R, r.hold ≠ some w) :
    fwdCfg x (R.take k) w = x w := by
  have h1 : (R.take k).find? (fun r => decide (w ∈ r.grp)) = none := by
    rw [List.find?_eq_none]; intro r hr; simpa using hg r (List.mem_of_mem_take hr)
  have h2 : (R.take k).find? (fun r => decide (r.hold = some w)) = none := by
    rw [List.find?_eq_none]; intro r hr; simpa using hh r (List.mem_of_mem_take hr)
  unfold fwdCfg; rw [h1, h2]

omit [Fintype V] [Nonempty V] in
private theorem proper_fwd_holder {x : V → ℕ} {R : List (Round V)} {u : V} {k : ℕ}
    (hg : ∀ r ∈ R, u ∉ r.grp) (hi : hidx R u < k) (hk : k ≤ R.length) :
    fwdCfg x (R.take k) u = (R.getD (hidx R u) default).z := by
  have hiR : hidx R u < R.length := lt_of_lt_of_le hi hk
  have h1 : (R.take k).find? (fun r => decide (u ∈ r.grp)) = none := by
    rw [List.find?_eq_none]; intro r hr; simpa using hg r (List.mem_of_mem_take hr)
  have h2 : (R.take k).find? (fun r => decide (r.hold = some u)) =
      some (R.getD (hidx R u) default) := by
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨by simpa using proper_hidx_mem hiR, hidx R u, by simp; omega, ?_, ?_⟩
    · rw [proper_getD_eq hiR, List.getElem_take]
    · intro j hj
      have hj' : j < (R.findIdx fun r => decide (r.hold = some u)) := hj
      have := List.not_of_lt_findIdx hj'
      rw [List.getElem_take]
      simpa using this
  unfold fwdCfg; rw [h1, h2]

/-! ### The colour of one site at time `(M, s)` -/

section Classify

variable {x : V → ℕ} {a b : ℕ} {B : Finset V} {M s : ℕ} {v : V}

omit [Nonempty V] in
private theorem proper_St_B (hv : v ∈ B) :
    (St x a b B R M s v = a ∧ Before (R.length, slot v) M s) ∨
      (St x a b B R M s v = b ∧ ¬ Before (R.length, slot v) M s) := by
  by_cases h : Before (R.length, slot v) M s
  · left; simp [St, hv, h]
  · right; simp [St, hv, h]

omit [Nonempty V] in
private theorem proper_St_G (hv : v ∉ B) (hg : gidx R v < R.length) :
    (St x a b B R M s v = b ∧
        Before (2 * R.length - gidx R v, Fintype.card V - 1 - slot v) M s) ∨
      (St x a b B R M s v = (R.getD (gidx R v) default).c ∧
        Before (gidx R v, slot v + 1) M s ∧
        ¬ Before (2 * R.length - gidx R v, Fintype.card V - 1 - slot v) M s) ∨
      (St x a b B R M s v = a ∧ ¬ Before (gidx R v, slot v + 1) M s ∧
        ¬ Before (2 * R.length - gidx R v, Fintype.card V - 1 - slot v) M s) := by
  by_cases h1 : Before (2 * R.length - gidx R v, Fintype.card V - 1 - slot v) M s
  · left; simp [St, hv, hg, h1]
  · right
    by_cases h2 : Before (gidx R v, slot v + 1) M s
    · left; simp [St, hv, hg, h1, h2]
    · right; simp [St, hv, hg, h1, h2]

omit [Nonempty V] in
private theorem proper_St_H (hv : v ∉ B) (hg : ¬ gidx R v < R.length)
    (hh : hidx R v < R.length) :
    (St x a b B R M s v = x v ∧
        (Before (2 * R.length - hidx R v, Fintype.card V) M s ∨ ¬ Before (hidx R v, 0) M s)) ∨
      St x a b B R M s v = (R.getD (hidx R v) default).z := by
  by_cases h1 : Before (2 * R.length - hidx R v, Fintype.card V) M s
  · left; simp [St, hv, hg, hh, h1]
  · by_cases h2 : Before (hidx R v, 0) M s
    · right; simp [St, hv, hg, hh, h1, h2]
    · left; simp [St, hv, hg, hh, h1, h2]

omit [Nonempty V] in
private theorem proper_St_O (hv : v ∉ B) (hg : ¬ gidx R v < R.length)
    (hh : ¬ hidx R v < R.length) : St x a b B R M s v = x v := by
  simp [St, hv, hg, hh]

end Classify

/-! ### Lists and edges -/

section Edges

variable {x : V → ℕ} {a b : ℕ} {A B : Finset V} {M s : ℕ}

omit [Fintype V] [DecidableEq V] [Nonempty V] in
private theorem proper_isSome {R : List (Round V)} {j : ℕ} {u : V}
    (h : (R.getD j default).hold = some u) : (R.getD j default).hold.isSome := by
  rw [h]; rfl

omit [Nonempty V] in
private theorem proper_BG (hab : a ≠ b) (hR : GoodRounds G L q x a b A R) {u v : V}
    (hu : u ∈ B) (hv : v ∉ B) (hg : gidx R v < R.length) :
    St x a b B R M s u ≠ St x a b B R M s v := by
  have hr := proper_getD_mem hg
  rcases proper_St_B (x := x) (a := a) (b := b) (R := R) (M := M) (s := s) hu with
    ⟨e1, t1⟩ | ⟨e1, t1⟩ <;>
  rcases proper_St_G (x := x) (a := a) (b := b) (M := M) (s := s) hv hg with
    ⟨e2, t2⟩ | ⟨e2, t2, t3⟩ | ⟨e2, t2, t3⟩ <;>
  rw [e1, e2]
  · exact hab
  · exact (hR.c_ne_a _ hr).symm
  · intro _; simp only [Before] at t1 t2 t3; omega
  · intro _; simp only [Before] at t1 t2; omega
  · exact (hR.c_ne_b _ hr).symm
  · exact hab.symm

omit [Nonempty V] in
private theorem proper_BH (hR : GoodRounds G L q x a b A R) {u v : V} (hu : u ∈ B)
    (hv : v ∉ B) (hg : ¬ gidx R v < R.length) (hh : hidx R v < R.length) :
    St x a b B R M s u ≠ St x a b B R M s v := by
  have hr := proper_getD_mem hh
  have hm := proper_hidx_mem hh
  have hs := proper_isSome hm
  have hxv := (hR.hold_some _ hr v hm).1
  rcases proper_St_B (x := x) (a := a) (b := b) (R := R) (M := M) (s := s) hu with
    ⟨e1, -⟩ | ⟨e1, -⟩ <;>
  rcases proper_St_H (x := x) (a := a) (b := b) (M := M) (s := s) hv hg hh with
    ⟨e2, -⟩ | e2 <;>
  rw [e1, e2]
  · rw [hxv]; exact (hR.c_ne_a _ hr).symm
  · exact (hR.z_ne_a _ hr hs).symm
  · rw [hxv]; exact (hR.c_ne_b _ hr).symm
  · exact (hR.z_ne_b _ hr hs).symm

omit [Nonempty V] in
private theorem proper_notA (hR : GoodRounds G L q x a b A R) {w : V}
    (hg : ¬ gidx R w < R.length) : w ∉ A := by
  intro h
  obtain ⟨r, hr, hw⟩ := hR.cover w h
  exact proper_gidx_none hg r hr hw

omit [Nonempty V] in
private theorem proper_BO (hR : GoodRounds G L q x a b A R)
    (hout : ∀ v w, (v ∈ A ∨ v ∈ B) → w ∉ A → w ∉ B → G.Adj v w → x w ≠ a ∧ x w ≠ b)
    {u w : V} (hu : u ∈ B) (hw : w ∉ B) (hg : ¬ gidx R w < R.length)
    (hh : ¬ hidx R w < R.length) (huw : G.Adj u w) :
    St x a b B R M s u ≠ St x a b B R M s w := by
  have := hout u w (Or.inr hu) (proper_notA hR hg) hw huw
  rcases proper_St_B (x := x) (a := a) (b := b) (R := R) (M := M) (s := s) hu with
    ⟨e1, -⟩ | ⟨e1, -⟩ <;>
  rw [e1, proper_St_O hw hg hh]
  · exact this.1.symm
  · exact this.2.symm

omit [Nonempty V] in
private theorem proper_GH (hR : GoodRounds G L q x a b A R) {v u : V}
    (hv : v ∉ B) (hg : gidx R v < R.length)
    (hu : u ∉ B) (hgu : ¬ gidx R u < R.length) (hh : hidx R u < R.length) :
    St x a b B R M s v ≠ St x a b B R M s u := by
  have hri := proper_getD_mem hg
  have hrj := proper_getD_mem hh
  have hm := proper_hidx_mem hh
  have hs := proper_isSome hm
  have hxu := (hR.hold_some _ hrj u hm).1
  rcases proper_St_G (x := x) (a := a) (b := b) (M := M) (s := s) hv hg with
    ⟨e1, t1⟩ | ⟨e1, t1, t2⟩ | ⟨e1, t1, t2⟩ <;>
  rcases proper_St_H (x := x) (a := a) (b := b) (M := M) (s := s) hu hgu hh with
    ⟨e2, t3⟩ | e2 <;>
  rw [e1, e2]
  · rw [hxu]; exact (hR.c_ne_b _ hrj).symm
  · exact (hR.z_ne_b _ hrj hs).symm
  · rw [hxu]; intro hc
    have := proper_c_inj hR.nodup hg hh hc
    simp only [Before] at t1 t2 t3; omega
  · rcases lt_trichotomy (gidx R v) (hidx R u) with hij | hij | hij
    · exact (hR.z_ne_prev _ _ hij hh hs).symm
    · rw [hij]; exact (hR.z_ne_c _ hrj hs).symm
    · exact hR.c_ne_prev _ _ hij hg hs
  · rw [hxu]; exact (hR.c_ne_a _ hrj).symm
  · exact (hR.z_ne_a _ hrj hs).symm

omit [Nonempty V] in
private theorem proper_marker_free (hR : GoodRounds G L q x a b A R) {i : ℕ}
    (hi : i < R.length) {w : V} (hh : ¬ hidx R w < R.length) :
    x w ≠ (R.getD i default).c := by
  intro hxw
  have hri := proper_getD_mem hi
  have hw : w ∈ univ.filter fun v => x v = (R.getD i default).c := by simp [hxw]
  cases hho : (R.getD i default).hold with
  | none =>
    have h0 := hR.hold_none _ hri hho
    unfold mult at h0
    rw [Finset.card_eq_zero] at h0
    rw [h0] at hw
    simp at hw
  | some u =>
    obtain ⟨hxu, hm1⟩ := hR.hold_some _ hri u hho
    have hu : u ∈ univ.filter fun v => x v = (R.getD i default).c := by simp [hxu]
    unfold mult at hm1
    have hwu : w = u := Finset.card_le_one.mp (le_of_eq hm1) w hw u hu
    subst hwu
    exact hh (lt_of_le_of_lt (proper_hidx_lt hi hho) hi)

omit [Nonempty V] in
private theorem proper_GO (hR : GoodRounds G L q x a b A R)
    (hout : ∀ v w, (v ∈ A ∨ v ∈ B) → w ∉ A → w ∉ B → G.Adj v w → x w ≠ a ∧ x w ≠ b)
    {v w : V} (hv : v ∉ B) (hg : gidx R v < R.length)
    (hw : w ∉ B) (hgw : ¬ gidx R w < R.length) (hh : ¬ hidx R w < R.length)
    (hvw : G.Adj v w) :
    St x a b B R M s v ≠ St x a b B R M s w := by
  have hri := proper_getD_mem hg
  have hvA : v ∈ A := hR.sub _ hri (proper_gidx_mem hg)
  have h1 := hout v w (Or.inl hvA) (proper_notA hR hgw) hw hvw
  have h2 := proper_marker_free hR hg hh
  rcases proper_St_G (x := x) (a := a) (b := b) (M := M) (s := s) hv hg with
    ⟨e1, -⟩ | ⟨e1, -⟩ | ⟨e1, -⟩ <;>
  rw [e1, proper_St_O hw hgw hh]
  · exact h1.2.symm
  · exact h2.symm
  · exact h1.1.symm

omit [Nonempty V] in
private theorem proper_HH (hR : GoodRounds G L q x a b A R) {u u' : V}
    (hu : u ∉ B) (hg : ¬ gidx R u < R.length) (hh : hidx R u < R.length)
    (hu' : u' ∉ B) (hg' : ¬ gidx R u' < R.length) (hh' : hidx R u' < R.length)
    (hlt : hidx R u < hidx R u') (huu : G.Adj u u') :
    St x a b B R M s u ≠ St x a b B R M s u' := by
  have hri := proper_getD_mem hh
  have hrj := proper_getD_mem hh'
  have hm := proper_hidx_mem hh
  have hm' := proper_hidx_mem hh'
  have hs := proper_isSome hm
  have hs' := proper_isSome hm'
  have hxu := (hR.hold_some _ hri u hm).1
  have hxu' := (hR.hold_some _ hrj u' hm').1
  rcases proper_St_H (x := x) (a := a) (b := b) (M := M) (s := s) hu hg hh with
    ⟨e1, -⟩ | e1 <;>
  rcases proper_St_H (x := x) (a := a) (b := b) (M := M) (s := s) hu' hg' hh' with
    ⟨e2, -⟩ | e2 <;>
  rw [e1, e2]
  · rw [hxu, hxu']; intro hc
    have := proper_c_inj hR.nodup hh hh' hc
    omega
  · rw [hxu]; exact (hR.z_ne_prev _ _ hlt hh' hs').symm
  · rw [hxu']; exact (hR.c_ne_prev _ _ hlt hh' hs).symm
  · have hav := hR.z_avail _ hh' u' hm'
    rw [avail, Finset.mem_filter] at hav
    have hne := hav.2 u huu.symm
    rw [proper_fwd_holder (proper_gidx_none hg) hlt (le_of_lt hh')] at hne
    exact hne

omit [Nonempty V] in
private theorem proper_HO (hx : x ∈ Ω G L) (hR : GoodRounds G L q x a b A R) {u w : V}
    (hu : u ∉ B) (hg : ¬ gidx R u < R.length) (hh : hidx R u < R.length)
    (hw : w ∉ B) (hgw : ¬ gidx R w < R.length) (hhw : ¬ hidx R w < R.length)
    (huw : G.Adj u w) :
    St x a b B R M s u ≠ St x a b B R M s w := by
  have hm := proper_hidx_mem hh
  rcases proper_St_H (x := x) (a := a) (b := b) (M := M) (s := s) hu hg hh with
    ⟨e1, -⟩ | e1 <;>
  rw [e1, proper_St_O hw hgw hhw]
  · exact ((mem_Ω_iff G L x).mp hx).2 u w huw
  · have hav := hR.z_avail _ hh u hm
    rw [avail, Finset.mem_filter] at hav
    have hne := hav.2 w huw
    rw [proper_fwd_other _ (proper_gidx_none hgw) (proper_hidx_none hhw)] at hne
    exact hne.symm

end Edges

/-! ### Assembly -/

omit [Fintype V] [Nonempty V] in
private theorem proper_cls (B : Finset V) (R : List (Round V)) (w : V) :
    w ∈ B ∨ (w ∉ B ∧ gidx R w < R.length) ∨
      (w ∉ B ∧ ¬ gidx R w < R.length ∧ hidx R w < R.length) ∨
      (w ∉ B ∧ ¬ gidx R w < R.length ∧ ¬ hidx R w < R.length) := by
  by_cases h1 : w ∈ B
  · exact Or.inl h1
  by_cases h2 : gidx R w < R.length
  · exact Or.inr (Or.inl ⟨h1, h2⟩)
  by_cases h3 : hidx R w < R.length
  · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3⟩))

omit [Nonempty V] in
/-- Properness of every state, from the abstract properties of the two
classes and the finished rounds. -/
private theorem proper_core {x : V → ℕ} {a b : ℕ} {A B : Finset V} (hx : x ∈ Ω G L)
    (hab : a ≠ b) (hBx : ∀ v ∈ B, x v = b) (hBL : ∀ v ∈ B, a ∈ L v)
    (hAx : ∀ v ∈ A, x v = a) (hAL : ∀ v ∈ A, b ∈ L v)
    (hout : ∀ v w, (v ∈ A ∨ v ∈ B) → w ∉ A → w ∉ B → G.Adj v w → x w ≠ a ∧ x w ≠ b)
    (hR : GoodRounds G L q x a b A R) (M s : ℕ) :
    St x a b B R M s ∈ Ω G L := by
  have hxp := (mem_Ω_iff G L x).mp hx
  rw [mem_Ω_iff]
  refine ⟨fun v => ?_, fun u v huv => ?_⟩
  · by_cases hv : v ∈ B
    · rcases proper_St_B (x := x) (a := a) (b := b) (R := R) (M := M) (s := s) hv with
        ⟨e1, -⟩ | ⟨e1, -⟩ <;> rw [e1]
      · exact hBL v hv
      · rw [← hBx v hv]; exact hxp.1 v
    by_cases hg : gidx R v < R.length
    · have hri := proper_getD_mem hg
      have hvg := proper_gidx_mem hg
      have hvA : v ∈ A := hR.sub _ hri hvg
      rcases proper_St_G (x := x) (a := a) (b := b) (M := M) (s := s) hv hg with
        ⟨e1, -⟩ | ⟨e1, -⟩ | ⟨e1, -⟩ <;> rw [e1]
      · exact hAL v hvA
      · exact hR.list _ hri v hvg
      · rw [← hAx v hvA]; exact hxp.1 v
    by_cases hh : hidx R v < R.length
    · rcases proper_St_H (x := x) (a := a) (b := b) (M := M) (s := s) hv hg hh with
        ⟨e1, -⟩ | e1 <;> rw [e1]
      · exact hxp.1 v
      · exact (Finset.mem_filter.mp (hR.z_avail _ hh v (proper_hidx_mem hh))).1
    · rw [proper_St_O hv hg hh]; exact hxp.1 v
  · rcases proper_cls B R u with hu | ⟨hu, hgu⟩ | ⟨hu, hgu, hhu⟩ | ⟨hu, hgu, hhu⟩ <;>
    rcases proper_cls B R v with hv | ⟨hv, hgv⟩ | ⟨hv, hgv, hhv⟩ | ⟨hv, hgv, hhv⟩
    · exact absurd ((hBx u hu).trans (hBx v hv).symm) (hxp.2 u v huv)
    · exact proper_BG hab hR hu hv hgv
    · exact proper_BH hR hu hv hgv hhv
    · exact proper_BO hR hout hu hv hgv hhv huv
    · exact (proper_BG hab hR hv hu hgu).symm
    · have huA : u ∈ A := hR.sub _ (proper_getD_mem hgu) (proper_gidx_mem hgu)
      have hvA : v ∈ A := hR.sub _ (proper_getD_mem hgv) (proper_gidx_mem hgv)
      exact absurd ((hAx u huA).trans (hAx v hvA).symm) (hxp.2 u v huv)
    · exact proper_GH hR hu hgu hv hgv hhv
    · exact proper_GO hR hout hu hgu hv hgv hhv huv
    · exact (proper_BH hR hv hu hgu hhu).symm
    · exact (proper_GH hR hv hgv hu hgu hhu).symm
    · rcases lt_trichotomy (hidx R u) (hidx R v) with h | h | h
      · exact proper_HH hR hu hgu hhu hv hgv hhv h huv
      · exfalso
        have h1 := proper_hidx_mem hhu
        have h2 := proper_hidx_mem hhv
        rw [h, h2] at h1
        exact huv.ne (Option.some_injective _ h1).symm
      · exact (proper_HH hR hv hgv hhv hu hgu hhu h huv.symm).symm
    · exact proper_HO hx hR hu hgu hhu hv hgv hhv huv
    · exact (proper_BO hR hout hv hu hgu hhu huv.symm).symm
    · exact (proper_GO hR hout hv hgv hu hgu hhu huv.symm).symm
    · exact (proper_HO hx hR hv hgv hhv hu hgu hhu huv.symm).symm
    · rw [proper_St_O hu hgu hhu, proper_St_O hv hgv hhv]; exact hxp.2 u v huv

theorem St_proper (hD : IslandDense G L q) (he : e ∈ Inv G L)
    (hR : GoodRounds G L q e.1 (nameA e) (nameB e) (clsA e) R) (M s : ℕ) :
    St e.1 (nameA e) (nameB e) (clsB e) R M s ∈ Ω G L := by
  have _ := hD
  obtain ⟨hx, hx'⟩ := inv_proper (x := e.1) (x' := e.2) he
  have hT := inv_nonempty (x := e.1) (x' := e.2) he
  have hr : root e ∈ changed univ e.1 e.2 := Classical.epsilon_spec hT
  have hab : nameA e ≠ nameB e := by
    have := inv_ne hr
    exact this
  have hx'p := (mem_Ω_iff G L e.2).mp hx'
  have hsw : ∀ v ∈ changed univ e.1 e.2, (e.1 v = nameA e ∧ e.2 v = nameB e) ∨
      (e.1 v = nameB e ∧ e.2 v = nameA e) := fun v hv => inv_swap he hr hv
  refine proper_core hx hab ?_ ?_ ?_ ?_ ?_ hR M s
  · intro v hv; exact (mem_filter.mp hv).2
  · intro v hv
    obtain ⟨hvT, hvb⟩ := mem_filter.mp hv
    rcases hsw v hvT with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact absurd (h1.symm.trans hvb) hab
    · rw [← h2]; exact hx'p.1 v
  · intro v hv; exact (mem_filter.mp hv).2
  · intro v hv
    obtain ⟨hvT, hva⟩ := mem_filter.mp hv
    rcases hsw v hvT with ⟨-, h2⟩ | ⟨h1, -⟩
    · rw [← h2]; exact hx'p.1 v
    · exact absurd (hva.symm.trans h1) hab
  · intro v w hv hwA hwB hvw
    have hvT : v ∈ changed univ e.1 e.2 := by
      rcases hv with h | h <;> exact (mem_filter.mp h).1
    have hwT : w ∉ changed univ e.1 e.2 := by
      intro hwT
      rcases hsw w hwT with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact hwA (mem_filter.mpr ⟨hwT, h1⟩)
      · exact hwB (mem_filter.mpr ⟨hwT, h1⟩)
    exact inv_outside he hr hvT hwT hvw

end Endpoint.External
