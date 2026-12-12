import Endpoint.External.IslandPlan

/-! # The marker path of a large inversion

Given the finished rounds `R = (c_j, A_j, u_j, z_j)_{j < ℓ}` the path is

* for `j = 0, …, ℓ-1`: displace the holder `u_j` to `z_j` (if any), then
  move the sites of `A_j` to `c_j` in slot order;
* move the sites of `B` to `a` in slot order;
* for `j = ℓ-1, …, 0`: move the sites of `A_j` to `b` in reverse slot
  order, then restore `u_j` to `c_j` (if any).

Events are scheduled at lexicographic times `(M, s)` with `s ≤ m`, one
block `M` per phase: the holder of round `j` at `(j, 0)`, a site `v` of
`A_j` at `(j, slot v + 1)`, a site `v` of `B` at `(ℓ, slot v)`, the return
of `v ∈ A_j` at `(2ℓ - j, m - 1 - slot v)` and the restoration of `u_j` at
`(2ℓ - j, m)`. The state at `(M, s)` has performed exactly the events
strictly before `(M, s)`. Unused slots repeat a state. Writing
`t = (m + 1) M + s` gives a list indexed by `t ≤ (2ℓ + 1)(m + 1)`.

The rounds active at `(M, s)` (first event performed, last not yet) form
an initial segment of length `active ℓ M s`.
-/

open Finset ColoringFiveQuarters Endpoint.Pinning

namespace Endpoint.External

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Slot of a site, an injection into `[0, m)`. -/
noncomputable def slot (v : V) : ℕ := (Fintype.equivFin V v : ℕ)

/-- The event at lexicographic time `τ` has happened at state `(M, s)`. -/
def Before (τ : ℕ × ℕ) (M s : ℕ) : Prop := τ.1 < M ∨ (τ.1 = M ∧ τ.2 < s)

instance (τ : ℕ × ℕ) (M s : ℕ) : Decidable (Before τ M s) := by
  unfold Before; infer_instance

/-- Index of the round whose group contains `v` (`R.length` if none). -/
def gidx (R : List (Round V)) (v : V) : ℕ := R.findIdx fun r => decide (v ∈ r.grp)

/-- Index of the round whose holder is `v` (`R.length` if none). -/
def hidx (R : List (Round V)) (v : V) : ℕ := R.findIdx fun r => decide (r.hold = some v)

/-- The state at lexicographic time `(M, s)`. -/
noncomputable def St (x : V → ℕ) (a b : ℕ) (B : Finset V) (R : List (Round V)) (M s : ℕ)
    (v : V) : ℕ :=
  if v ∈ B then (if Before (R.length, slot v) M s then a else b)
  else if gidx R v < R.length then
    (if Before (2 * R.length - gidx R v, Fintype.card V - 1 - slot v) M s then b
     else if Before (gidx R v, slot v + 1) M s then (R.getD (gidx R v) default).c else a)
  else if hidx R v < R.length then
    (if Before (2 * R.length - hidx R v, Fintype.card V) M s then x v
     else if Before (hidx R v, 0) M s then (R.getD (hidx R v) default).z else x v)
  else x v

/-- Number of time steps. -/
def horizon (R : List (Round V)) : ℕ := (2 * R.length + 1) * (Fintype.card V + 1)

/-- The state at time `t`. -/
noncomputable def St' (x : V → ℕ) (a b : ℕ) (B : Finset V) (R : List (Round V)) (t : ℕ) :
    V → ℕ :=
  St x a b B R (t / (Fintype.card V + 1)) (t % (Fintype.card V + 1))

/-- The marker path, as the list of states at times `0, …, horizon`. -/
noncomputable def mpath (x : V → ℕ) (a b : ℕ) (B : Finset V) (R : List (Round V)) :
    List (V → ℕ) :=
  (List.range (horizon R + 1)).map (St' x a b B R)

/-- Number of active rounds at `(M, s)`. -/
def active (ℓ M s : ℕ) : ℕ :=
  if M < ℓ then M + (if 0 < s then 1 else 0)
  else if M = ℓ then ℓ
  else if M ≤ 2 * ℓ then 2 * ℓ - M + 1
  else 0

theorem mpath_length (x : V → ℕ) (a b : ℕ) (B : Finset V) (R : List (Round V)) :
    (mpath x a b B R).length = horizon R + 1 := by
  simp [mpath]

theorem mem_mpath {x : V → ℕ} {a b : ℕ} {B : Finset V} {R : List (Round V)} {y : V → ℕ} :
    y ∈ mpath x a b B R ↔ ∃ t ≤ horizon R, St' x a b B R t = y := by
  simp only [mpath, List.mem_map, List.mem_range, Nat.lt_succ_iff]

theorem active_le (ℓ M s : ℕ) : active ℓ M s ≤ ℓ := by
  unfold active
  split_ifs <;> omega

/-! ### Auxiliary facts on slots, group indices and holder indices -/

omit [DecidableEq V] in
private theorem path_slot_lt (v : V) : slot v < Fintype.card V :=
  (Fintype.equivFin V v).isLt

omit [DecidableEq V] in
private theorem path_slot_inj {v w : V} (h : slot v = slot w) : v = w :=
  (Fintype.equivFin V).injective (Fin.ext h)

omit [Fintype V] in
private theorem path_gidx_spec {R : List (Round V)} {v : V} (h : gidx R v < R.length) :
    v ∈ (R.getD (gidx R v) default).grp := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  unfold gidx at h ⊢
  have := List.findIdx_getElem (w := h)
  simpa using this

omit [Fintype V] in
private theorem path_gidx_mem {R : List (Round V)} {v : V} (h : gidx R v < R.length) :
    R.getD (gidx R v) default ∈ R := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

omit [Fintype V] in
private theorem path_gidx_lt {R : List (Round V)} {v : V} {r : Round V} (hr : r ∈ R)
    (hv : v ∈ r.grp) : gidx R v < R.length :=
  List.findIdx_lt_length_of_exists ⟨r, hr, by simpa using hv⟩

omit [Fintype V] in
private theorem path_hidx_spec {R : List (Round V)} {v : V} (h : hidx R v < R.length) :
    (R.getD (hidx R v) default).hold = some v := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  unfold hidx at h ⊢
  have := List.findIdx_getElem (w := h)
  simpa using this

omit [Fintype V] in
private theorem path_hidx_mem {R : List (Round V)} {v : V} (h : hidx R v < R.length) :
    R.getD (hidx R v) default ∈ R := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

omit [Fintype V] in
private theorem path_hidx_inj {R : List (Round V)} {v w : V} (hv : hidx R v < R.length)
    (h : hidx R v = hidx R w) : v = w := by
  have h1 := path_hidx_spec hv
  have h2 := path_hidx_spec (h ▸ hv : hidx R w < R.length)
  rw [h, h2] at h1
  exact (Option.some.inj h1).symm

/-! ### Events and single-site steps -/

/-- The site `v` has an event scheduled at time `(M, s)`. -/
private def path_Ev (B : Finset V) (R : List (Round V)) (v : V) (M s : ℕ) : Prop :=
  (v ∈ B ∧ R.length = M ∧ slot v = s) ∨
  (v ∉ B ∧ gidx R v < R.length ∧ ((gidx R v = M ∧ slot v + 1 = s) ∨
      (2 * R.length - gidx R v = M ∧ Fintype.card V - 1 - slot v = s))) ∨
  (v ∉ B ∧ ¬ gidx R v < R.length ∧ hidx R v < R.length ∧ ((hidx R v = M ∧ 0 = s) ∨
      (2 * R.length - hidx R v = M ∧ Fintype.card V = s)))

/-- A site without an event at `(M, s)` keeps its value at the next time. -/
private theorem path_St_eq (x : V → ℕ) (a b : ℕ) (B : Finset V) (R : List (Round V))
    {M s M' s' : ℕ}
    (hτ : ∀ τ : ℕ × ℕ, τ.2 ≤ Fintype.card V → (Before τ M' s' ↔ Before τ M s ∨ τ = (M, s)))
    {v : V} (hv : ¬ path_Ev B R v M s) : St x a b B R M' s' v = St x a b B R M s v := by
  have key : ∀ M0 s0 : ℕ, s0 ≤ Fintype.card V → ¬ (M0 = M ∧ s0 = s) →
      (Before (M0, s0) M' s' ↔ Before (M0, s0) M s) := by
    intro M0 s0 h1 h2
    rw [hτ (M0, s0) h1, Prod.mk.injEq]
    exact or_iff_left h2
  have hsl := path_slot_lt v
  unfold path_Ev at hv
  unfold St
  by_cases hB : v ∈ B
  · rw [if_pos hB, if_pos hB]
    exact if_congr (key _ _ hsl.le (fun h => hv (Or.inl ⟨hB, h.1, h.2⟩))) rfl rfl
  rw [if_neg hB, if_neg hB]
  by_cases hg : gidx R v < R.length
  · rw [if_pos hg, if_pos hg]
    exact if_congr
      (key _ _ (by omega) (fun h => hv (Or.inr (Or.inl ⟨hB, hg, Or.inr ⟨h.1, h.2⟩⟩)))) rfl
      (if_congr (key _ _ (by omega) (fun h => hv (Or.inr (Or.inl ⟨hB, hg, Or.inl ⟨h.1, h.2⟩⟩))))
        rfl rfl)
  rw [if_neg hg, if_neg hg]
  by_cases hh : hidx R v < R.length
  · rw [if_pos hh, if_pos hh]
    exact if_congr
      (key _ _ le_rfl (fun h => hv (Or.inr (Or.inr ⟨hB, hg, hh, Or.inr ⟨h.1, h.2⟩⟩)))) rfl
      (if_congr (key _ _ (Nat.zero_le _)
        (fun h => hv (Or.inr (Or.inr ⟨hB, hg, hh, Or.inl ⟨h.1, h.2⟩⟩)))) rfl rfl)
  rw [if_neg hh, if_neg hh]

/-- Two sites with an event at the same time coincide. -/
private theorem path_Ev_unique {B : Finset V} {R : List (Round V)} {M s : ℕ} {v w : V}
    (hv : path_Ev B R v M s) (hw : path_Ev B R w M s) : v = w := by
  have sv := path_slot_lt v
  have sw := path_slot_lt w
  have hsl : slot v = slot w → v = w := path_slot_inj
  unfold path_Ev at hv hw
  rcases hv with ⟨hvB, h1, h2⟩ | ⟨hvB, hvg, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ |
      ⟨hvB, hvg, hvh, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;>
    rcases hw with ⟨hwB, k1, k2⟩ | ⟨hwB, hwg, ⟨k1, k2⟩ | ⟨k1, k2⟩⟩ |
      ⟨hwB, hwg, hwh, ⟨k1, k2⟩ | ⟨k1, k2⟩⟩ <;>
    first
    | (exfalso; omega)
    | exact hsl (by omega)
    | exact path_hidx_inj hvh (by omega)

omit [DecidableEq V] in
private theorem path_next_lt {M s : ℕ} :
    ∀ τ : ℕ × ℕ, τ.2 ≤ Fintype.card V → (Before τ M (s + 1) ↔ Before τ M s ∨ τ = (M, s)) := by
  intro τ _
  obtain ⟨τ1, τ2⟩ := τ
  simp only [Before, Prod.mk.injEq]
  omega

omit [DecidableEq V] in
private theorem path_next_eq {M : ℕ} :
    ∀ τ : ℕ × ℕ, τ.2 ≤ Fintype.card V →
      (Before τ (M + 1) 0 ↔ Before τ M (Fintype.card V) ∨ τ = (M, Fintype.card V)) := by
  intro τ hτ
  obtain ⟨τ1, τ2⟩ := τ
  simp only at hτ
  simp only [Before, Prod.mk.injEq]
  omega

/-- Consecutive times differ at most at the site of the event in between. -/
private theorem path_step [Nonempty V] (x : V → ℕ) (a b : ℕ) (B : Finset V)
    (R : List (Round V)) {M s M' s' : ℕ}
    (hτ : ∀ τ : ℕ × ℕ, τ.2 ≤ Fintype.card V → (Before τ M' s' ↔ Before τ M s ∨ τ = (M, s))) :
    OneSite (St x a b B R M s) (St x a b B R M' s') := by
  by_cases h : ∃ w, St x a b B R M' s' w ≠ St x a b B R M s w
  · obtain ⟨w, hw⟩ := h
    have hEw : path_Ev B R w M s := by
      by_contra hne
      exact hw (path_St_eq x a b B R hτ hne)
    refine ⟨w, fun u hu => ?_⟩
    by_contra hne
    have hEu : path_Ev B R u M s := by
      by_contra hne'
      exact hne (path_St_eq x a b B R hτ hne').symm
    exact hu (path_Ev_unique hEu hEw)
  · simp only [not_exists, ne_eq, not_not] at h
    exact ⟨Classical.arbitrary V, fun u _ => (h u).symm⟩

variable {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset ℕ} {q : ℕ}
variable [Nonempty V] {e : (V → ℕ) × (V → ℕ)} {R : List (Round V)}

omit [Nonempty V] in
/-- Nothing has happened at time `(0, 0)`. -/
theorem St_zero (x : V → ℕ) (a b : ℕ) (B : Finset V) (R : List (Round V))
    (hB : ∀ v ∈ B, x v = b) (hA : ∀ r ∈ R, ∀ v ∈ r.grp, x v = a) :
    St x a b B R 0 0 = x := by
  funext v
  have hnb : ∀ τ : ℕ × ℕ, ¬ Before τ 0 0 := by
    intro τ h
    unfold Before at h
    omega
  unfold St
  by_cases hvB : v ∈ B
  · rw [if_pos hvB, if_neg (hnb _)]
    exact (hB v hvB).symm
  rw [if_neg hvB]
  by_cases hg : gidx R v < R.length
  · rw [if_pos hg, if_neg (hnb _), if_neg (hnb _)]
    exact (hA _ (path_gidx_mem hg) v (path_gidx_spec hg)).symm
  rw [if_neg hg]
  by_cases hh : hidx R v < R.length
  · rw [if_pos hh, if_neg (hnb _), if_neg (hnb _)]
  · rw [if_neg hh]

omit [Fintype V] [DecidableEq V] [Nonempty V] in
private theorem path_changed_ne {T : Finset V} {x y : V → ℕ} {v : V} (hv : v ∈ changed T x y) :
    x v ≠ y v :=
  (mem_filter.mp hv).2

omit [DecidableEq V] [Nonempty V] in
private theorem path_changed_agree {x y : V → ℕ} {v : V} (hv : v ∉ changed univ x y) :
    x v = y v := by
  by_contra h
  exact hv (mem_filter.mpr ⟨mem_univ _, h⟩)

omit [Nonempty V] in
/-- The two facts about an inversion used below, read off from the definition of `Inv`:
its changed set is nonempty and every changed site interchanges the names of any other. -/
private theorem path_inv_data (he : e ∈ Inv G L) :
    (changed univ e.1 e.2).Nonempty ∧ ∀ i ∈ changed univ e.1 e.2, ∀ j ∈ changed univ e.1 e.2,
      (e.1 j = e.1 i ∧ e.2 j = e.2 i) ∨ (e.1 j = e.2 i ∧ e.2 j = e.1 i) := by
  have h : TreeFlip G univ e.1 e.2 := by
    classical
    unfold Inv at he
    exact (mem_filter.mp he).2
  refine ⟨?_, h.2⟩
  obtain ⟨⟨v, hv⟩⟩ := h.1.connected.nonempty
  exact ⟨v, hv⟩

/-- Everything has happened at time `(2ℓ + 1, 0)`: the inversion is done. -/
theorem St_final (he : e ∈ Inv G L)
    (hR : GoodRounds G L q e.1 (nameA e) (nameB e) (clsA e) R) :
    St e.1 (nameA e) (nameB e) (clsB e) R (2 * R.length + 1) 0 = e.2 := by
  have hroot : root e ∈ changed univ e.1 e.2 := by
    obtain ⟨v, hv⟩ := (path_inv_data he).1
    exact Classical.epsilon_spec (p := fun v => v ∈ changed univ e.1 e.2) ⟨v, hv⟩
  have hab : nameA e ≠ nameB e := path_changed_ne (x := e.1) (y := e.2) hroot
  have hbef : ∀ M0 s0 : ℕ, M0 ≤ 2 * R.length → Before (M0, s0) (2 * R.length + 1) 0 := by
    intro M0 s0 h
    left
    show M0 < 2 * R.length + 1
    omega
  have hT : ∀ v, v ∈ changed univ e.1 e.2 → (e.1 v = nameA e ∧ e.2 v = nameB e) ∨
      (e.1 v = nameB e ∧ e.2 v = nameA e) := fun v hv => (path_inv_data he).2 _ hroot v hv
  funext v
  unfold St
  by_cases hB : v ∈ clsB e
  · rw [if_pos hB, if_pos (hbef _ _ (by omega))]
    obtain ⟨hvT, hvb⟩ := mem_filter.mp hB
    rcases hT v hvT with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact absurd (h1.symm.trans hvb) hab
    · exact h2.symm
  rw [if_neg hB]
  by_cases hg : gidx R v < R.length
  · rw [if_pos hg, if_pos (hbef _ _ (by omega))]
    have hA : v ∈ clsA e := hR.sub _ (path_gidx_mem hg) (path_gidx_spec hg)
    obtain ⟨hvT, hva⟩ := mem_filter.mp hA
    rcases hT v hvT with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2.symm
    · exact absurd (hva.symm.trans h1) hab
  rw [if_neg hg]
  by_cases hh : hidx R v < R.length
  · rw [if_pos hh, if_pos (hbef _ _ (by omega))]
    apply path_changed_agree
    intro hvT
    have hu := (hR.hold_some _ (path_hidx_mem hh) v (path_hidx_spec hh)).1
    have hca := hR.c_ne_a _ (path_hidx_mem hh)
    have hcb := hR.c_ne_b _ (path_hidx_mem hh)
    rcases hT v hvT with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hca (hu.symm.trans h1)
    · exact hcb (hu.symm.trans h1)
  · rw [if_neg hh]
    apply path_changed_agree
    intro hvT
    rcases hT v hvT with ⟨h1, _⟩ | ⟨h1, _⟩
    · obtain ⟨r, hr, hvr⟩ := hR.cover v (mem_filter.mpr ⟨hvT, h1⟩)
      exact hg (path_gidx_lt hr hvr)
    · exact hB (mem_filter.mpr ⟨hvT, h1⟩)

omit [Nonempty V] in
theorem mpath_head (x : V → ℕ) (a b : ℕ) (B : Finset V) (R : List (Round V)) :
    (mpath x a b B R).head? = some (St x a b B R 0 0) := by
  simp [mpath, St', List.head?_range]

omit [Nonempty V] in
theorem mpath_last (x : V → ℕ) (a b : ℕ) (B : Finset V) (R : List (Round V)) :
    (mpath x a b B R).getLast? = some (St x a b B R (2 * R.length + 1) 0) := by
  rw [mpath, List.getLast?_map, List.getLast?_range, if_neg (Nat.succ_ne_zero _)]
  simp only [Option.map_some, Nat.add_sub_cancel, St', horizon]
  rw [Nat.mul_div_cancel _ (Nat.succ_pos _), Nat.mul_mod_left]

/-- Consecutive states differ at the single site whose event is scheduled
at that time. -/
theorem mpath_chain (_he : e ∈ Inv G L)
    (_hR : GoodRounds G L q e.1 (nameA e) (nameB e) (clsA e) R) :
    (mpath e.1 (nameA e) (nameB e) (clsB e) R).IsChain OneSite := by
  unfold mpath
  rw [List.isChain_map, List.isChain_range_succ]
  intro t _
  unfold St'
  have hpos : 0 < Fintype.card V + 1 := Nat.succ_pos _
  have hd := Nat.div_add_mod t (Fintype.card V + 1)
  have hlt := Nat.mod_lt t hpos
  rcases Nat.lt_or_ge (t % (Fintype.card V + 1)) (Fintype.card V) with h | h
  · have e1 : (t + 1) / (Fintype.card V + 1) = t / (Fintype.card V + 1) ∧
        (t + 1) % (Fintype.card V + 1) = t % (Fintype.card V + 1) + 1 := by
      apply (Nat.div_mod_unique hpos).mpr
      constructor <;> omega
    rw [e1.1, e1.2]
    exact path_step _ _ _ _ _ path_next_lt
  · have e1 : (t + 1) / (Fintype.card V + 1) = t / (Fintype.card V + 1) + 1 ∧
        (t + 1) % (Fintype.card V + 1) = 0 := by
      apply (Nat.div_mod_unique hpos).mpr
      rw [Nat.mul_succ]
      constructor <;> omega
    have hs : t % (Fintype.card V + 1) = Fintype.card V := by omega
    rw [e1.1, e1.2, hs]
    exact path_step _ _ _ _ _ path_next_eq

end Endpoint.External
