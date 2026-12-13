import Potts.Rotor.Cycle

/-! # Witness trials (note 03, §2.1, equation (1))

A *witness configuration* in `U` is an induced cycle `c` listed from
`v = c₀`, a vertex `w ∉ c` and a path `q` from `v` to `w` whose vertices
after `v` avoid `c`, such that `w` has exactly one or at least three
neighbours on `c - v`. After any route `ρ` to `v`, one of the three trials

* `ρ` followed by the lap test,
* `ρ` followed by `q`,
* `ρ` followed by one lap and then `q`

admits a legal fill, for every state: if the lap test fails, one lap
swaps the two alternating colors on `c - v`, and saturation at `w` in
the last two trials forces `|N(w) ∩ (c - v)| ∈ {0, 2}`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace Potts.Rotor

variable {V : Type*} [Fintype V] [DecidableEq V] {C : Type*} [DecidableEq C]

/-- Number of neighbours of `w` on `c` minus its first vertex. -/
def tailCount (G : SimpleGraph V) [DecidableRel G.Adj] (c : List V) (w : V) : ℕ :=
  (c.tail.toFinset.filter (G.Adj w)).card

/-- A witness configuration inside `U`. -/
structure WitCfg (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (c q : List V)
    (v w : V) : Prop where
  cyc : IndCyc G c
  head : c.head? = some v
  sub : ∀ u ∈ c, u ∈ U
  walk : IsWalk G U q v w
  nodup : q.Nodup
  avoid : ∀ u ∈ q.tail, u ∉ c
  outside : w ∉ c
  count : tailCount G c w = 1 ∨ 3 ≤ tailCount G c w

/-- `G[U]` contains a witness configuration. -/
def Wit (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) : Prop :=
  ∃ c q v w, WitCfg G U c q v w

/-- The three witness trials after a route `ρ` ending at `v = c₀`. -/
def witWalks (ρ c q : List V) : List (List V) :=
  [ρ ++ (lapW c).tail, ρ ++ q.tail, (ρ ++ (lap1 c).tail) ++ q.tail]

variable {G : SimpleGraph V} [DecidableRel G.Adj] {U T : Finset V} {L : V → Finset C}

theorem WitCfg.mono {c q : List V} {v w : V} (h : WitCfg G U c q v w) (hUT : U ⊆ T) :
    WitCfg G T c q v w :=
  ⟨h.cyc, h.head, fun u hu => hUT (h.sub u hu), h.walk.mono hUT, h.nodup, h.avoid, h.outside,
    h.count⟩

theorem Wit.mono (h : Wit G U) (hUT : U ⊆ T) : Wit G T := by
  obtain ⟨c, q, v, w, h⟩ := h
  exact ⟨c, q, v, w, h.mono hUT⟩

/-- **Witness trials.** One of the three witness trials succeeds, for every state. -/
theorem wit_trials {c q ρ : List V} {v w : V} (h : WitCfg G U c q v w) (hd : DegList G U L)
    (hρ : ρ.getLast? = some v) (x : V → Option C) :
    ∃ t ∈ witWalks ρ c q, ¬ Fails G U L x t := by
  by_contra hall
  push Not at hall
  have F1 := hall (ρ ++ (lapW c).tail) (by simp [witWalks])
  have F2 := hall (ρ ++ q.tail) (by simp [witWalks])
  have F3 := hall ((ρ ++ (lap1 c).tail) ++ q.tail) (by simp [witWalks])
  have hc := h.cyc
  have hb := hc.three
  have hnd := hc.nodup
  obtain ⟨a, t, hct⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by omega) : c ≠ [])
  have hav : a = v := by
    have := h.head
    rw [hct] at this
    exact Option.some.inj this
  subst hav
  have hlapHead : (lapW c).head? = some a := by
    show (c ++ c.take (c.length - 1)).head? = some a
    rw [List.head?_append, h.head]
    rfl
  have hlap1Head : (lap1 c).head? = some a := by
    show (c ++ c.take 1).head? = some a
    rw [List.head?_append, h.head]
    rfl
  have F1' : Fails G U L (shift x ρ) (lapW c) := ((fails_append x hρ hlapHead).mp F1).2
  have F2' : Fails G U L (shift x ρ) q := ((fails_append x hρ h.walk.1).mp F2).2
  have hlast3 : (ρ ++ (lap1 c).tail).getLast? = some a := by
    have e : (lap1 c).tail = t ++ [a] := by
      show (c ++ c.take 1).tail = t ++ [a]
      rw [hct]
      simp
    rw [e, List.getLast?_append]
    simp
  have F3' : Fails G U L (shift x (ρ ++ (lap1 c).tail)) q :=
    ((fails_append x hlast3 h.walk.1).mp F3).2
  rw [shift_append' x hρ hlap1Head] at F3'
  obtain ⟨hodd, α, β, hαβ, halt⟩ := lap_alt hc h.sub hd F1'
  obtain ⟨hrot, hfix⟩ := lap1_shift hc hodd halt
  -- saturation at `w` in the last two trials
  have hlen := h.walk.length_pos
  have sat_at : ∀ z, Fails G U L z q → ¬ Fill G U L (shift z q) w := by
    intro z hz
    have := (fails_iff z q).mp hz (q.length - 1) (by omega)
    rw [List.take_of_length_le (by omega), h.walk.getElem_last] at this
    exact this
  set y := shift x ρ with hy
  set R := shift y (lap1 c) with hR
  have hz := sat_at y F2'
  have hz' := sat_at R F3'
  have hwU : w ∈ U := h.walk.end_mem_set
  obtain ⟨himg, hinj⟩ := sat (hd w hwU) hz
  obtain ⟨himg', hinj'⟩ := sat (hd w hwU) hz'
  -- the path avoids `c - v`
  have hv_notin : a ∉ c.tail := by
    rw [hct, List.tail_cons]
    exact (List.nodup_cons.mp (hct ▸ hnd)).1
  have hq_avoid : ∀ u ∈ q, u ∉ c.tail := by
    intro u hu
    obtain ⟨a', q', hq⟩ := List.exists_cons_of_ne_nil h.walk.ne_nil
    have ha' : a' = a := by
      have := h.walk.1
      rw [hq] at this
      exact Option.some.inj this
    rw [hq] at hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact ha' ▸ hv_notin
    · have : u ∉ c := h.avoid u (by rw [hq]; exact hu)
      exact fun h' => this (List.mem_of_mem_tail h')
  have hagree : ∀ u, u ∉ c.tail → shift y q u = shift R q u :=
    shift_agree y R (D := fun u => u ∈ c.tail) hq_avoid (fun u hu => (hfix u hu).symm)
  have hon : ∀ u ∈ c.tail, shift y q u = y u ∧ shift R q u = R u := fun u hu =>
    ⟨shift_apply_of_notMem _ (fun h' => hq_avoid u h' hu),
      shift_apply_of_notMem _ (fun h' => hq_avoid u h' hu)⟩
  have htail : ∀ u ∈ c.tail, ∃ k, ∃ hk : k < c.length, 1 ≤ k ∧ c[k] = u := by
    intro u hu
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
    simp only [List.length_tail] at hi
    exact ⟨i + 1, by omega, by omega, (List.getElem_tail _).symm⟩
  -- the neighbours of `w` on `c - v`
  set A := (nbr G U w).filter (fun u => u ∈ c.tail) with hA
  have hAsub : A ⊆ nbr G U w := filter_subset _ _
  have hAcard : A.card = tailCount G c w := by
    unfold tailCount
    congr 1
    ext u
    simp only [hA, mem_filter, mem_nbr, List.mem_toFinset]
    constructor
    · rintro ⟨⟨-, hwu⟩, hu⟩
      exact ⟨hu, hwu⟩
    · rintro ⟨hu, hwu⟩
      exact ⟨⟨h.sub u (List.mem_of_mem_tail hu), hwu⟩, hu⟩
  rcases h.count with h1 | h3
  · -- exactly one neighbour `d` on `c - v`
    rw [← hAcard] at h1
    obtain ⟨d, hdA⟩ := Finset.card_eq_one.mp h1
    have hd' : d ∈ A := by rw [hdA]; exact mem_singleton_self d
    have hdn : d ∈ nbr G U w := hAsub hd'
    have hdc : d ∈ c.tail := (mem_filter.mp hd').2
    obtain ⟨k, hk, hk1, rfl⟩ := htail _ hdc
    have hne : shift y q c[k] ≠ shift R q c[k] := by
      rw [(hon _ hdc).1, (hon _ hdc).2, halt k hk hk1, hrot k hk hk1]
      split_ifs
      · exact fun e => hαβ (Option.some.inj e).symm
      · exact fun e => hαβ (Option.some.inj e)
    have hmem : shift R q c[k] ∈ (nbr G U w).image (shift y q) := by
      rw [himg, ← himg']
      exact mem_image_of_mem _ hdn
    obtain ⟨u, hu, hzu⟩ := mem_image.mp hmem
    have hud : u ≠ c[k] := fun e => hne (e ▸ hzu)
    have huc : u ∉ c.tail := by
      intro huc
      have : u ∈ A := mem_filter.mpr ⟨hu, huc⟩
      rw [hdA] at this
      exact hud (mem_singleton.mp this)
    have : shift R q u = shift R q c[k] := (hagree u huc).symm.trans hzu
    exact hud (hinj' hu hdn this)
  · -- at least three neighbours on `c - v`: two share a color
    rw [← hAcard] at h3
    have hinjA : Set.InjOn (shift y q) A := hinj.mono (fun u hu => hAsub hu)
    have himgA : A.image (shift y q) ⊆ {some α, some β} := by
      intro o ho
      obtain ⟨u, hu, rfl⟩ := mem_image.mp ho
      have huc : u ∈ c.tail := (mem_filter.mp hu).2
      obtain ⟨k, hk, hk1, rfl⟩ := htail _ huc
      rw [(hon _ huc).1, halt k hk hk1]
      split_ifs <;> simp
    have h2 : (A.image (shift y q)).card ≤ 2 :=
      (card_le_card himgA).trans (card_insert_le _ _)
    rw [card_image_of_injOn hinjA] at h2
    omega

end Potts.Rotor
