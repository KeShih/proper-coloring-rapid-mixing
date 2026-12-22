import Potts.Rotor.Gallai

/-! # The rotor family and the rotor lemma (note 03, §2)

`rotorWalks G U r` is the explicit family of hole walks from the root `r`
in a connected `G[U]`:

* if `G[U]` contains a witness configuration, the three witness trials
  after a fixed shortest route from `r` to the cycle;
* otherwise the block trials `gallai G U r`.

**Rotor lemma** (`rotor_lemma`): if `G[U]` is `L`-colorable (degree
lists), then for *every* state `x` some walk of the family admits a legal
fill. The bounds: at most `2|U| + 1` walks (three in the witness case, at
most `|U|` otherwise), each with at most `4|U| ≤ |U|² + 2|U| + 1` vertices.
-/

open Finset

set_option linter.unusedSectionVars false

namespace Potts.Rotor

variable {V : Type*} [Fintype V] [DecidableEq V] {C : Type*} [DecidableEq C]

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A witness configuration together with a route to it from `r`. -/
structure WitData (U : Finset V) (r : V) where
  c : List V
  q : List V
  v : V
  w : V
  ρ : List V
  cfg : WitCfg G U c q v w
  route : IsWalk G U ρ r v
  route_nd : ρ.Nodup

variable {G}

theorem exists_witData {U : Finset V} {r : V} (h : Wit G U) (hconn : ConnIn G U) (hr : r ∈ U) :
    Nonempty (WitData G U r) := by
  obtain ⟨c, q, v, w, hcfg⟩ := h
  have hv : v ∈ U := hcfg.walk.start_mem_set
  obtain ⟨ρ, hρ, hnd, -⟩ := hconn.mono_walk hr hv
  exact ⟨⟨c, q, v, w, ρ, hcfg, hρ, hnd⟩⟩

variable (G)

open Classical in
/-- **The rotor family** of hole walks from `r` in `G[U]`. -/
noncomputable def rotorWalks (U : Finset V) (r : V) : List (List V) :=
  if h : Wit G U ∧ ConnIn G U ∧ r ∈ U then
    witWalks (Classical.choice (exists_witData h.1 h.2.1 h.2.2)).ρ
      (Classical.choice (exists_witData h.1 h.2.1 h.2.2)).c
      (Classical.choice (exists_witData h.1 h.2.1 h.2.2)).q
  else gallai G U r

variable {G}

variable {U : Finset V} {r : V} {L : V → Finset C}

/-- **Rotor lemma.** If `G[U]` is connected and `L`-colorable with degree
lists, then for every state some walk of the rotor family from `r` admits
a legal fill. -/
theorem rotor_lemma (hconn : ConnIn G U) (hr : r ∈ U) (hd : DegList G U L)
    (hcol : Colorable G U L) (x : V → Option C) :
    ∃ w ∈ rotorWalks G U r, ¬ Fails G U L x w := by
  by_cases hw : Wit G U
  · have h : Wit G U ∧ ConnIn G U ∧ r ∈ U := ⟨hw, hconn, hr⟩
    have e : rotorWalks G U r = witWalks (Classical.choice (exists_witData hw hconn hr)).ρ
        (Classical.choice (exists_witData hw hconn hr)).c
        (Classical.choice (exists_witData hw hconn hr)).q := by
      unfold rotorWalks; rw [dif_pos h]
    rw [e]
    set d := Classical.choice (exists_witData hw hconn hr)
    exact wit_trials d.cfg hd d.route.2.1 x
  · have e : rotorWalks G U r = gallai G U r := by
      unfold rotorWalks; rw [dif_neg (fun h => hw h.1)]
    rw [e]
    by_contra hall
    push Not at hall
    exact gallai_sound U r L x hr hconn hd hw hall hcol

/-- In the witness case there are exactly three trials. -/
theorem rotorWalks_length_wit (h : Wit G U) (hconn : ConnIn G U) (hr : r ∈ U) :
    (rotorWalks G U r).length = 3 := by
  simp [rotorWalks, h, hconn, hr, witWalks]

/-- Without witness there are at most `|U|` block trials. -/
theorem rotorWalks_length_gallai (h : ¬ Wit G U) (hconn : ConnIn G U) (hr : r ∈ U) :
    (rotorWalks G U r).length ≤ U.card := by
  have e : rotorWalks G U r = gallai G U r := by
    unfold rotorWalks; rw [dif_neg (fun h' => h h'.1)]
  rw [e]
  have := (gallai_spec U r hconn hr).2.1
  have : 0 < U.card := card_pos.mpr ⟨r, hr⟩
  omega

/-- At most `2|U| + 1` trials per root. -/
theorem rotorWalks_length_le (hconn : ConnIn G U) (hr : r ∈ U) :
    (rotorWalks G U r).length ≤ 2 * U.card + 1 := by
  by_cases h : Wit G U
  · rw [rotorWalks_length_wit h hconn hr]
    have : 0 < U.card := card_pos.mpr ⟨r, hr⟩
    omega
  · have := rotorWalks_length_gallai h hconn hr
    omega

/-- Every trial is a walk of `G[U]` from `r` with at most `4|U|` vertices. -/
theorem rotorWalks_walk (hconn : ConnIn G U) (hr : r ∈ U) :
    ∀ w ∈ rotorWalks G U r, (∃ b, IsWalk G U w r b) ∧ w.length ≤ 4 * U.card := by
  by_cases hw : Wit G U
  · have h : Wit G U ∧ ConnIn G U ∧ r ∈ U := ⟨hw, hconn, hr⟩
    have e : rotorWalks G U r = witWalks (Classical.choice (exists_witData hw hconn hr)).ρ
        (Classical.choice (exists_witData hw hconn hr)).c
        (Classical.choice (exists_witData hw hconn hr)).q := by
      unfold rotorWalks; rw [dif_pos h]
    rw [e]
    set d := Classical.choice (exists_witData hw hconn hr)
    have hc := d.cfg.cyc
    have h3 := hc.three
    have hv0 : d.c[0]'(by omega) = d.v := by
      have := d.cfg.head
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at this
      exact Option.some.inj this
    have hlap := hc.isWalk d.cfg.sub
    rw [hv0] at hlap
    have hlap1 := hc.isWalk_lap1 d.cfg.sub
    rw [hv0] at hlap1
    have hbU : d.c.length ≤ U.card := length_le_card_of_nodup hc.nodup d.cfg.sub
    have hqU : d.q.length ≤ U.card := length_le_card_of_nodup d.cfg.nodup d.cfg.walk.2.2.2
    have hρU : d.ρ.length ≤ U.card := length_le_card_of_nodup d.route_nd d.route.2.2.2
    have hlapl := length_lapW d.c
    have hlap1l := length_lap1 hc
    have hq0 := d.cfg.walk.length_pos
    intro t ht
    simp only [witWalks, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨⟨_, d.route.append hlap⟩, by simp only [List.length_append, List.length_tail]; omega⟩
    · exact ⟨⟨_, d.route.append d.cfg.walk⟩,
        by simp only [List.length_append, List.length_tail]; omega⟩
    · exact ⟨⟨_, (d.route.append hlap1).append d.cfg.walk⟩,
        by simp only [List.length_append, List.length_tail]; omega⟩
  · have e : rotorWalks G U r = gallai G U r := by
      unfold rotorWalks; rw [dif_neg (fun h => hw h.1)]
    rw [e]
    intro w hw'
    obtain ⟨h1, h2⟩ := (gallai_spec U r hconn hr).2.2 w hw'
    exact ⟨h1, by omega⟩

/-- The walk-length bound `|U|² + 2|U| + 1` of the note. -/
theorem rotorWalks_walk_length_le (hconn : ConnIn G U) (hr : r ∈ U) :
    ∀ w ∈ rotorWalks G U r, w.length ≤ U.card ^ 2 + 2 * U.card + 1 := by
  intro w hw
  have h1 := (rotorWalks_walk hconn hr w hw).2
  have h2 : 4 * U.card ≤ U.card ^ 2 + 2 * U.card + 1 := by
    generalize U.card = n
    rcases Nat.lt_or_ge n 2 with h | h
    · obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
      · simp
      · simp
    · have : 2 * n ≤ n * n := Nat.mul_le_mul_right _ h
      rw [sq]; omega
  omega

end Potts.Rotor
