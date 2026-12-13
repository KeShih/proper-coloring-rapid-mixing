import Potts.Rotor.Split

/-! # Block trials (note 03, §2.3), by recursive splitting at cut vertices

`gallai G U r` lists the block trials from the root `r`:

* at a cut vertex `c`, the trials of the root piece `U₁`, followed by the
  trials of the other piece `U₂` from `c`, each prefixed by a fixed route
  from `r` to `c` inside `U₁`;
* for a complete `G[U]`, the walks `[r, i]` for `i ≠ r` (or `[r]` alone);
* for an induced cycle, the lap test from `r`.

If `G[U]` has no witness configuration and every block trial fails, then
`G[U]` is not `L`-colorable (`gallai_sound`): the pieces are uncolorable
for the reduced lists by induction, and saturation at `c` after the route
shows `L c ⊆ L₁ c ∪ L₂ c` (this is the disjoint union `(2)` of the note).
-/

open Finset

set_option linter.unusedSectionVars false

namespace Potts.Rotor

variable {V : Type*} [Fintype V] [DecidableEq V] {C : Type*} [DecidableEq C]

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Trials of a complete block from `r`. -/
noncomputable def cliqueWalks (U : Finset V) (r : V) : List (List V) :=
  if (U.erase r).Nonempty then (U.erase r).toList.map (fun i => [r, i]) else [[r]]

open Classical in
/-- The block trials of `G[U]` from the root `r`. -/
noncomputable def gallai (U : Finset V) (r : V) : List (List V) :=
  if h : ConnIn G U ∧ r ∈ U ∧ ¬ NoCut G U then
    gallai (Classical.choice (exists_cutSplit h.1 h.2.1 h.2.2)).U1 r ++
      (gallai (Classical.choice (exists_cutSplit h.1 h.2.1 h.2.2)).U2
        (Classical.choice (exists_cutSplit h.1 h.2.1 h.2.2)).c).map
        (fun w => (Classical.choice (exists_cutSplit h.1 h.2.1 h.2.2)).route ++ w.tail)
  else if IsCliqueOn G U then cliqueWalks U r
  else if h2 : ∃ c, IndCyc G c ∧ (∀ u, u ∈ U ↔ u ∈ c) ∧ c.head? = some r then
    [lapW (Classical.choose h2)]
  else [[r]]
termination_by U.card
decreasing_by
  · exact (Classical.choice (exists_cutSplit h.1 h.2.1 h.2.2)).hlt1
  · exact (Classical.choice (exists_cutSplit h.1 h.2.1 h.2.2)).hlt2

variable {G}

/-- Shape of the block trials: a nonempty list of walks from `r` inside `U`,
at most `max 1 (|U| - 1)` of them, each with at most `2|U|` vertices. -/
theorem gallai_spec : ∀ (U : Finset V) (r : V), ConnIn G U → r ∈ U →
    gallai G U r ≠ [] ∧ (gallai G U r).length ≤ max 1 (U.card - 1) ∧
      ∀ w ∈ gallai G U r, (∃ b, IsWalk G U w r b) ∧ w.length ≤ 2 * U.card := by
  intro U
  induction hn : U.card using Nat.strong_induction_on generalizing U with
  | _ n ih =>
  intro r hconn hr
  have hU1 : 1 ≤ U.card := card_pos.mpr ⟨r, hr⟩
  rw [gallai]
  split_ifs with h1 h2 h3
  · set s := Classical.choice (exists_cutSplit h1.1 h1.2.1 h1.2.2)
    obtain ⟨ne1, len1, w1⟩ := ih s.U1.card (hn ▸ s.hlt1) s.U1 rfl r s.hconn1 s.hr1
    obtain ⟨-, len2, w2⟩ := ih s.U2.card (hn ▸ s.hlt2) s.U2 rfl s.c s.hconn2 s.hc2
    have hcard := s.hcard
    have hge1 := s.hge1
    have hge2 := s.hge2
    have hrl : s.route.length ≤ s.U1.card :=
      length_le_card_of_nodup s.hroute_nd s.hroute.2.2.2
    refine ⟨fun h => ne1 (List.append_eq_nil_iff.mp h).1, ?_, ?_⟩
    · rw [List.length_append, List.length_map]
      have : max 1 (s.U1.card - 1) = s.U1.card - 1 := by omega
      have : max 1 (s.U2.card - 1) = s.U2.card - 1 := by omega
      omega
    · intro w hw
      rcases List.mem_append.mp hw with hw | hw
      · obtain ⟨⟨b, hb⟩, hl⟩ := w1 w hw
        exact ⟨⟨b, hb.mono s.hsub1⟩, by omega⟩
      · obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hw
        obtain ⟨⟨b, hb⟩, hl⟩ := w2 w' hw'
        refine ⟨⟨b, (s.hroute.mono s.hsub1).append (hb.mono s.hsub2)⟩, ?_⟩
        rw [List.length_append, List.length_tail]
        omega
  · unfold cliqueWalks
    split_ifs with hne
    · refine ⟨by simp [List.map_eq_nil_iff, hne.ne_empty], ?_, ?_⟩
      · rw [List.length_map, length_toList, card_erase_of_mem hr]; omega
      · intro w hw
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
        rw [mem_toList, mem_erase] at hi
        refine ⟨⟨i, (IsWalk.single hi.2).cons (h2 r hr i hi.2 (Ne.symm hi.1)) hr⟩, ?_⟩
        simp; omega
    · refine ⟨by simp, by simp, ?_⟩
      intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      subst hw
      exact ⟨⟨r, IsWalk.single hr⟩, by simp; omega⟩
  · obtain ⟨hc, hcov, hhead⟩ := Classical.choose_spec h3
    set c := Classical.choose h3
    have h3' := hc.three
    have hc0 : c[0]'(by omega) = r := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hhead
      exact Option.some.inj hhead
    have hb : c.length = U.card := by
      rw [← List.toFinset_card_of_nodup hc.nodup]
      congr 1
      ext u; rw [List.mem_toFinset, hcov]
    refine ⟨by simp, by simp, ?_⟩
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    subst hw
    have hwalk := hc.isWalk (U := U) (fun u hu => (hcov u).mpr hu)
    rw [hc0] at hwalk
    refine ⟨⟨_, hwalk⟩, ?_⟩
    rw [length_lapW]; omega
  · refine ⟨by simp, by simp, ?_⟩
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    subst hw
    exact ⟨⟨r, IsWalk.single hr⟩, by simp; omega⟩

/-- **Block trials.** Without witness configurations, if every block trial
fails then `G[U]` is not `L`-colorable. -/
theorem gallai_sound : ∀ (U : Finset V) (r : V) (L : V → Finset C) (x : V → Option C),
    r ∈ U → ConnIn G U → DegList G U L → ¬ Wit G U →
      (∀ w ∈ gallai G U r, Fails G U L x w) → ¬ Colorable G U L := by
  intro U
  induction hn : U.card using Nat.strong_induction_on generalizing U with
  | _ n ih =>
  intro r L x hr hconn hd hnw hall
  rw [gallai] at hall
  split_ifs at hall with h1 h2 h3
  · -- splitting at a cut vertex
    set s := Classical.choice (exists_cutSplit h1.1 h1.2.1 h1.2.2)
    have hcU : s.c ∈ U := s.hsub1 s.hc1
    have n1 : ¬ Colorable G s.U1 (pieceList G U s.U1 L x s.c) := by
      refine ih s.U1.card (hn ▸ s.hlt1) s.U1 rfl r _ x s.hr1 s.hconn1
        (degList_piece s.hsub1 s.hsep1 hd x) (fun h => hnw (h.mono s.hsub1)) ?_
      intro w hw
      obtain ⟨⟨b, hb⟩, -⟩ := (gallai_spec s.U1 r s.hconn1 s.hr1).2.2 w hw
      exact (fails_piece_iff s.hsub1 s.hsep1 hb.2.2.2).mp (hall w (List.mem_append_left _ hw))
    obtain ⟨ne2, -, w2spec⟩ := gallai_spec s.U2 s.c s.hconn2 s.hc2
    have hfails2 : ∀ w ∈ gallai G s.U2 s.c,
        Fails G U L x s.route ∧ Fails G U L (shift x s.route) w := by
      intro w hw
      obtain ⟨⟨b, hb⟩, -⟩ := w2spec w hw
      have := hall (s.route ++ w.tail) (List.mem_append_right _ (List.mem_map.mpr ⟨w, hw, rfl⟩))
      exact (fails_append x s.hroute.2.1 hb.1).mp this
    have n2 : ¬ Colorable G s.U2 (pieceList G U s.U2 L (shift x s.route) s.c) := by
      refine ih s.U2.card (hn ▸ s.hlt2) s.U2 rfl s.c _ (shift x s.route) s.hc2 s.hconn2
        (degList_piece s.hsub2 s.hsep2 hd _) (fun h => hnw (h.mono s.hsub2)) ?_
      intro w hw
      obtain ⟨⟨b, hb⟩, -⟩ := w2spec w hw
      exact (fails_piece_iff s.hsub2 s.hsep2 hb.2.2.2).mp (hfails2 w hw).2
    -- saturation at the cut vertex after the route
    obtain ⟨w0, hw0⟩ := List.exists_mem_of_ne_nil _ ne2
    have hfr := (hfails2 w0 hw0).1
    have hlen := s.hroute.length_pos
    have hnf : ¬ Fill G U L (shift x s.route) s.c := by
      rw [fails_iff] at hfr
      have h := hfr (s.route.length - 1) (by omega)
      rw [show s.route.length - 1 + 1 = s.route.length by omega, List.take_length,
        s.hroute.getElem_last] at h
      exact h
    have hinj := (sat (hd s.c hcU) hnf).2
    refine not_colorable_glue s.hsub1 s.hsub2 s.hc1
      (fun v _ hv => by simp only [pieceList, Function.update_of_ne hv])
      (fun v _ hv => by simp only [pieceList, Function.update_of_ne hv]) ?_ n1 n2
    intro k hk
    simp only [pieceList, Function.update_self, mem_union, mem_filter]
    by_contra hcon
    push Not at hcon
    obtain ⟨u1, hu1, hu1U, hx1⟩ := hcon.1 hk
    obtain ⟨u2, hu2, hu2U, hx2⟩ := hcon.2 hk
    have hy1 : shift x s.route u1 = x u1 :=
      shift_apply_of_notMem x (fun h => hu1U (s.hroute.2.2.2 u1 h))
    have heq : u1 = u2 := hinj hu1 hu2 (by rw [hy1, hx1, hx2])
    subst heq
    rcases s.hcover u1 (mem_nbr.mp hu1).1 with h | h
    · exact hu1U h
    · exact hu2U h
  · -- complete block
    unfold cliqueWalks at hall
    rintro ⟨σ, hσL, hσp⟩
    split_ifs at hall with hne
    · set S := (U.erase r).image x
      have hS : ∀ u ∈ U, (L u).image some ⊆ S := by
        intro u hu o ho
        obtain ⟨k, hk, rfl⟩ := mem_image.mp ho
        by_cases hur : u = r
        · subst hur
          obtain ⟨i, hi⟩ := hne
          have hf := hall [u, i] (List.mem_map.mpr ⟨i, mem_toList.mpr hi, rfl⟩)
          obtain ⟨u', hu', hxu'⟩ := not_fill_iff.mp hf.1 k hk
          have hu'r : u' ≠ u := fun h => G.loopless.irrefl u (h ▸ (mem_nbr.mp hu').2)
          exact mem_image.mpr ⟨u', mem_erase.mpr ⟨hu'r, (mem_nbr.mp hu').1⟩, hxu'⟩
        · have hf := hall [r, u] (List.mem_map.mpr ⟨u, mem_toList.mpr (mem_erase.mpr ⟨hur, hu⟩),
            rfl⟩)
          obtain ⟨u', hu', hxu'⟩ := not_fill_iff.mp hf.2 k hk
          have hu'u : u' ≠ u := fun h => G.loopless.irrefl u (h ▸ (mem_nbr.mp hu').2)
          by_cases hu'r : u' = r
          · subst hu'r
            simp only [Function.comp, Equiv.swap_apply_left] at hxu'
            exact mem_image.mpr ⟨u, mem_erase.mpr ⟨hur, hu⟩, hxu'⟩
          · simp only [Function.comp, Equiv.swap_apply_of_ne_of_ne hu'r hu'u] at hxu'
            exact mem_image.mpr ⟨u', mem_erase.mpr ⟨hu'r, (mem_nbr.mp hu').1⟩, hxu'⟩
      have hsub : U.image (fun u => some (σ u)) ⊆ S := by
        intro o ho
        obtain ⟨u, hu, rfl⟩ := mem_image.mp ho
        exact hS u hu (mem_image.mpr ⟨σ u, hσL u hu, rfl⟩)
      have hinj : Set.InjOn (fun u => some (σ u)) U := by
        intro a ha b hb hab
        by_contra hne'
        exact hσp a ha b hb (h2 a ha b hb hne') (Option.some.inj hab)
      have h1' := card_le_card hsub
      rw [card_image_of_injOn hinj] at h1'
      have h2' : S.card ≤ (U.erase r).card := card_image_le
      rw [card_erase_of_mem hr] at h2'
      have : 0 < U.card := card_pos.mpr ⟨r, hr⟩
      omega
    · have hf := hall [r] (by simp)
      obtain ⟨u', hu', -⟩ := not_fill_iff.mp hf (σ r) (hσL r hr)
      have hu'r : u' ≠ r := fun h => G.loopless.irrefl r (h ▸ (mem_nbr.mp hu').2)
      exact hne ⟨u', mem_erase.mpr ⟨hu'r, (mem_nbr.mp hu').1⟩⟩
  · -- induced cycle
    obtain ⟨hc, hcov, -⟩ := Classical.choose_spec h3
    exact lap_not_colorable hc hcov hd (hall _ (by simp))
  · -- impossible: a block is complete or an induced cycle
    exfalso
    have hnc : NoCut G U := by
      by_contra h
      exact h1 ⟨hconn, hr, h⟩
    by_cases hsmall : U.card ≤ 2
    · apply h2
      intro a ha b hb hab
      obtain ⟨p, hp⟩ := hconn a ha b hb
      obtain ⟨d, t, -, had, hw⟩ := hp.exists_second hab
      have hd' : d ∈ U := hw.start_mem_set
      by_cases hdb : d = b
      · exact hdb ▸ had
      · exfalso
        have hda : d ≠ a := fun h => G.loopless.irrefl a (h ▸ had)
        have : ({a, b, d} : Finset V).card ≤ U.card := card_le_card (by
          intro z hz
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> assumption)
        rw [card_insert_of_notMem (by simp [hab, Ne.symm hda]),
          card_insert_of_notMem (by simp [Ne.symm hdb]), card_singleton] at this
        omega
    · rcases block_structure hconn hnc (by omega) hnw with hcl | ⟨c, hc, hcov⟩
      · exact h2 hcl
      · obtain ⟨c', hc', hhead, hmem, -, -⟩ := hc.exists_rotate ((hcov r).mp hr)
        exact h3 ⟨c', hc', fun u => (hcov u).trans (hmem u).symm, hhead⟩

end Potts.Rotor
