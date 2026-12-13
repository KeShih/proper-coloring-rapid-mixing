import Potts.Rotor.Greedy

/-! # The exact hard-colorability test (R1)

For each component `U` with its canonical root `r = rep G v`:

1. color `G[U] - r` greedily in reverse distance order (`greedy`);
2. try the walks of `rotorWalks G U r` in order; take the first walk with
   a legal fill, stop at its first fillable visit and fill.

`rotorColor G L` returns the union of the component colorings when every
component succeeds, and `none` otherwise. With degree lists it returns a
proper `L`-coloring if and only if one exists (`rotorColor_sound`,
`rotorColor_isSome_iff`); `rotorTest` is the Boolean zero test.
-/

open Finset

set_option linter.unusedSectionVars false

namespace Potts.Rotor

variable {V : Type*} [Fintype V] [DecidableEq V] {C : Type*} [DecidableEq C]

section Defs

variable (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)

open Classical in
/-- The first fillable visit of a walk (zero if none). -/
noncomputable def firstFill (U : Finset V) (x : V → Option C) (w : List V) : ℕ :=
  if h : ∃ j, ∃ hj : j < w.length, Fill G U L (shift x (w.take (j + 1))) w[j] then Nat.find h
  else 0

open Classical in
/-- Fill the first fillable visit of the walk `w`, if any. -/
noncomputable def runWalk (U : Finset V) (x : V → Option C) (w : List V) :
    Option (V → Option C) :=
  if h : ∃ hj : firstFill G L U x w < w.length,
      Fill G U L (shift x (w.take (firstFill G L U x w + 1))) w[firstFill G L U x w] then
    some (Function.update (shift x (w.take (firstFill G L U x w + 1)))
      (w[firstFill G L U x w]'h.1) (some (Classical.choose h.2)))
  else none

open Classical in
/-- Component test from the root `r`. -/
noncomputable def compTest (r : V) : Option (V → Option C) :=
  match (rotorWalks G (comp G r) r).find?
      (fun w => decide (¬ Fails G (comp G r) L (greedy G (comp G r) L r) w)) with
  | none => none
  | some w => runWalk G L (comp G r) (greedy G (comp G r) L r) w

open Classical in
/-- **The rotor test**: a coloring (all labels public) or `none`. -/
noncomputable def rotorColor : Option (V → Option C) :=
  if ∀ v, (compTest G L (rep G v)).isSome then
    some (fun v => (compTest G L (rep G v)).getD (fun _ => none) v)
  else none

/-- The Boolean zero test. -/
noncomputable def rotorTest : Bool := (rotorColor G L).isSome

end Defs

variable {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset C}

/-! ### Walk runs -/

theorem degList_of_degree (hd : ∀ v, G.degree v ≤ (L v).card) : DegList G univ L := by
  intro v _
  have : nbr G univ v = G.neighborFinset v := by
    ext u; simp [nbr]
  rw [this, G.card_neighborFinset_eq_degree]
  exact hd v

theorem firstFill_spec {U : Finset V} {x : V → Option C} {w : List V}
    (h : ∃ j, ∃ hj : j < w.length, Fill G U L (shift x (w.take (j + 1))) w[j]) :
    ∃ hj : firstFill G L U x w < w.length,
      Fill G U L (shift x (w.take (firstFill G L U x w + 1))) w[firstFill G L U x w] ∧
        Fails G U L x (w.take (firstFill G L U x w)) := by
  classical
  have hdef : firstFill G L U x w = Nat.find h := by
    unfold firstFill
    rw [dif_pos h]
  obtain ⟨hj, hf⟩ := Nat.find_spec h
  simp only [hdef]
  refine ⟨hj, hf, ?_⟩
  rw [fails_iff]
  intro t ht
  have htj : t < Nat.find h := by rw [List.length_take] at ht; omega
  have htw : t < w.length := by omega
  have e1 : (w.take (Nat.find h)).take (t + 1) = w.take (t + 1) := by
    rw [List.take_take]; congr 1; omega
  have e2 : (w.take (Nat.find h))[t] = w[t] := List.getElem_take
  rw [e1, e2]
  intro hft
  exact Nat.find_min h htj ⟨htw, hft⟩

theorem runWalk_some {U : Finset V} {x : V → Option C} {w : List V} {y : V → Option C}
    (h : runWalk G L U x w = some y) :
    ∃ j, ∃ hj : j < w.length, ∃ k ∈ L w[j], Fails G U L x (w.take j) ∧
      (∀ u ∈ nbr G U w[j], shift x (w.take (j + 1)) u ≠ some k) ∧
      y = Function.update (shift x (w.take (j + 1))) w[j] (some k) := by
  classical
  unfold runWalk at h
  split_ifs at h with hh
  cases h
  obtain ⟨hj, hf, hfails⟩ := firstFill_spec ⟨_, hh.1, hh.2⟩
  have hspec := Classical.choose_spec hh.2
  exact ⟨_, hh.1, _, hspec.1, hfails, hspec.2, rfl⟩

theorem runWalk_isSome {U : Finset V} {x : V → Option C} {w : List V}
    (h : ¬ Fails G U L x w) : (runWalk G L U x w).isSome := by
  classical
  obtain ⟨j, hj, -, hfill⟩ := exists_fill_of_not_fails h
  obtain ⟨hj', hf', -⟩ := firstFill_spec ⟨j, hj, hfill⟩
  unfold runWalk
  rw [dif_pos ⟨hj', hf'⟩]
  rfl

theorem compTest_some {r : V} {y : V → Option C} (h : compTest G L r = some y) :
    ∃ w ∈ rotorWalks G (comp G r) r,
      runWalk G L (comp G r) (greedy G (comp G r) L r) w = some y := by
  classical
  unfold compTest at h
  split at h
  · cases h
  · rename_i w hw
    exact ⟨w, List.mem_of_find?_eq_some hw, h⟩

theorem compTest_isSome (hd : DegList G univ L) (hcol : Colorable G univ L) (r : V) :
    (compTest G L r).isSome := by
  classical
  obtain ⟨w, hw, hnf⟩ := rotor_lemma (connIn_comp r) (self_mem_comp r) (degList_comp hd r)
    (colorable_mono hcol (subset_univ _)) (greedy G (comp G r) L r)
  unfold compTest
  split
  · rename_i hnone
    have : ((rotorWalks G (comp G r) r).find?
        (fun w => decide (¬ Fails G (comp G r) L (greedy G (comp G r) L r) w))).isSome := by
      rw [List.find?_isSome]
      exact ⟨w, hw, by simpa using hnf⟩
    rw [hnone] at this
    cases this
  · rename_i w' hw'
    have := List.find?_some hw'
    simp only [decide_eq_true_eq] at this
    exact runWalk_isSome this

theorem hardP_fill {z : V → Option C} {h : V} {k : C} (hz : HardP G L z) (hk : k ∈ L h)
    (havoid : ∀ u, G.Adj h u → z u ≠ some k) : HardP G L (Function.update z h (some k)) := by
  refine ⟨?_, ?_⟩
  · intro v k' hv
    by_cases hvh : v = h
    · subst hvh
      rw [Function.update_self] at hv
      cases hv; exact hk
    · rw [Function.update_of_ne hvh] at hv
      exact hz.1 v k' hv
  · intro a b hab k' ha hb
    by_cases hah : a = h
    · subst hah
      have hba : b ≠ a := fun e => hab.ne e.symm
      rw [Function.update_self] at ha
      rw [Function.update_of_ne hba] at hb
      cases ha
      exact havoid b hab hb
    · by_cases hbh : b = h
      · subst hbh
        rw [Function.update_self] at hb
        rw [Function.update_of_ne hah] at ha
        cases hb
        exact havoid a hab.symm ha
      · rw [Function.update_of_ne hah] at ha
        rw [Function.update_of_ne hbh] at hb
        exact hz.2 a b hab k' ha hb

/-- A successful component test returns a hard state without blanks on the component. -/
theorem compTest_sound (hd : DegList G univ L) {r : V} {y : V → Option C}
    (h : compTest G L r = some y) : HardP G L y ∧ ∀ v ∈ comp G r, y v ≠ none := by
  obtain ⟨w, hw, hrun⟩ := compTest_some h
  obtain ⟨j, hj, k, hk, hfails, havoid, rfl⟩ := runWalk_some hrun
  obtain ⟨⟨b, hwalk⟩, -⟩ := rotorWalks_walk (connIn_comp r) (self_mem_comp r) w hw
  obtain ⟨hxH, hxr, hxU, -⟩ := greedy_comp hd r (L := L)
  set x := greedy G (comp G r) L r
  have hfails' : Fails G univ L x (w.take j) :=
    (fails_comp_iff (fun u hu => hwalk.2.2.2 u (List.mem_of_mem_take hu))).mp hfails
  have htake : w.take j ++ [w[j]] = w.take (j + 1) := by
    rw [List.take_add_one, List.getElem?_eq_getElem hj]
    rfl
  have hchain : (w.take j ++ [w[j]]).IsChain G.Adj := by
    rw [htake]; exact hwalk.2.2.1.take _
  have hhead : (w.take j ++ [w[j]]).head? = some r := by
    rw [htake, List.head?_take, if_neg (by omega)]
    exact hwalk.1
  obtain ⟨hzH, hzb, hnot⟩ := hard_walk (hd) (w.take j) w[j] x r hchain hhead hxH
    hxr hfails'
  rw [htake] at hzH hzb
  have hwj : w[j] ∈ comp G r := hwalk.2.2.2 _ (List.getElem_mem _)
  refine ⟨hardP_fill hzH hk (fun u hu => havoid u (mem_nbr.mpr ⟨comp_closed hwj hu, hu⟩)), ?_⟩
  intro v hv hnone
  by_cases hvj : v = w[j]
  · rw [hvj, Function.update_self] at hnone
    cases hnone
  · rw [Function.update_of_ne hvj] at hnone
    have hvb : v ∈ blanksOf (shift x (w.take (j + 1))) := mem_blanksOf.mpr hnone
    rw [hzb] at hvb
    rcases mem_insert.mp hvb with h' | h'
    · exact hvj h'
    · obtain ⟨hvr, hvx⟩ := mem_erase.mp h'
      exact hxU v hv hvr (mem_blanksOf.mp hvx)

/-- The output of the test is a proper `L`-coloring. -/
theorem rotorColor_sound (hd : ∀ v, G.degree v ≤ (L v).card) {z : V → Option C}
    (h : rotorColor G L = some z) :
    (∀ v, ∃ k ∈ L v, z v = some k) ∧ ∀ u v, G.Adj u v → z u ≠ z v := by
  classical
  unfold rotorColor at h
  split_ifs at h with hall
  cases h
  have key : ∀ v, ∃ y, compTest G L (rep G v) = some y ∧ HardP G L y ∧
      ∀ u ∈ comp G v, y u ≠ none := by
    intro v
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hall v)
    obtain ⟨h1, h2⟩ := compTest_sound (degList_of_degree hd) hy
    rw [comp_rep] at h2
    exact ⟨y, hy, h1, h2⟩
  constructor
  · intro v
    obtain ⟨y, hy, h1, h2⟩ := key v
    show ∃ k ∈ L v, (compTest G L (rep G v)).getD (fun _ => none) v = some k
    rw [hy, Option.getD_some]
    obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp (h2 v (self_mem_comp v))
    exact ⟨k, h1.1 v k hk, hk⟩
  · intro u v huv
    obtain ⟨y, hy, h1, h2⟩ := key u
    have hy' : compTest G L (rep G v) = some y := (rep_eq_of_adj huv) ▸ hy
    show (compTest G L (rep G u)).getD (fun _ => none) u ≠
      (compTest G L (rep G v)).getD (fun _ => none) v
    rw [hy, hy']
    simp only [Option.getD_some]
    obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp (h2 u (self_mem_comp u))
    rw [hk]
    exact fun h' => h1.2 u v huv k hk h'.symm

/-- The test succeeds if and only if a proper `L`-coloring exists. -/
theorem rotorColor_isSome_iff (hd : ∀ v, G.degree v ≤ (L v).card) :
    (rotorColor G L).isSome ↔ Colorable G univ L := by
  classical
  constructor
  · intro h
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨h1, h2⟩ := rotorColor_sound hd hz
    choose σ hσL hσz using h1
    refine ⟨σ, fun v _ => hσL v, fun u _ v _ huv => ?_⟩
    intro he
    apply h2 u v huv
    rw [hσz u, hσz v, he]
  · intro hcol
    have hall : ∀ v, (compTest G L (rep G v)).isSome :=
      fun v => compTest_isSome (degList_of_degree hd) hcol _
    unfold rotorColor
    rw [if_pos hall]
    rfl

/-- **Exact zero test.** -/
theorem rotorTest_iff (hd : ∀ v, G.degree v ≤ (L v).card) :
    rotorTest G L = true ↔ Colorable G univ L :=
  rotorColor_isSome_iff hd

end Potts.Rotor
