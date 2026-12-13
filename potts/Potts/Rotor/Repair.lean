import Potts.Rotor.Family

/-! # Reversible repair of a blank

A *hard partial coloring* (`HardP`) gives every vertex a list color or a
blank (`none`); adjacent public labels differ. Moving a hole along a
failing prefix of a walk keeps the state hard (saturation makes the next
label legal at the hole), and a legal fill removes the blank. The record
`(w, j)` determines the original state from the repaired one (`decode`):
blank `w[j]` and undo the moves in reverse order.
-/

open Finset

set_option linter.unusedSectionVars false

namespace Potts.Rotor

variable {V : Type*} [Fintype V] [DecidableEq V] {C : Type*} [DecidableEq C]

section Defs

variable (G : SimpleGraph V) (L : V → Finset C)

/-- A hard partial coloring: list colors or blanks, adjacent public labels differ. -/
def HardP (x : V → Option C) : Prop :=
  (∀ v k, x v = some k → k ∈ L v) ∧ ∀ u v, G.Adj u v → ∀ k, x u = some k → x v ≠ some k

end Defs

/-- The blank vertices of a state. -/
def blanksOf (x : V → Option C) : Finset V := univ.filter (fun v => x v = none)

theorem mem_blanksOf {x : V → Option C} {v : V} : v ∈ blanksOf x ↔ x v = none := by
  simp [blanksOf]

/-- Blank the first vertex of a reversed walk and undo its moves. -/
def unfill (y : V → Option C) : List V → V → Option C
  | [] => y
  | a :: t => shift (Function.update y a none) (a :: t)

/-- Decoding a repair record `(w, j)`: blank `w[j]` and undo the first `j` moves. -/
def decode (y : V → Option C) (w : List V) (j : ℕ) : V → Option C :=
  unfill y (w.take (j + 1)).reverse

variable {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset C}

/-- One move from a saturated hole keeps the state hard and moves the blank. -/
theorem hard_move (hd : DegList G univ L) {x : V → Option C} {a d : V} (hx : HardP G L x)
    (ha : x a = none) (hf : ¬ Fill G univ L x a) (had : G.Adj a d) :
    HardP G L (x ∘ Equiv.swap a d) ∧
      blanksOf (x ∘ Equiv.swap a d) = insert d ((blanksOf x).erase a) ∧ d ∉ blanksOf x := by
  have hdn : d ∈ nbr G univ a := mem_nbr.mpr ⟨mem_univ d, had⟩
  obtain ⟨k, hk, hxd⟩ := sat_mem (hd a (mem_univ a)) hf hdn
  have hinj := (sat (hd a (mem_univ a)) hf).2
  have had' : a ≠ d := had.ne
  have ea : (x ∘ Equiv.swap a d) a = some k := by simp [hxd]
  have ed : (x ∘ Equiv.swap a d) d = none := by simp [ha]
  have eo : ∀ v, v ≠ a → v ≠ d → (x ∘ Equiv.swap a d) v = x v := by
    intro v hva hvd; simp [Equiv.swap_apply_of_ne_of_ne hva hvd]
  -- a neighbour of `a` other than `d` does not carry `k`
  have hother : ∀ v, G.Adj a v → v ≠ d → x v ≠ some k := by
    intro v hav hvd hxv
    exact hvd (hinj (mem_nbr.mpr ⟨mem_univ v, hav⟩) hdn (hxv.trans hxd.symm))
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro v k' hv
    by_cases hva : v = a
    · subst hva; rw [ea] at hv; cases hv; exact hk
    by_cases hvd : v = d
    · subst hvd; rw [ed] at hv; cases hv
    rw [eo v hva hvd] at hv
    exact hx.1 v k' hv
  · intro u v huv k' hu hv
    by_cases hud : u = d
    · subst hud; rw [ed] at hu; cases hu
    by_cases hvd : v = d
    · subst hvd; rw [ed] at hv; cases hv
    by_cases hua : u = a
    · subst hua
      have hva : v ≠ u := fun h => huv.ne h.symm
      rw [ea] at hu; cases hu
      rw [eo v hva hvd] at hv
      exact hother v huv hvd hv
    by_cases hva : v = a
    · subst hva
      rw [ea] at hv; cases hv
      rw [eo u hua hud] at hu
      exact hother u huv.symm hud hu
    rw [eo u hua hud] at hu
    rw [eo v hva hvd] at hv
    exact hx.2 u v huv k' hu hv
  · ext v
    simp only [mem_blanksOf, mem_insert, mem_erase]
    by_cases hva : v = a
    · subst hva; rw [ea]; simp [had']
    by_cases hvd : v = d
    · subst hvd; rw [ed]; simp
    rw [eo v hva hvd]; simp [hva, hvd]
  · rw [mem_blanksOf, hxd]; simp

/-- Moving the hole along a failing prefix. -/
theorem hard_walk (hd : DegList G univ L) : ∀ (p : List V) (b : V) (x : V → Option C) (r : V),
    (p ++ [b]).IsChain G.Adj → (p ++ [b]).head? = some r → HardP G L x → x r = none →
      Fails G univ L x p →
      HardP G L (shift x (p ++ [b])) ∧
        blanksOf (shift x (p ++ [b])) = insert b ((blanksOf x).erase r) ∧
          b ∉ (blanksOf x).erase r := by
  intro p
  induction p with
  | nil =>
    intro b x r _ hh hx hr _
    have hb : b = r := by simpa using hh
    subst hb
    simp only [List.nil_append, shift_single]
    refine ⟨hx, (insert_erase (mem_blanksOf.mpr hr)).symm, by simp⟩
  | cons a t ih =>
    intro b x r hc hh hx hr hf
    have har : a = r := by simpa using hh
    subst har
    obtain ⟨d, rest, hdr⟩ : ∃ d rest, t ++ [b] = d :: rest := by
      cases t with
      | nil => exact ⟨b, [], rfl⟩
      | cons e t => exact ⟨e, t ++ [b], rfl⟩
    have hc' : (a :: d :: rest).IsChain G.Adj := by
      have : a :: (t ++ [b]) = (a :: t) ++ [b] := rfl
      rw [← hdr, this]; exact hc
    have had : G.Adj a d := (List.isChain_cons_cons.mp hc').1
    have hfa : ¬ Fill G univ L x a := by
      cases t with
      | nil => exact hf
      | cons e t => exact hf.1
    obtain ⟨hx', hb', hdB⟩ := hard_move hd hx hr hfa had
    have hshift : shift x ((a :: t) ++ [b]) = shift (x ∘ Equiv.swap a d) (t ++ [b]) := by
      show shift x (a :: (t ++ [b])) = _
      rw [hdr, shift_cons_cons]
    rw [hshift]
    have hx'd : (x ∘ Equiv.swap a d) d = none := by simp [hr]
    cases t with
    | nil =>
      have hdb : d = b := by simp at hdr; exact hdr.1.symm
      subst hdb
      simp only [List.nil_append, shift_single]
      refine ⟨hx', hb', fun h => hdB (mem_erase.mp h).2⟩
    | cons e t =>
      have hde : e = d := (List.cons_eq_cons.mp hdr).1
      subst hde
      have hft : Fails G univ L (x ∘ Equiv.swap a e) (e :: t) := hf.2
      have hct : ((e :: t) ++ [b]).IsChain G.Adj := by
        rw [hdr]; exact (List.isChain_cons_cons.mp hc').2
      obtain ⟨h1, h2, h3⟩ := ih b (x ∘ Equiv.swap a e) e hct (by simp) hx' hx'd hft
      have hel : (insert e ((blanksOf x).erase a)).erase e = (blanksOf x).erase a :=
        erase_insert (fun h => hdB (mem_erase.mp h).2)
      rw [hb', hel] at h2 h3
      exact ⟨h1, h2, h3⟩

/-- **Repair.** A walk from a blank `r` whose first fillable visit is `j`
yields a hard state with one blank fewer, from which `(w, j)` decodes. -/
theorem repair (hd : DegList G univ L) {x : V → Option C} {r : V} {w : List V} (hx : HardP G L x)
    (hr : x r = none) (hw : w.IsChain G.Adj) (hw0 : w.head? = some r) {j : ℕ}
    (hj : j < w.length) (hf : Fails G univ L x (w.take j))
    (hfill : Fill G univ L (shift x (w.take (j + 1))) w[j]) :
    ∃ y, HardP G L y ∧ blanksOf y = (blanksOf x).erase r ∧ decode y w j = x := by
  have htake : w.take (j + 1) = w.take j ++ [w[j]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hj]; rfl
  have hc : (w.take j ++ [w[j]]).IsChain G.Adj := htake ▸ hw.take _
  have hh : (w.take j ++ [w[j]]).head? = some r := by
    rw [← htake, List.head?_take, if_neg (by omega)]; exact hw0
  obtain ⟨hz, hbz, hnot⟩ := hard_walk hd (w.take j) w[j] x r hc hh hx hr hf
  rw [← htake] at hz hbz
  set z := shift x (w.take (j + 1)) with hzdef
  obtain ⟨k, hk, hfree⟩ := hfill
  have hzj : z w[j] = none := mem_blanksOf.mp (hbz ▸ mem_insert_self _ _)
  refine ⟨Function.update z w[j] (some k), ⟨?_, ?_⟩, ?_, ?_⟩
  · intro v k' hv
    by_cases hvj : v = w[j]
    · subst hvj; rw [Function.update_self] at hv; cases hv; exact hk
    · rw [Function.update_of_ne hvj] at hv; exact hz.1 v k' hv
  · intro u v huv k' hu hv
    by_cases huj : u = w[j]
    · rw [huj] at hu huv
      have hvj : v ≠ w[j] := fun h => huv.ne h.symm
      rw [Function.update_self] at hu; cases hu
      rw [Function.update_of_ne hvj] at hv
      exact hfree v (mem_nbr.mpr ⟨mem_univ v, huv⟩) hv
    by_cases hvj : v = w[j]
    · subst hvj
      rw [Function.update_self] at hv; cases hv
      rw [Function.update_of_ne huj] at hu
      exact hfree u (mem_nbr.mpr ⟨mem_univ u, huv.symm⟩) hu
    rw [Function.update_of_ne huj] at hu
    rw [Function.update_of_ne hvj] at hv
    exact hz.2 u v huv k' hu hv
  · ext v
    simp only [mem_blanksOf]
    by_cases hvj : v = w[j]
    · subst hvj; simp only [Function.update_self, reduceCtorEq, false_iff]
      exact hnot ∘ fun h => by simpa using h
    · rw [Function.update_of_ne hvj, ← mem_blanksOf, hbz, mem_insert]
      simp [hvj]
  · unfold decode
    rw [htake, List.reverse_append]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    have e1 : Function.update (Function.update z w[j] (some k)) w[j] none = z := by
      funext v
      by_cases hv : v = w[j]
      · rw [hv, Function.update_self, hzj]
      · rw [Function.update_of_ne hv, Function.update_of_ne hv]
    simp only [unfill]
    rw [e1]
    have : w[j] :: (w.take j).reverse = (w.take (j + 1)).reverse := by
      rw [htake, List.reverse_append]; rfl
    rw [this, hzdef, shift_shift_reverse]

/-- Trials inside a component have the same outcome in the whole graph. -/
theorem fails_comp_iff {r : V} {x : V → Option C} {w : List V} (hw : ∀ u ∈ w, u ∈ comp G r) :
    Fails G (comp G r) L x w ↔ Fails G univ L x w := by
  rw [fails_iff, fails_iff]
  refine forall_congr' fun j => forall_congr' fun hj => not_congr ?_
  have hu : w[j] ∈ comp G r := hw _ (List.getElem_mem _)
  simp only [Fill, nbr_comp hu]

theorem degList_comp (hd : DegList G univ L) (r : V) : DegList G (comp G r) L := by
  intro v hv
  rw [nbr_comp hv]
  exact hd v (mem_univ v)

/-- **Rotor repair.** In a hard colorable instance with degree lists, every
blank of a hard partial coloring can be repaired by a walk of the rotor
family of its component. -/
theorem rotor_repair (hd : DegList G univ L) (hcol : Colorable G univ L) {x : V → Option C}
    (hx : HardP G L x) {r : V} (hr : x r = none) :
    ∃ w ∈ rotorWalks G (comp G r) r, ∃ j < w.length, ∃ y, HardP G L y ∧
      blanksOf y = (blanksOf x).erase r ∧ decode y w j = x := by
  obtain ⟨w, hwmem, hnf⟩ := rotor_lemma (connIn_comp r) (self_mem_comp r) (degList_comp hd r)
    (colorable_mono hcol (subset_univ _)) x
  obtain ⟨⟨b, hwalk⟩, -⟩ := rotorWalks_walk (connIn_comp r) (self_mem_comp r) w hwmem
  rw [fails_comp_iff hwalk.2.2.2] at hnf
  obtain ⟨j, hj, hf, hfill⟩ := exists_fill_of_not_fails hnf
  obtain ⟨y, hy, hby, hdec⟩ := repair hd hx hr hwalk.2.2.1 hwalk.1 hj hf hfill
  exact ⟨w, hwmem, j, hj, y, hy, hby, hdec⟩

end Potts.Rotor
