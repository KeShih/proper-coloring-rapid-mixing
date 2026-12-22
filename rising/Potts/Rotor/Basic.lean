import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Option
import Mathlib.Data.List.Rotate
import Mathlib.GroupTheory.Perm.Basic

/-! # Hole walks for degree lists: basic definitions

We work with a fixed finite simple graph `G` and an *active set* `U` of
vertices (the induced graph `G[U]`). Lists are `L : V → Finset C`. A state
is a map `x : V → Option C`, where `none` is a (private) blank.

A *hole walk* along a list of vertices `w = [w₀, w₁, …, wₘ]` starts with
the hole at `w₀`. At the current vertex `wₜ` it first tries a legal fill
(`Fill`): a list color not carried by any neighbour in `U`. If there is
none, the label of `wₜ₊₁` is moved to `wₜ`, and the hole moves to `wₜ₊₁`.
We implement the move as the transposition of the two labels, so the
state after `t` moves is `x ∘ pathPerm (w.take (t+1))` (`shift`). The
transposition agrees with the move when the current vertex carries the
hole; using it in general makes every state a relabelling of `x`, and
lets us state the rotor lemma for arbitrary initial states.

`Fails x w` says that no fill is legal at any visit of the walk
(including the last vertex). Reversibility is `shift_shift_reverse`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace Potts.Rotor

variable {V : Type*} [Fintype V] [DecidableEq V] {C : Type*} [DecidableEq C]

section Defs

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Neighbours of `v` inside `U`. -/
def nbr (U : Finset V) (v : V) : Finset V := U.filter (G.Adj v)

/-- The degree-list condition `|L v| ≥ deg_{G[U]} v` on `U`. -/
def DegList (U : Finset V) (L : V → Finset C) : Prop :=
  ∀ v ∈ U, (nbr G U v).card ≤ (L v).card

/-- The induced graph `G[U]` has a proper `L`-coloring. -/
def Colorable (U : Finset V) (L : V → Finset C) : Prop :=
  ∃ σ : V → C, (∀ v ∈ U, σ v ∈ L v) ∧ ∀ u ∈ U, ∀ v ∈ U, G.Adj u v → σ u ≠ σ v

/-- A legal fill at `h`: a color of `L h` carried by no neighbour of `h` in `U`. -/
def Fill (U : Finset V) (L : V → Finset C) (x : V → Option C) (h : V) : Prop :=
  ∃ c ∈ L h, ∀ u ∈ nbr G U h, x u ≠ some c

end Defs

/-- The product of the transpositions along consecutive pairs of a list. -/
def pathPerm : List V → Equiv.Perm V
  | [] => 1
  | [_] => 1
  | a :: b :: t => Equiv.swap a b * pathPerm (b :: t)

/-- The state after moving the hole along all edges of `p`. -/
def shift {α : Type*} (x : V → α) (p : List V) : V → α := x ∘ pathPerm p

section Fails

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- No visit of the walk admits a legal fill. -/
def Fails (U : Finset V) (L : V → Finset C) : (V → Option C) → List V → Prop
  | _, [] => True
  | x, [a] => ¬ Fill G U L x a
  | x, a :: b :: t => ¬ Fill G U L x a ∧ Fails U L (x ∘ Equiv.swap a b) (b :: t)

end Fails

/-! ### The permutation of a walk -/

section Perm

variable {α : Type*}

@[simp] theorem pathPerm_nil : pathPerm ([] : List V) = 1 := rfl

@[simp] theorem pathPerm_single (a : V) : pathPerm [a] = 1 := rfl

theorem pathPerm_cons_cons (a b : V) (t : List V) :
    pathPerm (a :: b :: t) = Equiv.swap a b * pathPerm (b :: t) := rfl

@[simp] theorem shift_nil (x : V → α) : shift x [] = x := rfl

@[simp] theorem shift_single (x : V → α) (a : V) : shift x [a] = x := rfl

theorem shift_cons_cons (x : V → α) (a b : V) (t : List V) :
    shift x (a :: b :: t) = shift (x ∘ Equiv.swap a b) (b :: t) := by
  simp only [shift, pathPerm_cons_cons, Equiv.Perm.coe_mul]
  rfl

theorem pathPerm_apply_of_notMem {p : List V} {u : V} (hu : u ∉ p) : pathPerm p u = u := by
  induction p with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t =>
      have hua : u ≠ a := fun h => hu (h ▸ List.mem_cons_self ..)
      have hut : u ∉ b :: t := fun h => hu (List.mem_cons_of_mem _ h)
      have hub : u ≠ b := fun h => hut (h ▸ List.mem_cons_self ..)
      rw [pathPerm_cons_cons, Equiv.Perm.mul_apply, ih hut, Equiv.swap_apply_of_ne_of_ne hua hub]

theorem shift_apply_of_notMem (x : V → α) {p : List V} {u : V} (hu : u ∉ p) :
    shift x p u = x u := by
  simp [shift, pathPerm_apply_of_notMem hu]

/-- The token at the end of a walk is the initial token at its start. -/
theorem pathPerm_getLast (p : List V) (hp : p ≠ []) : pathPerm p (p.getLast hp) = p.head hp := by
  induction p with
  | nil => exact (hp rfl).elim
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t =>
      rw [pathPerm_cons_cons, Equiv.Perm.mul_apply, List.getLast_cons (List.cons_ne_nil _ _),
        ih (List.cons_ne_nil _ _)]
      simp

theorem shift_getLast (x : V → α) (p : List V) (hp : p ≠ []) :
    shift x p (p.getLast hp) = x (p.head hp) := by
  simp [shift, pathPerm_getLast p hp]

theorem pathPerm_append (p : List V) (b : V) (q : List V) :
    pathPerm (p ++ b :: q) = pathPerm (p ++ [b]) * pathPerm (b :: q) := by
  induction p with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp [pathPerm_cons_cons]
    | cons d t =>
      simp only [List.cons_append] at ih ⊢
      rw [pathPerm_cons_cons, ih, pathPerm_cons_cons, mul_assoc]

theorem shift_append (x : V → α) (p : List V) (b : V) (q : List V) :
    shift x (p ++ b :: q) = shift (shift x (p ++ [b])) (b :: q) := by
  unfold shift
  rw [pathPerm_append, Equiv.Perm.coe_mul]
  rfl

/-- Concatenation of a walk ending at `b` with a walk starting at `b`. -/
theorem shift_append' (x : V → α) {p q : List V} {b : V} (hp : p.getLast? = some b)
    (hq : q.head? = some b) : shift x (p ++ q.tail) = shift (shift x p) q := by
  obtain ⟨p0, rfl⟩ : ∃ p0, p = p0 ++ [b] := by
    rcases List.eq_nil_or_concat p with h | ⟨L, c, h⟩
    · simp [h] at hp
    · subst h
      simp at hp
      exact ⟨L, by rw [hp, List.concat_eq_append]⟩
  cases q with
  | nil => simp at hq
  | cons d q =>
    simp only [List.head?_cons, Option.some.injEq] at hq
    subst hq
    simp only [List.tail_cons, List.append_assoc, List.singleton_append]
    exact shift_append x p0 d q

theorem pathPerm_mul_reverse (p : List V) : pathPerm p * pathPerm p.reverse = 1 := by
  induction p with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons d t =>
      have h1 : (a :: d :: t).reverse = t.reverse ++ d :: [a] := by simp
      rw [h1, pathPerm_append, pathPerm_cons_cons]
      have h2 : t.reverse ++ [d] = (d :: t).reverse := by simp
      rw [h2, pathPerm_cons_cons, pathPerm_single, mul_one]
      calc Equiv.swap a d * pathPerm (d :: t) * (pathPerm (d :: t).reverse * Equiv.swap d a)
          = Equiv.swap a d * (pathPerm (d :: t) * pathPerm (d :: t).reverse) * Equiv.swap d a := by
            simp only [mul_assoc]
        _ = 1 := by rw [ih, mul_one, Equiv.swap_comm, Equiv.swap_mul_self]

/-- Reversibility: undoing the moves in reverse order restores the state. -/
theorem shift_shift_reverse (x : V → α) (p : List V) : shift (shift x p) p.reverse = x := by
  simp only [shift]
  ext v
  have := congrArg (fun σ : Equiv.Perm V => σ v) (pathPerm_mul_reverse p)
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply] at this
  simp [this]

/-- On a walk without repeated vertices, each vertex receives the next token. -/
theorem pathPerm_getElem {p : List V} (hp : p.Nodup) (k : ℕ) (hk : k + 1 < p.length) :
    pathPerm p p[k] = p[k + 1] := by
  induction p generalizing k with
  | nil => simp at hk
  | cons a t ih =>
    cases t with
    | nil => simp at hk
    | cons b t =>
      have hnd := List.nodup_cons.mp hp
      rw [pathPerm_cons_cons, Equiv.Perm.mul_apply]
      cases k with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        rw [pathPerm_apply_of_notMem hnd.1, Equiv.swap_apply_left]
      | succ k =>
        simp only [List.getElem_cons_succ]
        have hk' : k + 1 < (b :: t).length := by simpa using hk
        rw [ih hnd.2 k hk']
        apply Equiv.swap_apply_of_ne_of_ne
        · intro h
          apply hnd.1
          rw [← h]
          exact List.getElem_mem _
        · intro h
          have hnd2 := List.nodup_cons.mp hnd.2
          apply hnd2.1
          have hkt : k < t.length := by simp at hk'; omega
          have : (b :: t)[k + 1] = t[k]'hkt := rfl
          rw [← h, this]
          exact List.getElem_mem _

theorem shift_getElem (x : V → α) {p : List V} (hp : p.Nodup) (k : ℕ) (hk : k + 1 < p.length) :
    shift x p p[k] = x p[k + 1] := by
  simp [shift, pathPerm_getElem hp k hk]

theorem shift_getElem_last (x : V → α) {p : List V} (k : ℕ) (hk : k + 1 = p.length) :
    shift x p (p[k]'(by omega)) = x (p[0]'(by omega)) := by
  have hp : p ≠ [] := by rintro rfl; simp at hk
  have h1 : p[k] = p.getLast hp := by
    rw [List.getLast_eq_getElem]
    congr 1
    omega
  rw [h1, shift_getLast, List.head_eq_getElem]

theorem pathPerm_mem {p : List V} {u : V} (hu : u ∈ p) : pathPerm p u ∈ p := by
  by_contra h
  have h2 := pathPerm_apply_of_notMem h
  have : u = pathPerm p u := (pathPerm p).injective h2.symm
  exact h (this ▸ hu)

/-- Two states agreeing off a set still agree off it after a walk avoiding it. -/
theorem shift_agree (x y : V → α) {p : List V} {D : V → Prop} (hp : ∀ u ∈ p, ¬ D u)
    (hxy : ∀ u, ¬ D u → x u = y u) : ∀ u, ¬ D u → shift x p u = shift y p u := by
  intro u hu
  by_cases hup : u ∈ p
  · exact hxy _ (hp _ (pathPerm_mem hup))
  · rw [shift_apply_of_notMem x hup, shift_apply_of_notMem y hup]
    exact hxy u hu

end Perm

/-! ### Failing walks -/

section FailsLemmas

variable {G : SimpleGraph V} [DecidableRel G.Adj] {U : Finset V} {L : V → Finset C}

theorem fails_iff (x : V → Option C) (w : List V) :
    Fails G U L x w ↔ ∀ j (hj : j < w.length), ¬ Fill G U L (shift x (w.take (j + 1))) w[j] := by
  induction w generalizing x with
  | nil => simp [Fails]
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [Fails, List.length_cons, List.length_nil]
      constructor
      · intro h j hj
        obtain rfl : j = 0 := by omega
        exact h
      · intro h
        exact h 0 (by simp)
    | cons b t =>
      simp only [Fails]
      rw [ih]
      constructor
      · rintro ⟨h0, h1⟩ j hj
        cases j with
        | zero => exact h0
        | succ j =>
          have := h1 j (by simpa using hj)
          simpa [List.take_succ_cons, shift_cons_cons] using this
      · intro h
        refine ⟨h 0 (by simp), fun j hj => ?_⟩
        have := h (j + 1) (by simpa using hj)
        simpa [List.take_succ_cons, shift_cons_cons] using this

theorem fails_take {x : V → Option C} {w : List V} (h : Fails G U L x w) (n : ℕ) :
    Fails G U L x (w.take n) := by
  rw [fails_iff] at h ⊢
  intro j hj
  have hj' : j < w.length := by simp at hj; omega
  have hjn : j < n := by simp at hj; omega
  have e1 : (w.take n).take (j + 1) = w.take (j + 1) := by
    rw [List.take_take]; congr 1; omega
  have e2 : (w.take n)[j] = w[j] := List.getElem_take
  rw [e1, e2]
  exact h j hj'

theorem fails_append_single (x : V → Option C) (p : List V) (b : V) (q : List V) :
    Fails G U L x (p ++ b :: q) ↔
      Fails G U L x (p ++ [b]) ∧ Fails G U L (shift x (p ++ [b])) (b :: q) := by
  have key : ∀ (y : V → Option C) (q : List V), Fails G U L y (b :: q) → ¬ Fill G U L y b := by
    intro y q h
    cases q with
    | nil => exact h
    | cons _ _ => exact h.1
  induction p generalizing x with
  | nil =>
    simp only [List.nil_append, shift_single]
    exact ⟨fun h => ⟨key x q h, h⟩, fun h => h.2⟩
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.nil_append, List.cons_append, Fails, shift_cons_cons, shift_single]
      exact ⟨fun h => ⟨⟨h.1, key _ q h.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    | cons d t =>
      have e1 : (a :: d :: t) ++ b :: q = a :: d :: (t ++ b :: q) := rfl
      have e2 : (a :: d :: t) ++ [b] = a :: d :: (t ++ [b]) := rfl
      rw [e1, e2]
      show (¬ Fill G U L x a ∧ Fails G U L (x ∘ Equiv.swap a d) (d :: (t ++ b :: q))) ↔
        (¬ Fill G U L x a ∧ Fails G U L (x ∘ Equiv.swap a d) (d :: (t ++ [b]))) ∧
          Fails G U L (shift x (a :: d :: (t ++ [b]))) (b :: q)
      have := ih (x ∘ Equiv.swap a d)
      simp only [List.cons_append] at this
      rw [shift_cons_cons]
      constructor
      · rintro ⟨h0, h1⟩
        exact ⟨⟨h0, (this.mp h1).1⟩, (this.mp h1).2⟩
      · rintro ⟨⟨h0, h1⟩, h2⟩
        exact ⟨h0, this.mpr ⟨h1, h2⟩⟩

/-- Failing a concatenation is failing both pieces. -/
theorem fails_append (x : V → Option C) {p q : List V} {b : V} (hp : p.getLast? = some b)
    (hq : q.head? = some b) :
    Fails G U L x (p ++ q.tail) ↔ Fails G U L x p ∧ Fails G U L (shift x p) q := by
  obtain ⟨p0, rfl⟩ : ∃ p0, p = p0 ++ [b] := by
    rcases List.eq_nil_or_concat p with h | ⟨L, c, h⟩
    · simp [h] at hp
    · subst h
      simp at hp
      exact ⟨L, by rw [hp, List.concat_eq_append]⟩
  cases q with
  | nil => simp at hq
  | cons d q =>
    simp only [List.head?_cons, Option.some.injEq] at hq
    subst hq
    simp only [List.tail_cons, List.append_assoc, List.singleton_append]
    exact fails_append_single x p0 d q

/-- A walk that does not fail has a first fillable visit. -/
theorem exists_fill_of_not_fails {x : V → Option C} {w : List V} (h : ¬ Fails G U L x w) :
    ∃ j, ∃ hj : j < w.length, Fails G U L x (w.take j) ∧
      Fill G U L (shift x (w.take (j + 1))) w[j] := by
  classical
  rw [fails_iff] at h
  push Not at h
  have hex : ∃ j, ∃ hj : j < w.length, Fill G U L (shift x (w.take (j + 1))) w[j] := h
  let j := Nat.find hex
  obtain ⟨hj, hfill⟩ := Nat.find_spec hex
  refine ⟨j, hj, ?_, hfill⟩
  rw [fails_iff]
  intro t ht
  have htj : t < j := by simp at ht; omega
  have htw : t < w.length := by omega
  have e1 : (w.take j).take (t + 1) = w.take (t + 1) := by
    rw [List.take_take]; congr 1; omega
  have e2 : (w.take j)[t] = w[t] := List.getElem_take
  rw [e1, e2]
  intro hf
  exact Nat.find_min hex htj ⟨htw, hf⟩

end FailsLemmas

/-! ### Saturation -/

section Saturation

variable {G : SimpleGraph V} [DecidableRel G.Adj] {U : Finset V} {L : V → Finset C}

/-- **Saturation.** Without a legal fill at a vertex satisfying the degree
condition, the neighbours carry pairwise distinct public colors which
exhaust its list. -/
theorem sat {z : V → Option C} {h : V} (hd : (nbr G U h).card ≤ (L h).card)
    (hf : ¬ Fill G U L z h) :
    (nbr G U h).image z = (L h).image some ∧ Set.InjOn z (nbr G U h) := by
  have hsub : (L h).image some ⊆ (nbr G U h).image z := by
    intro o ho
    obtain ⟨c, hc, rfl⟩ := mem_image.mp ho
    by_contra hn
    exact hf ⟨c, hc, fun u hu he => hn (mem_image.mpr ⟨u, hu, he⟩)⟩
  have hcard : ((L h).image some).card = (L h).card :=
    card_image_of_injective _ (Option.some_injective _)
  have heq : (L h).image some = (nbr G U h).image z :=
    eq_of_subset_of_card_le hsub (by rw [hcard]; exact card_image_le.trans hd)
  refine ⟨heq.symm, ?_⟩
  rw [← card_image_iff]
  apply le_antisymm card_image_le
  rw [← heq, hcard]
  exact hd

theorem sat_mem {z : V → Option C} {h u : V} (hd : (nbr G U h).card ≤ (L h).card)
    (hf : ¬ Fill G U L z h) (hu : u ∈ nbr G U h) : ∃ c ∈ L h, z u = some c := by
  have h1 : z u ∈ (L h).image some := (sat hd hf).1 ▸ mem_image_of_mem z hu
  obtain ⟨c, hc, he⟩ := mem_image.mp h1
  exact ⟨c, hc, he.symm⟩

theorem not_fill_iff {z : V → Option C} {h : V} :
    ¬ Fill G U L z h ↔ ∀ c ∈ L h, ∃ u ∈ nbr G U h, z u = some c := by
  constructor
  · intro hf c hc
    by_contra hn
    push Not at hn
    exact hf ⟨c, hc, fun u hu he => hn u hu he⟩
  · rintro h ⟨c, hc, hf⟩
    obtain ⟨u, hu, he⟩ := h c hc
    exact hf u hu he

theorem mem_nbr {v u : V} : u ∈ nbr G U v ↔ u ∈ U ∧ G.Adj v u := by
  simp [nbr]

end Saturation

/-! ### Gluing uncolorable pieces at a vertex -/

theorem not_colorable_glue {G : SimpleGraph V} [DecidableRel G.Adj] {U U1 U2 : Finset V} {c : V}
    {L L1 L2 : V → Finset C} (h1 : U1 ⊆ U) (h2 : U2 ⊆ U) (hc1 : c ∈ U1)
    (hL1 : ∀ v ∈ U1, v ≠ c → L1 v = L v) (hL2 : ∀ v ∈ U2, v ≠ c → L2 v = L v)
    (hLc : L c ⊆ L1 c ∪ L2 c) (n1 : ¬ Colorable G U1 L1) (n2 : ¬ Colorable G U2 L2) :
    ¬ Colorable G U L := by
  rintro ⟨σ, hσL, hσp⟩
  rcases mem_union.mp (hLc (hσL c (h1 hc1))) with hc | hc
  · refine n1 ⟨σ, fun v hv => ?_, fun u hu v hv => hσp u (h1 hu) v (h1 hv)⟩
    by_cases hvc : v = c
    · exact hvc ▸ hc
    · rw [hL1 v hv hvc]; exact hσL v (h1 hv)
  · refine n2 ⟨σ, fun v hv => ?_, fun u hu v hv => hσp u (h2 hu) v (h2 hv)⟩
    by_cases hvc : v = c
    · exact hvc ▸ hc
    · rw [hL2 v hv hvc]; exact hσL v (h2 hv)

end Potts.Rotor
