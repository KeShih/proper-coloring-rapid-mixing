import Endpoint.External.MeetingWalk

/-! # The opposite lift `X†`: construction, legality and recovery

Let `x` be an original colouring in which the sites of the tree `T` use the
pair `{a, b}`. The boundary users `B_T` (users of the pair outside `T`
adjacent to `T`) are recoloured off the pair in the order of the list `l`,
each from its admissible colours (`clearChoices`). The result `X_c` seals
`T`, so its inversion `X† = X_c^T` is proper. Restoring the old colours on
`B_T` (two choices per site) and inverting `T` recovers `x`.
-/

open Finset ColoringFiveQuarters

namespace Endpoint.External.Route

variable {W C : Type*} [Fintype W] [DecidableEq W] [DecidableEq C] {G : SimpleGraph W}
  [DecidableRel G.Adj] {L : W → Finset C}

/-- The colouring `X_c`: the sites of `l` carry their new colours. -/
def cleared (l : List W) (c x : W → C) : W → C := overwrite l.toFinset c x

/-- The opposite lift `X† = X_c^T`. -/
def opposite (a b : C) (T : Finset W) (l : List W) (c x : W → C) : W → C :=
  pairFlip a b T (cleared l c x)

/-- Inputs of the opposite lift: `T` uses the pair, both names are listed on
`T`, `l` lists the boundary users `B_T` without repetition, and the new colours
avoid the pair and are drawn legally in the order of `l`. -/
structure OppositeInput (G : SimpleGraph W) [DecidableRel G.Adj] (L : W → Finset C)
    (a b : C) (T : Finset W) (l : List W) (c x : W → C) : Prop where
  proper : x ∈ Ω G L
  ne : a ≠ b
  uses : ∀ v ∈ T, x v = a ∨ x v = b
  lists : ∀ v ∈ T, a ∈ L v ∧ b ∈ L v
  nodup : l.Nodup
  boundary : l.toFinset = pairBoundary G a b T x
  off : ∀ s ∈ l, c s ≠ a ∧ c s ≠ b
  legal : SeqLegal G L l c x

/-- The admissible new colours at a boundary site `s`: colours legal at `s`
in `x`, off the pair, not forbidden by earlier reports, and different from
the new colours `prev` of previously recoloured neighbours. -/
def clearChoices (G : SimpleGraph W) [DecidableRel G.Adj] (L : W → Finset C) (a b : C)
    (x : W → C) (forbid prev : Finset C) (s : W) : Finset C :=
  avail G L x s \ ({a, b} ∪ forbid ∪ prev)

/-- New colours of the neighbours of `l[k]` recoloured before step `k`. -/
def earlierColors (G : SimpleGraph W) [DecidableRel G.Adj] (l : List W) (c : W → C) (k : ℕ)
    (s : W) : Finset C :=
  ((l.take k).toFinset.filter fun w => G.Adj s w).image c

omit [DecidableEq W] in
/-- Each draw has at least `|legal| - 2 - |forbid| - |prev|` choices. -/
theorem clearChoices_card (a b : C) (x : W → C) (forbid prev : Finset C) (s : W) :
    (avail G L x s).card ≤ (clearChoices G L a b x forbid prev s).card + 2 + forbid.card +
      prev.card := by
  unfold clearChoices
  have h1 := card_le_card_sdiff_add_card (s := avail G L x s) (t := {a, b} ∪ forbid ∪ prev)
  have h2 : ({a, b} ∪ forbid ∪ prev).card ≤ 2 + forbid.card + prev.card := by
    refine (card_union_le _ _).trans ?_
    have h3 := card_union_le ({a, b} : Finset C) forbid
    have h4 : ({a, b} : Finset C).card ≤ 2 := card_le_two
    omega
  omega

omit [DecidableEq W] in
/-- With at least `2A` legal colours, at most `A` forbidden colours and few
earlier neighbours, at least `A / 2` choices remain. -/
theorem clearChoices_half {a b : C} {x : W → C} {forbid prev : Finset C} {s : W} {A : ℕ}
    (hlegal : 2 * A ≤ (avail G L x s).card) (hforbid : forbid.card ≤ A)
    (hprev : 2 * (prev.card + 2) ≤ A) :
    A / 2 ≤ (clearChoices G L a b x forbid prev s).card := by
  have h := clearChoices_card (G := G) (L := L) a b x forbid prev s
  omega

/-- Colours drawn from the admissible sets give a legal sequential recolouring
off the pair. -/
theorem seqLegal_of_choices {a b : C} {l : List W} (_hl : l.Nodup) {c x : W → C}
    (forbid : W → Finset C)
    (hc : ∀ k (hk : k < l.length), c (l[k]'hk) ∈
      clearChoices G L a b x (forbid (l[k]'hk)) (earlierColors G l c k (l[k]'hk)) (l[k]'hk)) :
    SeqLegal G L l c x ∧ ∀ s ∈ l, c s ≠ a ∧ c s ≠ b := by
  refine ⟨fun k hk => ?_, fun s hs => ?_⟩
  · have hm := hc k hk
    simp only [clearChoices, mem_sdiff, mem_union, not_or] at hm
    obtain ⟨hav, ⟨-, -⟩, hprev⟩ := hm
    rw [avail, mem_filter] at hav
    refine ⟨hav.1, fun w hw => ?_⟩
    unfold seqRecolor
    by_cases hwk : w ∈ (l.take k).toFinset
    · rw [overwrite_of_mem hwk]
      intro heq
      apply hprev
      rw [earlierColors, mem_image]
      exact ⟨w, mem_filter.mpr ⟨hwk, hw⟩, heq⟩
    · rw [overwrite_of_not_mem hwk]
      exact hav.2 w hw
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hs
    have hm := hc k hk
    simp only [clearChoices, mem_sdiff, mem_union, mem_insert, mem_singleton, not_or] at hm
    exact ⟨hm.2.1.1.1, hm.2.1.1.2⟩

omit [Fintype W] [DecidableEq C] in
theorem cleared_eq (l : List W) (c x : W → C) : seqRecolor l c x l.length = cleared l c x := by
  simp [seqRecolor, cleared]

theorem cleared_mem {a b : C} {T : Finset W} {l : List W} {c x : W → C}
    (h : OppositeInput G L a b T l c x) : cleared l c x ∈ Ω G L := by
  rw [← cleared_eq]
  exact seqRecolor_mem h.nodup h.proper h.legal _

private lemma OppositeInput.mem_l {a b : C} {T : Finset W} {l : List W} {c x : W → C}
    (h : OppositeInput G L a b T l c x) {v : W} :
    v ∈ l ↔ v ∉ T ∧ (x v = a ∨ x v = b) ∧ ∃ u ∈ T, G.Adj u v := by
  rw [← List.mem_toFinset, h.boundary, mem_pairBoundary]

private lemma OppositeInput.not_mem_l {a b : C} {T : Finset W} {l : List W} {c x : W → C}
    (h : OppositeInput G L a b T l c x) {v : W} (hv : v ∈ T) : v ∉ l := fun hl =>
  (h.mem_l.mp hl).1 hv

omit [Fintype W] [DecidableEq C] in
private lemma cleared_of_mem {l : List W} {c x : W → C} {v : W} (hv : v ∈ l) :
    cleared l c x v = c v := by
  simp [cleared, overwrite, hv]

omit [Fintype W] [DecidableEq C] in
private lemma cleared_of_not_mem {l : List W} {c x : W → C} {v : W} (hv : v ∉ l) :
    cleared l c x v = x v := by
  simp [cleared, overwrite, hv]

/-- Clearing the boundary seals the tree. -/
theorem cleared_sealed {a b : C} {T : Finset W} {l : List W} {c x : W → C}
    (h : OppositeInput G L a b T l c x) : Sealed G a b T (cleared l c x) := by
  refine ⟨fun v hv => ?_, fun v hv w hw hvw => ?_⟩
  · rw [cleared_of_not_mem (h.not_mem_l hv)]
    exact h.uses v hv
  · by_cases hwl : w ∈ l
    · rw [cleared_of_mem hwl]
      exact h.off w hwl
    · rw [cleared_of_not_mem hwl]
      refine ⟨fun hwa => hwl (h.mem_l.mpr ⟨hw, Or.inl hwa, v, hv, hvw⟩),
        fun hwb => hwl (h.mem_l.mpr ⟨hw, Or.inr hwb, v, hv, hvw⟩)⟩

/-- The opposite lift is a proper colouring. -/
theorem opposite_mem {a b : C} {T : Finset W} {l : List W} {c x : W → C}
    (h : OppositeInput G L a b T l c x) : opposite a b T l c x ∈ Ω G L := by
  exact pairFlip_mem (cleared_mem h) (cleared_sealed h) h.lists

theorem opposite_on_tree {a b : C} {T : Finset W} {l : List W} {c x : W → C}
    (h : OppositeInput G L a b T l c x) {v : W} (hv : v ∈ T) :
    opposite a b T l c x v = Equiv.swap a b (x v) := by
  rw [opposite, pairFlip_of_mem hv, cleared_of_not_mem (h.not_mem_l hv)]

theorem opposite_on_boundary {a b : C} {T : Finset W} {l : List W} {c x : W → C}
    (h : OppositeInput G L a b T l c x) {v : W} (hv : v ∈ l) :
    opposite a b T l c x v = c v := by
  have hT : v ∉ T := (h.mem_l.mp hv).1
  rw [opposite, pairFlip_of_not_mem hT, cleared_of_mem hv]

omit [Fintype W] in
/-- Off the tree and the boundary the opposite lift agrees with `x`. -/
theorem opposite_off {a b : C} {T : Finset W} {l : List W} {c x : W → C}
    {v : W} (hT : v ∉ T) (hl : v ∉ l) : opposite a b T l c x v = x v := by
  rw [opposite, pairFlip_of_not_mem hT, cleared_of_not_mem hl]

/-- Off the boundary, `X†` agrees with the inversion `x^T`: the residual
colouring of the opposite lift is the inverted residual colouring. -/
theorem opposite_eq_flip_off {a b : C} {T : Finset W} {l : List W} {c x : W → C}
    (_h : OppositeInput G L a b T l c x) {v : W} (hv : v ∉ l) :
    opposite a b T l c x v = pairFlip a b T x v := by
  by_cases hT : v ∈ T
  · rw [opposite, pairFlip_of_mem hT, pairFlip_of_mem hT, cleared_of_not_mem hv]
  · rw [opposite, pairFlip_of_not_mem hT, pairFlip_of_not_mem hT, cleared_of_not_mem hv]

/-- The two binary choices of an old colour on the boundary. -/
def oldBit (a : C) (x : W → C) (v : W) : Bool := decide (x v = a)

/-- Restore the old colours on `B` (`a` for `true`, `b` for `false`) and invert `T`. -/
def restore (a b : C) (T B : Finset W) (old : W → Bool) (y : W → C) : W → C :=
  overwrite B (fun v => if old v then a else b) (pairFlip a b T y)

/-- Restoring the old colours and inverting `T` recovers the original lift. -/
theorem restore_opposite {a b : C} {T : Finset W} {l : List W} {c x : W → C}
    (h : OppositeInput G L a b T l c x) :
    restore a b T l.toFinset (oldBit a x) (opposite a b T l c x) = x := by
  funext v
  by_cases hv : v ∈ l
  · rw [restore, overwrite_of_mem (List.mem_toFinset.mpr hv), oldBit]
    rcases (h.mem_l.mp hv).2.1 with hva | hvb
    · simp [hva]
    · have hne : b ≠ a := fun e => h.ne e.symm
      simp [hvb, hne]
  · rw [restore, overwrite_of_not_mem (by simpa using hv), opposite, pairFlip_pairFlip,
      cleared_of_not_mem hv]

/-- For a fixed tree, the opposite lift, the moved set and the old binary
colours determine the original lift. -/
theorem opposite_decode {a b : C} {T : Finset W} {l l' : List W} {c c' x x' : W → C}
    (h : OppositeInput G L a b T l c x) (h' : OppositeInput G L a b T l' c' x')
    (hB : l.toFinset = l'.toFinset) (hold : ∀ v ∈ l, oldBit a x v = oldBit a x' v)
    (he : opposite a b T l c x = opposite a b T l' c' x') : x = x' := by
  rw [← restore_opposite h, ← restore_opposite h', he, ← hB]
  funext v
  by_cases hv : v ∈ l.toFinset
  · rw [restore, restore, overwrite_of_mem hv, overwrite_of_mem hv,
      hold v (List.mem_toFinset.mp hv)]
  · rw [restore, restore, overwrite_of_not_mem hv, overwrite_of_not_mem hv]

/-- The moved boundary lies in the neighbourhood of the tree. -/
theorem boundary_subset_nbhd {a b : C} {T : Finset W} {l : List W} {c x : W → C}
    (h : OppositeInput G L a b T l c x) : l.toFinset ⊆ nbhd G T := by
  rw [h.boundary]
  exact pairBoundary_subset_nbhd a b T x

/-- The prefix of the first path, from `x` to `X_c`, is a walk. -/
theorem clear_walk {β : Type*} {part : β → Finset W} {owner : W → β}
    (hown : ∀ v, v ∈ part (owner v)) {a b : C} {T : Finset W} {l : List W} {c x : W → C}
    (h : OppositeInput G L a b T l c x) (b₀ : β) :
    IsWalk G L part (seqRecolor l c x) l.length (listBlock owner l b₀) ∧
      seqRecolor l c x 0 = x ∧ seqRecolor l c x l.length = cleared l c x := by
  exact ⟨IsWalk.seqRecolor hown h.nodup h.proper h.legal b₀, seqRecolor_zero l c x,
    cleared_eq l c x⟩

end Endpoint.External.Route
