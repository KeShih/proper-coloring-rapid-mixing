import Proofs.EstWalk

/-!
# Est: the target-color argument (§10, first paragraph of the proof of `count:repair`)

Fix a proper list coloring `y` of `C`.  Start with a blank at `r` and arbitrary values
elsewhere (conflicts allowed).  At a blocked blank `v` move the blank to a neighbour carrying
`y_v`; this gives `v` its target color.  Every vertex left behind keeps its target color, so the
next vertex is new by propriety of `y`, and a fill is reached within `|C|` visits.

`exists_success`: for every assignment there is a walk from `r` inside `C`, with fewer than `|C|`
steps, along which the blank is blocked at every proper prefix and unblocked at the end.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Est

variable {n : ℕ}

/-- The walk `l` succeeds on `X`: the blank is blocked at every proper prefix and can be
filled at the end. -/
def success (nb : Fin n → Finset (Fin n)) (Lst : Fin n → Finset ℕ) (X : Fin n → ℕ)
    (r : Fin n) (l : List (Fin n)) : Prop :=
  (∀ k < l.length, blockedAt nb Lst (cfg X r (l.take k)) (wend r (l.take k))) ∧
    ¬ blockedAt nb Lst (cfg X r l) (wend r l)

theorem nodup_length_le_card {C : Finset (Fin n)} {l : List (Fin n)} (hnd : l.Nodup)
    (hl : ∀ x ∈ l, x ∈ C) : l.length ≤ C.card := by
  rw [← List.toFinset_card_of_nodup hnd]
  exact Finset.card_le_card (fun x hx => hl x (List.mem_toFinset.mp hx))

/-- **The target-color argument.** -/
theorem exists_success {nb : Fin n → Finset (Fin n)} {Lst : Fin n → Finset ℕ}
    {C : Finset (Fin n)} (hirr : ∀ i, i ∉ nb i) (hclos : ∀ v ∈ C, nb v ⊆ C)
    {r : Fin n} (hr : r ∈ C) {y : Fin n → ℕ} (hyL : ∀ v ∈ C, y v ∈ Lst v)
    (hyP : ∀ v ∈ C, ∀ j ∈ nb v, y v ≠ y j) (X : Fin n → ℕ) :
    ∃ l, l.length < C.card ∧ IsWalk nb C r l ∧ success nb Lst X r l := by
  have key : ∀ m : ℕ,
      (∃ l, l.length < C.card ∧ IsWalk nb C r l ∧ success nb Lst X r l) ∨
      (∃ l : List (Fin n), l.length = m ∧ IsWalk nb C r l ∧ (r :: l).Nodup ∧
        (∀ k ≤ m, blockedAt nb Lst (cfg X r (l.take k)) (wend r (l.take k))) ∧
        (∀ i ∈ r :: l, i ≠ wend r l → cfg X r l i = y i)) := by
    intro m
    induction m with
    | zero =>
      by_cases hb : blockedAt nb Lst X r
      · right
        refine ⟨[], rfl, isWalk_nil nb C r, List.nodup_singleton r, ?_, ?_⟩
        · intro k _
          simpa using hb
        · intro i hi hne
          rw [List.mem_singleton] at hi
          exact absurd hi hne
      · left
        refine ⟨[], ?_, isWalk_nil nb C r, ?_, ?_⟩
        · exact Finset.card_pos.mpr ⟨r, hr⟩
        · intro k hk
          exact absurd hk (Nat.not_lt_zero k)
        · simpa using hb
    | succ m ih =>
      rcases ih with h | ⟨l, hlen, hw, hnd, hblk, htgt⟩
      · exact Or.inl h
      · have hvC : wend r l ∈ C := wend_mem hr hw.1
        have hbv : blockedAt nb Lst (cfg X r l) (wend r l) := by
          have := hblk m le_rfl
          rwa [← hlen, List.take_length] at this
        obtain ⟨u, hu, hcu⟩ := Finset.mem_image.mp (hbv (hyL _ hvC))
        have huv : u ≠ wend r l := fun h => hirr _ (h ▸ hu)
        have huC : u ∈ C := hclos _ hvC hu
        have hunot : u ∉ r :: l := by
          intro hmem
          have h1 := htgt u hmem huv
          exact hyP _ hvC u hu (hcu.symm.trans h1)
        have hw' : IsWalk nb C r (l ++ [u]) := isWalk_append_single.mpr ⟨hw, huC, hu⟩
        have hnd' : (r :: (l ++ [u])).Nodup := by
          have h2 : ((r :: l) ++ [u]).Nodup :=
            (List.perm_append_singleton u (r :: l)).nodup_iff.mpr
              (List.nodup_cons.mpr ⟨hunot, hnd⟩)
          simpa using h2
        have hlen' : (l ++ [u]).length < C.card := by
          have h3 := nodup_length_le_card hnd' (by
            intro x hx
            rcases List.mem_cons.mp hx with hx | hx
            · exact hx ▸ hr
            · exact hw'.1 x hx)
          rw [List.length_cons] at h3
          omega
        have hlenu : (l ++ [u]).length = m + 1 := by
          rw [List.length_append, List.length_singleton, hlen]
        have hpre : ∀ k ≤ m, blockedAt nb Lst (cfg X r ((l ++ [u]).take k))
            (wend r ((l ++ [u]).take k)) := by
          intro k hk
          rw [List.take_append_of_le_length (hlen ▸ hk)]
          exact hblk k hk
        by_cases hb' : blockedAt nb Lst (cfg X r (l ++ [u])) (wend r (l ++ [u]))
        · right
          refine ⟨l ++ [u], hlenu, hw', hnd', ?_, ?_⟩
          · intro k hk
            rcases Nat.lt_or_eq_of_le hk with hk | hk
            · exact hpre k (Nat.lt_succ_iff.mp hk)
            · rw [hk, List.take_of_length_le (le_of_eq hlenu)]
              exact hb'
          · intro i hi hne
            rw [wend_append_single] at hne
            rw [cfg_append_single]
            dsimp only
            by_cases hiv : i = wend r l
            · rw [hiv, Equiv.swap_apply_left]
              exact hcu
            · rw [Equiv.swap_apply_of_ne_of_ne hiv hne]
              have hi' : i ∈ r :: l := by
                rcases List.mem_cons.mp hi with hi | hi
                · exact hi ▸ List.mem_cons_self
                · rcases List.mem_append.mp hi with hi | hi
                  · exact List.mem_cons_of_mem r hi
                  · exact absurd (List.mem_singleton.mp hi) hne
              exact htgt i hi' hiv
        · left
          refine ⟨l ++ [u], hlen', hw', ?_, hb'⟩
          intro k hk
          exact hpre k (by omega)
  rcases key C.card with h | ⟨l, hlen, hw, hnd, _, _⟩
  · exact h
  · exfalso
    have h4 := nodup_length_le_card hnd (by
      intro x hx
      rcases List.mem_cons.mp hx with hx | hx
      · exact hx ▸ hr
      · exact hw.1 x hx)
    rw [List.length_cons, hlen] at h4
    omega

/-- A successful walk produces a proper list coloring from one that was proper off the
blank, by filling a missing color at the end. -/
theorem success_fill {nb : Fin n → Finset (Fin n)} {Lst : Fin n → Finset ℕ}
    {C : Finset (Fin n)} (hsym : ∀ i j, j ∈ nb i → i ∈ nb j) (hirr : ∀ i, i ∉ nb i)
    (hcard : ∀ v ∈ C, (nb v).card ≤ (Lst v).card) {r : Fin n} (hr : r ∈ C)
    {X : Fin n → ℕ} (hX : OffProper nb Lst C X r) {l : List (Fin n)}
    (hw : IsWalk nb C r l) (hs : success nb Lst X r l) :
    ∃ c ∈ Lst (wend r l), c ∉ (nb (wend r l)).image (cfg X r l) ∧
      (∀ i ∈ C, Function.update (cfg X r l) (wend r l) c i ∈ Lst i) ∧
      ∀ i ∈ C, ∀ j ∈ nb i,
        Function.update (cfg X r l) (wend r l) c i ≠ Function.update (cfg X r l) (wend r l) c j := by
  have hP := offProper_walk hsym hirr hcard hr hX l hw hs.1
  have hnb := hs.2
  unfold blockedAt at hnb
  obtain ⟨c, hc, hcn⟩ := Finset.not_subset.mp hnb
  exact ⟨c, hc, hcn, fill_proper hsym hirr hP hc hcn⟩

end Forest.Est
