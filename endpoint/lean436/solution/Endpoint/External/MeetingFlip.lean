import Endpoint.External.MeetingWalk

/-! # The second path as a flip of the first

Along the common part of the two paths, the second path is the first path
with the still-unchanged sites of the tree `T` in their second orientation.
If `T` is sealed at the start and every site that newly takes a name of the
pair is not adjacent to a tracked site, the tracked set stays sealed, so every
state of the second path is proper; each step of the second path changes only
the block changed by the first path; and once every site of `T` has changed,
the two paths meet.
-/

open Finset ColoringFiveQuarters

namespace Endpoint.External.Route

variable {W C β : Type*} [Fintype W] [DecidableEq W] [DecidableEq C] {G : SimpleGraph W}
  [DecidableRel G.Adj] {L : W → Finset C}

/-- Sites of `T` whose colour has not changed along the first path up to step `k`. -/
def tracked (y : ℕ → W → C) (T : Finset W) (k : ℕ) : Finset W :=
  T.filter fun v => ∀ j ≤ k, y j v = y 0 v

/-- The second path. -/
def secondPath (a b : C) (y : ℕ → W → C) (T : Finset W) (k : ℕ) : W → C :=
  pairFlip a b (tracked y T k) (y k)

omit [Fintype W] [DecidableEq W] in
theorem tracked_zero (y : ℕ → W → C) (T : Finset W) : tracked y T 0 = T := by
  unfold tracked
  apply Finset.filter_true_of_mem
  intro v _ j hj
  rw [Nat.le_zero.mp hj]

omit [Fintype W] [DecidableEq W] in
theorem tracked_succ_subset (y : ℕ → W → C) (T : Finset W) (k : ℕ) :
    tracked y T (k + 1) ⊆ tracked y T k := by
  intro v hv
  simp only [tracked, Finset.mem_filter] at hv ⊢
  exact ⟨hv.1, fun j hj => hv.2 j (by omega)⟩

omit [Fintype W] [DecidableEq W] in
theorem mem_tracked_succ {y : ℕ → W → C} {T : Finset W} {k : ℕ} {v : W} :
    v ∈ tracked y T (k + 1) ↔ v ∈ tracked y T k ∧ y (k + 1) v = y k v := by
  simp only [tracked, Finset.mem_filter]
  constructor
  · rintro ⟨hT, h⟩
    exact ⟨⟨hT, fun j hj => h j (by omega)⟩, (h (k + 1) le_rfl).trans (h k (by omega)).symm⟩
  · rintro ⟨⟨hT, h⟩, hk⟩
    refine ⟨hT, fun j hj => ?_⟩
    rcases Nat.lt_or_ge j (k + 1) with hj' | hj'
    · exact h j (by omega)
    · have : j = k + 1 := by omega
      subst this
      rw [hk]
      exact h k le_rfl

omit [Fintype W] in
theorem secondPath_zero (a b : C) (y : ℕ → W → C) (T : Finset W) :
    secondPath a b y T 0 = pairFlip a b T (y 0) := by
  unfold secondPath
  rw [tracked_zero]

omit [DecidableRel G.Adj] [Fintype W] [DecidableEq W] in
/-- The tracked sites stay sealed. -/
theorem tracked_sealed {a b : C} {y : ℕ → W → C} {T : Finset W} {n : ℕ}
    (h0 : Sealed G a b T (y 0))
    (hnew : ∀ k < n, ∀ w, (y (k + 1) w = a ∨ y (k + 1) w = b) → y (k + 1) w ≠ y k w →
      ∀ v ∈ tracked y T (k + 1), ¬ G.Adj v w) :
    ∀ k ≤ n, Sealed G a b (tracked y T k) (y k) := by
  intro k
  induction k with
  | zero => intro _; rw [tracked_zero]; exact h0
  | succ k ih =>
    intro hk
    have ih := ih (by omega)
    refine ⟨fun v hv => ?_, fun v hv w hw hvw => ?_⟩
    · obtain ⟨hv', heq⟩ := mem_tracked_succ.mp hv
      rw [heq]
      exact ih.uses v hv'
    · obtain ⟨hv', _⟩ := mem_tracked_succ.mp hv
      by_contra hc
      have hab : y (k + 1) w = a ∨ y (k + 1) w = b := by
        by_cases h1 : y (k + 1) w = a
        · exact Or.inl h1
        · right
          by_contra h2
          exact hc ⟨h1, h2⟩
      by_cases hch : y (k + 1) w = y k w
      · have hwk : w ∉ tracked y T k := by
          intro hwk
          exact hw (mem_tracked_succ.mpr ⟨hwk, hch⟩)
        have := ih.sealed v hv' w hwk hvw
        rw [hch] at hab
        rcases hab with h | h
        · exact this.1 h
        · exact this.2 h
      · exact hnew k (by omega) w hab hch v hv hvw

/-- The second path is a walk with the same blocks. -/
theorem IsWalk.second {part : β → Finset W} {a b : C} {y : ℕ → W → C} {T : Finset W} {n : ℕ}
    {blk : ℕ → β} (hw : IsWalk G L part y n blk) (hL : ∀ v ∈ T, a ∈ L v ∧ b ∈ L v)
    (h0 : Sealed G a b T (y 0))
    (hnew : ∀ k < n, ∀ w, (y (k + 1) w = a ∨ y (k + 1) w = b) → y (k + 1) w ≠ y k w →
      ∀ v ∈ tracked y T (k + 1), ¬ G.Adj v w) :
    IsWalk G L part (secondPath a b y T) n blk := by
  have hsub : ∀ k, tracked y T k ⊆ T := fun k => Finset.filter_subset _ _
  refine ⟨fun k hk => ?_, fun k hk v hv => ?_⟩
  · exact pairFlip_mem (hw.1 k hk) (tracked_sealed h0 hnew k hk)
      (fun v hv => hL v (hsub k hv))
  · have hy := hw.2 k hk v hv
    have hiff : v ∈ tracked y T (k + 1) ↔ v ∈ tracked y T k := by
      rw [mem_tracked_succ]
      exact ⟨fun h => h.1, fun h => ⟨h, hy⟩⟩
    simp only [secondPath, pairFlip, hiff, hy]

omit [Fintype W] [DecidableEq W] in
/-- Once every site of `T` has changed, nothing is tracked. -/
theorem tracked_eq_empty {y : ℕ → W → C} {T : Finset W} {n : ℕ}
    (hchg : ∀ v ∈ T, ∃ j ≤ n, y j v ≠ y 0 v) : tracked y T n = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro v hv
  simp only [tracked, Finset.mem_filter] at hv
  obtain ⟨j, hj, hne⟩ := hchg v hv.1
  exact hne (hv.2 j hj)

omit [Fintype W] in
/-- The two paths meet. -/
theorem secondPath_meet (a b : C) {y : ℕ → W → C} {T : Finset W} {n : ℕ}
    (hchg : ∀ v ∈ T, ∃ j ≤ n, y j v ≠ y 0 v) : secondPath a b y T n = y n := by
  unfold secondPath
  rw [tracked_eq_empty hchg, pairFlip_empty]

omit [Fintype W] [DecidableEq W] in
/-- A tracked site keeps its first colour. -/
theorem tracked_color {y : ℕ → W → C} {T : Finset W} {k : ℕ} {v : W}
    (hv : v ∈ tracked y T k) : y k v = y 0 v := by
  simp only [tracked, Finset.mem_filter] at hv
  exact hv.2 k le_rfl

omit [Fintype W] in
/-- Recovering the first path from the second: flip the tracked sites back. -/
theorem first_of_second (a b : C) (y : ℕ → W → C) (T : Finset W) (k : ℕ) :
    pairFlip a b (tracked y T k) (secondPath a b y T k) = y k := by
  unfold secondPath
  exact pairFlip_pairFlip a b _ _

end Endpoint.External.Route
