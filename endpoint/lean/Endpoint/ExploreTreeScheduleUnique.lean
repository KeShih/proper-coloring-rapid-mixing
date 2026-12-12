import Endpoint.ExploreTreeSchedule

/-! # Termination and determinism of the discovery schedule

Each step marks one new test in the finite product of active atoms and
stages. For a fixed active set, root and schedule, equal-length runs
have identical logs and transcripts. A terminal run cannot be a proper
initial segment of another run.
-/

namespace Endpoint.Explore.Search

open Finset

variable {A T : Type*} [DecidableEq A] [DecidableEq T] {M : Search A T}
    {τ : Schedule A T} {V : Finset A} {a : A}
    {r s : Log A T} {t u : Transcript A T}

/-- The transcript lists exactly one entry per processed test. -/
theorem Run.seen_card (h : M.Run τ V a r t) : r.seen.card = t.length := by
  induction h with
  | root _ => rfl
  | @step r t _ hne p hp ih =>
    have hm : p ∉ r.seen := (show Pending r p from hp ▸ (τ a t r hne).property).2
    simp only [advance, card_insert_of_notMem hm, ih, List.length_cons]

/-- Both the decision and the reply are determined by the shorter run. -/
theorem Run.eq_of_length (h : M.Run τ V a r t) (h' : M.Run τ V a s u)
    (he : t.length = u.length) : r = s ∧ t = u := by
  induction h generalizing s u with
  | root _ =>
    cases h' with
    | root _ => exact ⟨rfl,rfl⟩
    | step _ _ _ => simp at he
  | step _ _ hp ih =>
    cases h' with
    | root _ => simp at he
    | step h'' _ hp' =>
      obtain ⟨rfl,rfl⟩ := ih h'' (Nat.succ.inj he)
      obtain rfl := hp.symm.trans hp'
      exact ⟨rfl,rfl⟩

/-- Every run is at most as long as any run that has already stopped. -/
theorem Run.length_le_terminal (h : M.Run τ V a r t) (h' : M.Run τ V a s u)
    (hd : Done s) : t.length ≤ u.length := by
  induction h with
  | root _ => exact Nat.zero_le _
  | step h hne _ ih =>
    rw [List.length_cons]
    exact Nat.succ_le_of_lt (lt_of_le_of_ne ih fun he =>
      hne ((h.eq_of_length h' he).1.symm ▸ hd))

/-- The terminal log and the entire transcript are unique. -/
theorem Run.terminal_unique (h : M.Run τ V a r t) (h' : M.Run τ V a s u)
    (hd : Done r) (hd' : Done s) : r = s ∧ t = u :=
  h.eq_of_length h' (le_antisymm (h.length_le_terminal h' hd') (h'.length_le_terminal h hd))

variable [Fintype T]

/-- Even unsuccessful tests count towards the length bound. -/
theorem Run.length_le (h : M.Run τ V a r t) : t.length ≤ V.card * Fintype.card T := by
  have hsub : r.seen ⊆ V ×ˢ (univ : Finset T) := fun p hp =>
    mem_product.mpr ⟨(h.reached.included M).2 (h.reached.seen_sub M p hp), mem_univ _⟩
  rw [← h.seen_card]
  simpa only [card_product, card_univ] using card_le_card hsub

/-- A finite upper bound on remaining steps suffices to reach a terminal log. -/
private theorem complete (fuel : ℕ) (h : M.Run τ V a r t)
    (hf : V.card * Fintype.card T ≤ t.length + fuel) :
    ∃ s u, M.Run τ V a s u ∧ Done s := by
  induction fuel generalizing r t with
  | zero =>
    refine ⟨r,t,h,?_⟩
    by_contra hne
    have hb := (Run.step h hne rfl).length_le
    rw [List.length_cons] at hb
    omega
  | succ k ih =>
    by_cases hd : Done r
    · exact ⟨r,t,h,hd⟩
    apply ih (Run.step h hd rfl)
    rw [List.length_cons]
    omega

variable (M τ V a)

/-- The root need only belong to the finite active set. The ambient
atom type can be infinite. -/
theorem terminal_exists (ha : a ∈ V) : ∃ r t, M.Run τ V a r t ∧ Done r :=
  complete (V.card * Fintype.card T) (.root ha) (by simp)

theorem terminal_existsUnique (ha : a ∈ V) :
    ∃! w : Log A T × Transcript A T, M.Run τ V a w.1 w.2 ∧ Done w.1 := by
  obtain ⟨r,t,h,hd⟩ := M.terminal_exists τ V a ha
  refine ⟨(r,t),⟨h,hd⟩,?_⟩
  rintro ⟨s,u⟩ ⟨h',hd'⟩
  obtain ⟨hr,ht⟩ := h'.terminal_unique h hd' hd
  exact Prod.ext hr ht

end Endpoint.Explore.Search
