import Endpoint.External.IslandOptions

/-! # Running the marker plan

Reachable states of the plan keep: the groups and the remaining rows
partition `A`; every finished round satisfies the conditions under which
its marker and temporary name were chosen; and `10^(rounds started) · |rem|
≤ |A|`, so a round followed by another has at least nine rows. At a
reachable state with a choice to make the options are nonempty (indeed
`q ≤ 8 |marker options|`, `E ≤ 8 |temporary options|`, `IslandOptions`),
and `2 |rem| + [pending]` drops at each choice, so every complete plan of
`2|A| + 1` choices ends with all of `A` parked and no pending round.
-/

open Finset ColoringFiveQuarters Endpoint.Pinning

namespace Endpoint.External

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset ℕ}

/-! ### Generic facts about choice sequences -/

section Generic

variable {S : Type*} (op : S → Finset ℕ) (st : S → ℕ → S)

/-- A sequence of choices each of which is an option at its state. -/
def run_VF (s : S) (ρ : List ℕ) : Prop :=
  ∀ i (hi : i < ρ.length), ρ[i] ∈ op (Choice.run st s (ρ.take i))

variable {op st}

private theorem run_run_append (s : S) (π ρ : List ℕ) :
    Choice.run st s (π ++ ρ) = Choice.run st (Choice.run st s π) ρ := by
  induction π generalizing s with
  | nil => rfl
  | cons k π ih => exact ih (st s k)

private theorem run_run_snoc (s : S) (π : List ℕ) (k : ℕ) :
    Choice.run st s (π ++ [k]) = st (Choice.run st s π) k := by
  rw [run_run_append]; rfl

private theorem run_VF_cons {s : S} {k : ℕ} {ρ : List ℕ} :
    run_VF op st s (k :: ρ) ↔ k ∈ op s ∧ run_VF op st (st s k) ρ := by
  constructor
  · intro h
    refine ⟨h 0 (by simp), fun i hi => ?_⟩
    have := h (i + 1) (by simpa using hi)
    simpa [Choice.run] using this
  · rintro ⟨h0, h⟩ i hi
    cases i with
    | zero => simpa [Choice.run] using h0
    | succ i => simpa [Choice.run] using h i (by simpa using hi)

private theorem run_VF_nil {s : S} : run_VF op st s [] := by
  intro i hi; simp at hi

private theorem run_VF_append {s : S} {ρ σ : List ℕ} :
    run_VF op st s (ρ ++ σ) ↔ run_VF op st s ρ ∧ run_VF op st (Choice.run st s ρ) σ := by
  induction ρ generalizing s with
  | nil => simp [run_VF_nil, Choice.run]
  | cons k ρ ih => simp [run_VF_cons, ih, Choice.run, and_assoc]

end Generic

/-! ### Shape of one step -/

section Shape

variable (x : V → ℕ)

private theorem run_step_some {s : PState V} {k c : ℕ} {g : Finset V} {u : V}
    (h : s.pend = some (c, g, u)) :
    step L x s k = ⟨s.rem, s.done ++ [⟨c, g, some u, k⟩], none⟩ := by
  simp only [step, h]

private theorem run_step_none_some {s : PState V} {k : ℕ} {u : V}
    (h : s.pend = none) (hh : holder x k = some u) :
    step L x s k = ⟨s.rem \ s.rem.filter (fun v => k ∈ L v), s.done,
      some (k, s.rem.filter (fun v => k ∈ L v), u)⟩ := by
  simp only [step, h, hh]

private theorem run_step_none_none {s : PState V} {k : ℕ}
    (h : s.pend = none) (hh : holder x k = none) :
    step L x s k = ⟨s.rem \ s.rem.filter (fun v => k ∈ L v),
      s.done ++ [⟨k, s.rem.filter (fun v => k ∈ L v), none, 0⟩], none⟩ := by
  simp only [step, h, hh]

private theorem run_opts_some {q : ℕ} (a b : ℕ) {s : PState V} {c : ℕ} {g : Finset V} {u : V}
    (h : s.pend = some (c, g, u)) : opts G L q x a b s = optZ G L x a b s c u := by
  simp only [opts, h]

private theorem run_opts_none {q : ℕ} (a b : ℕ) {s : PState V} (h : s.pend = none) :
    opts G L q x a b s = if s.rem = ∅ then ∅ else optC G L q x a b s := by
  simp only [opts, h]

private theorem run_mem_optC {q : ℕ} {a b : ℕ} {s : PState V} {k : ℕ}
    (hk : k ∈ optC G L q x a b s) :
    k < q ∧ k ≠ a ∧ k ≠ b ∧ k ∉ markers s.done ∧ k ∉ temps s.done ∧
      10 * (s.rem.filter fun v => k ∉ L v).card ≤ s.rem.card ∧ Eligible G x k := by
  unfold optC at hk
  simpa using hk

omit [DecidableEq V] in
theorem run_holder_some {c : ℕ} {u : V} (h : holder x c = some u) : x u = c := by
  unfold holder at h
  split_ifs at h with hex
  · simp only [Option.some.injEq] at h
    subst h
    exact Classical.choose_spec hex

omit [DecidableEq V] in
theorem run_holder_none {c : ℕ} (h : holder x c = none) : mult x c = 0 := by
  unfold holder at h
  split_ifs at h with hex
  unfold mult
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro v _ hv
  exact hex ⟨v, hv⟩

/-- A marker used by its holder has multiplicity one and a good holder. -/
theorem run_eligible_holder {c : ℕ} {u : V} (hel : Eligible G x c) (h : holder x c = some u) :
    mult x c = 1 ∧ 2 * (dup x \ G.neighborFinset u).card ≤ exc x := by
  have hxu := run_holder_some x h
  have hm : mult x c ≠ 0 := by
    unfold mult
    rw [Ne, Finset.card_eq_zero, ← Ne, ← Finset.nonempty_iff_ne_empty]
    exact ⟨u, by simp [hxu]⟩
  rcases hel with h0 | ⟨h1, h2⟩
  · exact absurd h0 hm
  · exact ⟨h1, h2 u hxu⟩

/-! ### Choices consumed so far -/

/-- The choice of the pending round, if any. -/
def run_pc (s : PState V) : List ℕ :=
  match s.pend with
  | some (c, _, _) => [c]
  | none => []

private theorem run_decomp_step (s : PState V) (k : ℕ) :
    (step L x s k).done.flatMap Round.choices ++ run_pc (step L x s k) =
      s.done.flatMap Round.choices ++ run_pc s ++ [k] := by
  rcases hp : s.pend with _ | ⟨c, g, u⟩
  · rcases hh : holder x k with _ | u
    · rw [run_step_none_none x hp hh]
      simp [run_pc, hp, Round.choices]
    · rw [run_step_none_some x hp hh]
      simp [run_pc, hp]
  · rw [run_step_some x hp]
    simp [run_pc, hp, Round.choices]

private theorem run_decomp_run (s : PState V) (ρ : List ℕ) :
    (Choice.run (step L x) s ρ).done.flatMap Round.choices ++ run_pc (Choice.run (step L x) s ρ) =
      s.done.flatMap Round.choices ++ run_pc s ++ ρ := by
  induction ρ generalizing s with
  | nil => simp [Choice.run]
  | cons k ρ ih =>
    show (Choice.run (step L x) (step L x s k) ρ).done.flatMap Round.choices ++
      run_pc (Choice.run (step L x) (step L x s k) ρ) = _
    rw [ih, run_decomp_step]
    simp

private theorem run_decomp_start (A : Finset V) (ρ : List ℕ) :
    (Choice.run (step L x) (start A) ρ).done.flatMap Round.choices ++
      run_pc (Choice.run (step L x) (start A) ρ) = ρ := by
  rw [run_decomp_run]
  simp [start, run_pc]

/-- One step either keeps the finished rounds or appends one and clears the
pending round. -/
private theorem run_step_done (s : PState V) (k : ℕ) :
    (step L x s k).done = s.done ∨
      ((∃ r, (step L x s k).done = s.done ++ [r]) ∧ (step L x s k).pend = none) := by
  rcases hp : s.pend with _ | ⟨c, g, u⟩
  · rcases hh : holder x k with _ | u
    · rw [run_step_none_none x hp hh]
      exact Or.inr ⟨⟨_, rfl⟩, rfl⟩
    · rw [run_step_none_some x hp hh]
      exact Or.inl rfl
  · rw [run_step_some x hp]
    exact Or.inr ⟨⟨_, rfl⟩, rfl⟩

/-- Replaying the choices of the first `n` finished rounds leads to a state
with exactly those rounds finished and nothing pending. -/
private theorem run_hist (A : Finset V) (ρ : List ℕ) :
    ∀ n ≤ (Choice.run (step L x) (start A) ρ).done.length,
      (Choice.run (step L x) (start A)
          (((Choice.run (step L x) (start A) ρ).done.take n).flatMap Round.choices)).done =
        (Choice.run (step L x) (start A) ρ).done.take n ∧
      (Choice.run (step L x) (start A)
          (((Choice.run (step L x) (start A) ρ).done.take n).flatMap Round.choices)).pend =
        none := by
  induction ρ using List.reverseRecOn with
  | nil =>
    intro n hn
    simp only [Choice.run, start, List.length_nil, Nat.le_zero] at hn ⊢
    subst hn
    simp [Choice.run]
  | append_singleton ρ k ih =>
    intro n hn
    rw [run_run_snoc] at hn ⊢
    set s := Choice.run (step L x) (start A) ρ with hs
    rcases run_step_done x s k with hd | ⟨⟨r, hd⟩, hp⟩
    · rw [hd] at hn ⊢
      exact ih n hn
    · rw [hd] at hn ⊢
      simp only [List.length_append, List.length_singleton] at hn
      rcases Nat.lt_or_ge n (s.done.length + 1) with hlt | hge
      · rw [List.take_append_of_le_length (by omega)]
        exact ih n (by omega)
      · rw [List.take_of_length_le (by simp; omega), ← hd]
        have h1 := run_decomp_start (L := L) x A (ρ ++ [k])
        rw [run_run_snoc, ← hs] at h1
        have h2 : run_pc (step L x s k) = [] := by simp [run_pc, hp]
        rw [h2, List.append_nil] at h1
        rw [h1, run_run_snoc, ← hs]
        exact ⟨rfl, hp⟩

end Shape

/-! ### The invariant of reachable states -/

section Invariant

variable (G L) (q : ℕ) (x : V → ℕ) (a b : ℕ) (A : Finset V)

/-- Rounds started: the finished ones and the pending one. -/
def run_started (s : PState V) : ℕ := s.done.length + if s.pend.isSome then 1 else 0

/-- Potential: twice the remaining rows plus the pending round. -/
def run_pot (s : PState V) : ℕ := 2 * s.rem.card + if s.pend.isSome then 1 else 0

/-- The conditions under which a marker `c` with group `g` and holder `h`
was chosen after the finished rounds `P`. -/
def run_MarkOK (P : List (Round V)) (c : ℕ) (g : Finset V) (h : Option V) : Prop :=
  c < q ∧ c ≠ a ∧ c ≠ b ∧ c ∉ markers P ∧ c ∉ temps P ∧ Eligible G x c ∧ h = holder x c ∧
    g ⊆ A ∧ (∀ v ∈ g, c ∈ L v) ∧ (∀ r ∈ P, Disjoint r.grp g) ∧ g.Nonempty

/-- The conditions under which a round was completed after the rounds `P`. -/
def run_RoundOK (P : List (Round V)) (r : Round V) : Prop :=
  run_MarkOK G L q x a b A P r.c r.grp r.hold ∧
    ∀ u, r.hold = some u →
      r.z ∈ avail G L (fwdCfg x P) u \ insert a (insert b (insert r.c (markers P).toFinset))

/-- The invariant of the states reachable by valid choices. -/
structure run_PInv (s : PState V) : Prop where
  rem_sub : s.rem ⊆ A
  pow_rem : 10 ^ run_started s * s.rem.card ≤ A.card
  pow : 10 ^ run_started s ≤ 10 * A.card
  rounds : ∀ j (hj : j < s.done.length), run_RoundOK G L q x a b A (s.done.take j) s.done[j]
  rem_disj : ∀ r ∈ s.done, Disjoint r.grp s.rem
  cover : ∀ v ∈ A, v ∈ s.rem ∨ (∃ r ∈ s.done, v ∈ r.grp) ∨
    ∃ c g u, s.pend = some (c, g, u) ∧ v ∈ g
  pend : ∀ c g u, s.pend = some (c, g, u) →
    run_MarkOK G L q x a b A s.done c g (some u) ∧ Disjoint g s.rem
  big1 : ∀ r ∈ s.done.dropLast, 2 ≤ r.grp.card
  big2 : s.pend.isSome → ∀ r ∈ s.done, 2 ≤ r.grp.card
  big3 : s.rem.Nonempty → (∀ r ∈ s.done, 2 ≤ r.grp.card) ∧
    ∀ c g u, s.pend = some (c, g, u) → 2 ≤ g.card

variable {G L q x a b A}

theorem run_PInv_start (hA : A.Nonempty) : run_PInv G L q x a b A (start A) where
  rem_sub := subset_refl _
  pow_rem := by simp [run_started, start]
  pow := by
    have := hA.card_pos
    simp [run_started, start]
    omega
  rounds := by intro j hj; simp [start] at hj
  rem_disj := by simp [start]
  cover := fun v hv => Or.inl hv
  pend := by simp [start]
  big1 := by simp [start]
  big2 := by simp [start]
  big3 := by simp [start]

omit [Fintype V] in
/-- Splitting the remaining rows by a marker listed by nine tenths of them. -/
private theorem run_split (rem : Finset V) (k : ℕ)
    (h10 : 10 * (rem.filter fun v => k ∉ L v).card ≤ rem.card) (hne : rem.Nonempty) :
    10 * (rem \ rem.filter (fun v => k ∈ L v)).card ≤ rem.card ∧
      (rem.filter (fun v => k ∈ L v)).Nonempty ∧
      ((rem \ rem.filter (fun v => k ∈ L v)).Nonempty → 2 ≤ (rem.filter (fun v => k ∈ L v)).card) ∧
      (rem \ rem.filter (fun v => k ∈ L v)).card < rem.card := by
  have he : rem \ rem.filter (fun v => k ∈ L v) = rem.filter (fun v => k ∉ L v) :=
    (Finset.filter_not _ _).symm
  have hsum := Finset.card_filter_add_card_filter_not (s := rem) (fun v => k ∈ L v)
  have hpos := hne.card_pos
  rw [he]
  refine ⟨h10, ?_, ?_, by omega⟩
  · rw [← Finset.card_pos]; omega
  · intro h; have := h.card_pos; omega

private theorem run_marker_ok {s : PState V} (hs : run_PInv G L q x a b A s) {k : ℕ}
    (hk : k ∈ optC G L q x a b s) (hne : s.rem.Nonempty) :
    run_MarkOK G L q x a b A s.done k (s.rem.filter fun v => k ∈ L v) (holder x k) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := run_mem_optC x hk
  have hsp := run_split s.rem k h6 hne
  refine ⟨h1, h2, h3, h4, h5, h7, rfl, (Finset.filter_subset _ _).trans hs.rem_sub,
    fun v hv => (Finset.mem_filter.1 hv).2, fun r hr => ?_, hsp.2.1⟩
  exact (hs.rem_disj r hr).mono_right (Finset.filter_subset _ _)

end Invariant

/-! ### One step preserves the invariant -/

section StepInv

variable {q : ℕ} {x : V → ℕ} {a b : ℕ} {A : Finset V}

private theorem run_PInv_step_some {s : PState V} (hs : run_PInv G L q x a b A s) {c : ℕ}
    {g : Finset V} {u : V} (hp : s.pend = some (c, g, u)) {k : ℕ}
    (hk : k ∈ optZ G L x a b s c u) :
    run_PInv G L q x a b A ⟨s.rem, s.done ++ [⟨c, g, some u, k⟩], none⟩ := by
  have hst : run_started (⟨s.rem, s.done ++ [⟨c, g, some u, k⟩], none⟩ : PState V) =
      run_started s := by
    simp [run_started, hp]
  obtain ⟨hmk, hdg⟩ := hs.pend c g u hp
  refine ⟨hs.rem_sub, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hst]; exact hs.pow_rem
  · rw [hst]; exact hs.pow
  · intro j hj
    simp only [List.length_append, List.length_singleton] at hj
    rcases Nat.lt_or_ge j s.done.length with hlt | hge
    · have := hs.rounds j hlt
      simpa [List.take_append_of_le_length hlt.le, List.getElem_append_left hlt] using this
    · have hj' : j = s.done.length := by omega
      subst hj'
      simp only [List.getElem_concat_length, List.take_append_of_le_length le_rfl,
        List.take_length]
      refine ⟨hmk, fun u' hu' => ?_⟩
      simp only [Option.some.injEq] at hu'
      subst hu'
      exact hk
  · intro r hr
    rcases List.mem_append.1 hr with hr | hr
    · exact hs.rem_disj r hr
    · rw [List.mem_singleton] at hr; subst hr; exact hdg
  · intro v hv
    rcases hs.cover v hv with h | ⟨r, hr, hvr⟩ | ⟨c', g', u', hp', hv'⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨r, List.mem_append_left _ hr, hvr⟩)
    · rw [hp] at hp'
      simp only [Option.some.injEq, Prod.mk.injEq] at hp'
      obtain ⟨rfl, rfl, rfl⟩ := hp'
      exact Or.inr (Or.inl ⟨_, List.mem_append_right _ (List.mem_singleton_self _), hv'⟩)
  · intro c' g' u' h; simp at h
  · intro r hr
    rw [List.dropLast_concat] at hr
    exact hs.big2 (by simp [hp]) r hr
  · intro h; simp at h
  · intro hne
    refine ⟨fun r hr => ?_, fun c' g' u' h => by simp at h⟩
    rcases List.mem_append.1 hr with hr | hr
    · exact (hs.big3 hne).1 r hr
    · rw [List.mem_singleton] at hr; subst hr
      exact (hs.big3 hne).2 c g u hp

private theorem run_pow_step {n r r' A : ℕ} (h : 10 ^ n * r ≤ A) (h10 : 10 * r' ≤ r) (hr : 1 ≤ r) :
    10 ^ (n + 1) * r' ≤ A ∧ 10 ^ (n + 1) ≤ 10 * A := by
  have h1 : 10 ^ n ≤ 10 ^ n * r := Nat.le_mul_of_pos_right _ hr
  have h2 : 10 ^ n * (10 * r') ≤ 10 ^ n * r := Nat.mul_le_mul_left _ h10
  constructor
  · calc 10 ^ (n + 1) * r' = 10 ^ n * (10 * r') := by ring
      _ ≤ A := h2.trans h
  · calc 10 ^ (n + 1) = 10 * 10 ^ n := by ring
      _ ≤ 10 * A := by omega

private theorem run_PInv_step_marker_some {s : PState V} (hs : run_PInv G L q x a b A s)
    (hp : s.pend = none) {k : ℕ} (hk : k ∈ optC G L q x a b s) (hne : s.rem.Nonempty)
    {u : V} (hh : holder x k = some u) :
    run_PInv G L q x a b A ⟨s.rem \ s.rem.filter (fun v => k ∈ L v), s.done,
      some (k, s.rem.filter (fun v => k ∈ L v), u)⟩ := by
  have hmk := run_marker_ok hs hk hne
  rw [hh] at hmk
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := run_mem_optC x hk
  obtain ⟨s1, s2, s3, s4⟩ := run_split s.rem k h6 hne
  have hst : run_started (⟨s.rem \ s.rem.filter (fun v => k ∈ L v), s.done,
      some (k, s.rem.filter (fun v => k ∈ L v), u)⟩ : PState V) = run_started s + 1 := by
    simp [run_started, hp]
  have hpw := run_pow_step (hs.pow_rem) s1 hne.card_pos
  refine ⟨Finset.sdiff_subset.trans hs.rem_sub, ?_, ?_, hs.rounds, ?_, ?_, ?_, hs.big1, ?_, ?_⟩
  · rw [hst]; exact hpw.1
  · rw [hst]; exact hpw.2
  · intro r hr
    exact (hs.rem_disj r hr).mono_right Finset.sdiff_subset
  · intro v hv
    rcases hs.cover v hv with h | h | ⟨c', g', u', hp', _⟩
    · by_cases hkv : k ∈ L v
      · exact Or.inr (Or.inr ⟨_, _, _, rfl, Finset.mem_filter.2 ⟨h, hkv⟩⟩)
      · refine Or.inl (Finset.mem_sdiff.2 ⟨h, fun h' => hkv (Finset.mem_filter.1 h').2⟩)
    · exact Or.inr (Or.inl h)
    · rw [hp] at hp'; simp at hp'
  · intro c' g' u' h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨hmk, Finset.disjoint_sdiff⟩
  · intro _
    exact (hs.big3 hne).1
  · intro hne'
    refine ⟨(hs.big3 hne).1, fun c' g' u' h => ?_⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact s3 hne'

private theorem run_PInv_step_marker_none {s : PState V} (hs : run_PInv G L q x a b A s)
    (hp : s.pend = none) {k : ℕ} (hk : k ∈ optC G L q x a b s) (hne : s.rem.Nonempty)
    (hh : holder x k = none) :
    run_PInv G L q x a b A ⟨s.rem \ s.rem.filter (fun v => k ∈ L v),
      s.done ++ [⟨k, s.rem.filter (fun v => k ∈ L v), none, 0⟩], none⟩ := by
  have hmk := run_marker_ok hs hk hne
  rw [hh] at hmk
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := run_mem_optC x hk
  obtain ⟨s1, s2, s3, s4⟩ := run_split s.rem k h6 hne
  have hst : run_started (⟨s.rem \ s.rem.filter (fun v => k ∈ L v),
      s.done ++ [⟨k, s.rem.filter (fun v => k ∈ L v), none, 0⟩], none⟩ : PState V) =
      run_started s + 1 := by
    simp [run_started, hp]
  have hpw := run_pow_step (hs.pow_rem) s1 hne.card_pos
  refine ⟨Finset.sdiff_subset.trans hs.rem_sub, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hst]; exact hpw.1
  · rw [hst]; exact hpw.2
  · intro j hj
    simp only [List.length_append, List.length_singleton] at hj
    rcases Nat.lt_or_ge j s.done.length with hlt | hge
    · have := hs.rounds j hlt
      simpa [List.take_append_of_le_length hlt.le, List.getElem_append_left hlt] using this
    · have hj' : j = s.done.length := by omega
      subst hj'
      simp only [List.getElem_concat_length, List.take_append_of_le_length le_rfl,
        List.take_length]
      exact ⟨hmk, fun u' hu' => by simp at hu'⟩
  · intro r hr
    rcases List.mem_append.1 hr with hr | hr
    · exact (hs.rem_disj r hr).mono_right Finset.sdiff_subset
    · rw [List.mem_singleton] at hr; subst hr; exact Finset.disjoint_sdiff
  · intro v hv
    rcases hs.cover v hv with h | ⟨r, hr, hvr⟩ | ⟨c', g', u', hp', _⟩
    · by_cases hkv : k ∈ L v
      · exact Or.inr (Or.inl ⟨_, List.mem_append_right _ (List.mem_singleton_self _),
          Finset.mem_filter.2 ⟨h, hkv⟩⟩)
      · refine Or.inl (Finset.mem_sdiff.2 ⟨h, fun h' => hkv (Finset.mem_filter.1 h').2⟩)
    · exact Or.inr (Or.inl ⟨r, List.mem_append_left _ hr, hvr⟩)
    · rw [hp] at hp'; simp at hp'
  · intro c' g' u' h; simp at h
  · intro r hr
    rw [List.dropLast_concat] at hr
    exact (hs.big3 hne).1 r hr
  · intro h; simp at h
  · intro hne'
    refine ⟨fun r hr => ?_, fun c' g' u' h => by simp at h⟩
    rcases List.mem_append.1 hr with hr | hr
    · exact (hs.big3 hne).1 r hr
    · rw [List.mem_singleton] at hr; subst hr
      exact s3 hne'

/-- A valid choice preserves the invariant. -/
theorem run_PInv_step {s : PState V} (hs : run_PInv G L q x a b A s) {k : ℕ}
    (hk : k ∈ opts G L q x a b s) : run_PInv G L q x a b A (step L x s k) := by
  rcases hp : s.pend with _ | ⟨c, g, u⟩
  · rw [run_opts_none x a b hp] at hk
    split_ifs at hk with hrem
    · simp at hk
    · have hne : s.rem.Nonempty := Finset.nonempty_iff_ne_empty.2 hrem
      rcases hh : holder x k with _ | u
      · rw [run_step_none_none x hp hh]
        exact run_PInv_step_marker_none hs hp hk hne hh
      · rw [run_step_none_some x hp hh]
        exact run_PInv_step_marker_some hs hp hk hne hh
  · rw [run_opts_some x a b hp] at hk
    rw [run_step_some x hp]
    exact run_PInv_step_some hs hp hk

/-- A valid choice lowers the potential. -/
theorem run_pot_step {s : PState V} {k : ℕ} (hk : k ∈ opts G L q x a b s) :
    run_pot (step L x s k) < run_pot s := by
  rcases hp : s.pend with _ | ⟨c, g, u⟩
  · rw [run_opts_none x a b hp] at hk
    split_ifs at hk with hrem
    · simp at hk
    · have hne : s.rem.Nonempty := Finset.nonempty_iff_ne_empty.2 hrem
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := run_mem_optC x hk
      obtain ⟨s1, s2, s3, s4⟩ := run_split s.rem k h6 hne
      rcases hh : holder x k with _ | u
      · rw [run_step_none_none x hp hh]
        simp only [run_pot, hp, Option.isSome_none]
        simp
        omega
      · rw [run_step_none_some x hp hh]
        simp only [run_pot, hp, Option.isSome_none, Option.isSome_some]
        simp
        omega
  · rw [run_step_some x hp]
    simp [run_pot, hp]

theorem run_PInv_run {s : PState V} (hs : run_PInv G L q x a b A s) {ρ : List ℕ}
    (hρ : run_VF (opts G L q x a b) (step L x) s ρ) :
    run_PInv G L q x a b A (Choice.run (step L x) s ρ) := by
  induction ρ generalizing s with
  | nil => exact hs
  | cons k ρ ih =>
    rw [run_VF_cons] at hρ
    exact ih (run_PInv_step hs hρ.1) hρ.2

theorem run_pot_run {s : PState V} {ρ : List ℕ}
    (hρ : run_VF (opts G L q x a b) (step L x) s ρ) :
    run_pot (Choice.run (step L x) s ρ) + ρ.length ≤ run_pot s := by
  induction ρ generalizing s with
  | nil => simp [Choice.run]
  | cons k ρ ih =>
    rw [run_VF_cons] at hρ
    have h1 := ih hρ.2
    have h2 := run_pot_step (G := G) (q := q) (a := a) (b := b) hρ.1
    show run_pot (Choice.run (step L x) (step L x s k) ρ) + (ρ.length + 1) ≤ run_pot s
    omega

end StepInv

/-! ### Terminal states and the finished rounds -/

section Final

variable {q : ℕ} {x : V → ℕ} {a b : ℕ} {A : Finset V}

/-- At a reachable state with no options, nothing is pending and no rows remain. -/
theorem run_terminal (hD : IslandDense G L q) (hq : islandQ ≤ q) (hx : x ∈ Ω G L)
    (hE : 65 ≤ exc x) (hAE : A.card ≤ exc x + 1) {s : PState V}
    (hs : run_PInv G L q x a b A s) (h0 : opts G L q x a b s = ∅) :
    s.pend = none ∧ s.rem = ∅ := by
  rcases hp : s.pend with _ | ⟨c, g, u⟩
  · refine ⟨rfl, ?_⟩
    rw [run_opts_none x a b hp] at h0
    by_contra hrem
    rw [if_neg hrem] at h0
    have hne : s.rem.Nonempty := Finset.nonempty_iff_ne_empty.2 hrem
    have hj : 10 ^ s.done.length ≤ Fintype.card V := by
      have h1 := hs.pow_rem
      have h2 : run_started s = s.done.length := by simp [run_started, hp]
      rw [h2] at h1
      have h3 := Nat.le_mul_of_pos_right (10 ^ s.done.length) hne.card_pos
      have h4 := Finset.card_le_univ A
      omega
    have := optC_card hD hq hx a b s hne hj
    rw [h0] at this
    simp only [Finset.card_empty, mul_zero, nonpos_iff_eq_zero] at this
    simp only [islandQ] at hq
    omega
  · exfalso
    rw [run_opts_some x a b hp] at h0
    obtain ⟨hmk, _⟩ := hs.pend c g u hp
    obtain ⟨_, _, _, _, _, hel, hhold, _⟩ := hmk
    have hu := (run_eligible_holder x hel hhold.symm).2
    have hj : 10 ^ s.done.length ≤ exc x + 1 := by
      have h1 := hs.pow
      have h2 : run_started s = s.done.length + 1 := by simp [run_started, hp]
      rw [h2, pow_succ] at h1
      omega
    have := optZ_card hD hx a b c s hu hE hj
    rw [h0] at this
    simp only [Finset.card_empty, mul_zero, nonpos_iff_eq_zero] at this
    omega

omit [Fintype V] [DecidableEq V] in
private theorem run_getD {R : List (Round V)} {j : ℕ} (hj : j < R.length) :
    R.getD j default = R[j] := by
  simp [hj]

omit [Fintype V] [DecidableEq V] in
private theorem run_mem_take {α : Type*} {R : List α} {i j : ℕ} (hij : i < j)
    (hj : j < R.length) : R[i] ∈ R.take j := by
  rw [List.mem_iff_getElem]
  exact ⟨i, by simp; omega, by simp⟩

omit [DecidableEq V] in
private theorem run_z_mem {y : V → ℕ} {u : V} {z c : ℕ} {P : List (Round V)}
    (h : z ∈ avail G L y u \ insert a (insert b (insert c (markers P).toFinset))) :
    z ∈ avail G L y u ∧ z ≠ a ∧ z ≠ b ∧ z ≠ c ∧ z ∉ markers P := by
  simp only [Finset.mem_sdiff, Finset.mem_insert, List.mem_toFinset, not_or] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

private theorem run_rounds_mem {s : PState V} (hs : run_PInv G L q x a b A s) {r : Round V}
    (hr : r ∈ s.done) : ∃ j, ∃ hj : j < s.done.length, s.done[j] = r ∧
      run_RoundOK G L q x a b A (s.done.take j) r := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hr
  exact ⟨j, hj, rfl, hs.rounds j hj⟩

/-- The finished rounds of a terminal reachable state are good. -/
theorem run_good (hA : A.Nonempty) {s : PState V} (hs : run_PInv G L q x a b A s)
    (hp : s.pend = none) (hr : s.rem = ∅) : GoodRounds G L q x a b A s.done := by
  have hst : run_started s = s.done.length := by simp [run_started, hp]
  have hgeom : 10 ^ (s.done.length - 1) ≤ A.card := by
    have h1 := hs.pow
    rw [hst] at h1
    rcases Nat.eq_zero_or_pos s.done.length with h0 | hpos
    · rw [h0]; simpa using hA.card_pos
    · have : s.done.length = s.done.length - 1 + 1 := by omega
      rw [this, pow_succ] at h1
      omega
  refine ⟨?_, ?_, hgeom, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- ne
    obtain ⟨v, hv⟩ := hA
    rcases hs.cover v hv with h | ⟨r, hr', _⟩ | ⟨_, _, _, h, _⟩
    · rw [hr] at h; simp at h
    · exact List.ne_nil_of_mem hr'
    · rw [hp] at h; simp at h
  · -- len
    have := Nat.lt_pow_self (n := s.done.length - 1) (a := 10) (by norm_num)
    omega
  · -- sub
    intro r hr'
    obtain ⟨j, hj, _, hok⟩ := run_rounds_mem hs hr'
    exact hok.1.2.2.2.2.2.2.2.1
  · -- cover
    intro v hv
    rcases hs.cover v hv with h | h | ⟨_, _, _, h, _⟩
    · rw [hr] at h; simp at h
    · exact h
    · rw [hp] at h; simp at h
  · -- disj
    have key : ∀ i j (hi : i < j) (hj : j < s.done.length),
        Disjoint (s.done[i]'(hi.trans hj)).grp s.done[j].grp := fun i j hi hj =>
      (hs.rounds j hj).1.2.2.2.2.2.2.2.2.2.1 _ (run_mem_take hi hj)
    intro i j hi hj hij
    rw [run_getD hi, run_getD hj]
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · exact key i j h hj
    · exact (key j i h hi).symm
  · -- big
    intro j hj
    rw [run_getD (by omega)]
    apply hs.big1
    rw [List.mem_iff_getElem]
    exact ⟨j, by simp; omega, by simp⟩
  · -- list
    intro r hr'
    obtain ⟨j, hj, _, hok⟩ := run_rounds_mem hs hr'
    exact hok.1.2.2.2.2.2.2.2.2.1
  · intro r hr'
    obtain ⟨j, hj, _, hok⟩ := run_rounds_mem hs hr'
    exact hok.1.1
  · intro r hr'
    obtain ⟨j, hj, _, hok⟩ := run_rounds_mem hs hr'
    exact hok.1.2.1
  · intro r hr'
    obtain ⟨j, hj, _, hok⟩ := run_rounds_mem hs hr'
    exact hok.1.2.2.1
  · -- nodup
    rw [List.Nodup, List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.length_map] at hi hj
    simp only [List.getElem_map]
    have h1 := (hs.rounds j hj).1.2.2.2.1
    intro heq
    apply h1
    rw [← heq]
    exact List.mem_map_of_mem (run_mem_take hij hj)
  · -- hold_none
    intro r hr' hh
    obtain ⟨j, hj, _, hok⟩ := run_rounds_mem hs hr'
    have := hok.1.2.2.2.2.2.2.1
    rw [hh] at this
    exact run_holder_none x this.symm
  · -- hold_some
    intro r hr' u hh
    obtain ⟨j, hj, _, hok⟩ := run_rounds_mem hs hr'
    have := hok.1.2.2.2.2.2.2.1
    rw [hh] at this
    exact ⟨run_holder_some x this.symm, (run_eligible_holder x hok.1.2.2.2.2.2.1 this.symm).1⟩
  · -- z_ne_a
    intro r hr' hh
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hh
    obtain ⟨j, hj, _, hok⟩ := run_rounds_mem hs hr'
    exact (run_z_mem (hok.2 u hu)).2.1
  · intro r hr' hh
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hh
    obtain ⟨j, hj, _, hok⟩ := run_rounds_mem hs hr'
    exact (run_z_mem (hok.2 u hu)).2.2.1
  · intro r hr' hh
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hh
    obtain ⟨j, hj, _, hok⟩ := run_rounds_mem hs hr'
    exact (run_z_mem (hok.2 u hu)).2.2.2.1
  · -- z_ne_prev
    intro i j hij hj hh
    rw [run_getD hj] at hh ⊢
    rw [run_getD (hij.trans hj)]
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hh
    have h1 := (run_z_mem ((hs.rounds j hj).2 u hu)).2.2.2.2
    intro heq
    apply h1
    rw [heq]
    exact List.mem_map_of_mem (run_mem_take hij hj)
  · -- c_ne_prev
    intro i j hij hj hh
    rw [run_getD (hij.trans hj)] at hh ⊢
    rw [run_getD hj]
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hh
    have h1 := (hs.rounds j hj).1.2.2.2.2.1
    intro heq
    apply h1
    rw [heq]
    unfold temps
    rw [List.mem_filterMap]
    exact ⟨_, run_mem_take hij hj, by simp [hu]⟩
  · -- z_avail
    intro j hj u hu
    rw [run_getD hj] at hu ⊢
    exact (run_z_mem ((hs.rounds j hj).2 u hu)).1

end Final

/-! ### Probability of one round -/

section Factor

variable {q : ℕ} {x : V → ℕ} {a b : ℕ} {A : Finset V}

private theorem run_inv_le {N M : ℕ} (hM : 0 < M) (h : M ≤ 8 * N) :
    ((N : ℝ))⁻¹ ≤ 8 / (M : ℝ) := by
  have hN : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  rw [le_div_iff₀ (by exact_mod_cast hM), inv_mul_le_iff₀ hN]
  exact_mod_cast (by omega : M ≤ N * 8)

omit [Fintype V] [DecidableEq V] in
private theorem run_flatMap_split {R : List (Round V)} {n : ℕ} (hn : n < R.length) :
    R.flatMap Round.choices = (R.take n).flatMap Round.choices ++
      (R[n].choices ++ (R.drop (n + 1)).flatMap Round.choices) := by
  conv_lhs => rw [← List.take_append_drop n R, List.drop_eq_getElem_cons hn]
  simp only [List.flatMap_append, List.flatMap_cons]

omit [Fintype V] [DecidableEq V] in
private theorem run_choices_cons (r : Round V) : ∃ t, r.choices = r.c :: t := by
  unfold Round.choices
  split <;> exact ⟨_, rfl⟩

/-- The probability of the choices of one round, made at a reachable state
with nothing pending: `8/q` for the marker, `8/E` for a temporary name. -/
private theorem run_factor (hD : IslandDense G L q) (hq : islandQ ≤ q) (hx : x ∈ Ω G L)
    (hE : 65 ≤ exc x) (hAE : A.card ≤ exc x + 1) {s : PState V}
    (hs : run_PInv G L q x a b A s) (hp : s.pend = none) {r : Round V}
    (hr : run_RoundOK G L q x a b A s.done r) (hc : r.c ∈ opts G L q x a b s) :
    Choice.wt (opts G L q x a b) (step L x) s r.choices ≤
      8 / q * (if r.hold.isSome then 8 / (exc x : ℝ) else 1) := by
  have hopt0 := run_opts_none (G := G) (L := L) (q := q) x a b hp
  rw [hopt0] at hc
  split_ifs at hc with hrem
  · simp at hc
  have hne : s.rem.Nonempty := Finset.nonempty_iff_ne_empty.2 hrem
  have hopt : opts G L q x a b s = optC G L q x a b s := by rw [hopt0, if_neg hrem]
  have hst : run_started s = s.done.length := by simp [run_started, hp]
  have hjA : 10 ^ s.done.length ≤ A.card := by
    have h1 := hs.pow_rem
    rw [hst] at h1
    have h3 := Nat.le_mul_of_pos_right (10 ^ s.done.length) hne.card_pos
    omega
  have hj : 10 ^ s.done.length ≤ Fintype.card V := hjA.trans (Finset.card_le_univ A)
  have hC := optC_card hD hq hx a b s hne hj
  have hq0 : 0 < q := by simp only [islandQ] at hq; omega
  have hfC : ((optC G L q x a b s).card : ℝ)⁻¹ ≤ 8 / q := run_inv_le hq0 hC
  obtain ⟨hmk, _⟩ := hr
  have hhold : r.hold = holder x r.c := hmk.2.2.2.2.2.2.1
  rcases hh : r.hold with _ | u
  · simp only [Round.choices, hh, Choice.wt, Option.isSome_none, Bool.false_eq_true,
      if_false, mul_one]
    rw [hopt]
    exact hfC
  · have hhs : holder x r.c = some u := by rw [← hhold, hh]
    simp only [Round.choices, hh, Choice.wt, Option.isSome_some, if_true, mul_one]
    rw [hopt, run_step_none_some x hp hhs, run_opts_some x a b rfl]
    have hu := (run_eligible_holder x hmk.2.2.2.2.2.1 hhs).2
    have hZ := optZ_card hD hx a b r.c _ hu hE (hjA.trans hAE)
    have hfZ := run_inv_le (by omega : 0 < exc x) hZ
    exact mul_le_mul hfC hfZ (inv_nonneg.2 (Nat.cast_nonneg _)) (by positivity)

/-- The factor of round `n` of a complete valid sequence. -/
private theorem run_prefix_step (hD : IslandDense G L q) (hq : islandQ ≤ q) (hx : x ∈ Ω G L)
    (hE : 65 ≤ exc x) (hAE : A.card ≤ exc x + 1) (hA : A.Nonempty) {π : List ℕ}
    (hVF : run_VF (opts G L q x a b) (step L x) (start A) π)
    (hI : run_PInv G L q x a b A (Choice.run (step L x) (start A) π))
    (hfull : π = (Choice.run (step L x) (start A) π).done.flatMap Round.choices)
    {n : ℕ} (hn : n < (Choice.run (step L x) (start A) π).done.length) :
    Choice.wt (opts G L q x a b) (step L x)
        (Choice.run (step L x) (start A)
          (((Choice.run (step L x) (start A) π).done.take n).flatMap Round.choices))
        ((Choice.run (step L x) (start A) π).done[n]).choices ≤
      8 / q * (if ((Choice.run (step L x) (start A) π).done[n]).hold.isSome then
        8 / (exc x : ℝ) else 1) := by
  obtain ⟨hd, hpn⟩ := run_hist (L := L) x A π n hn.le
  have hok := hI.rounds n hn
  set R := (Choice.run (step L x) (start A) π).done with hR
  have hsplit : π = (R.take n).flatMap Round.choices ++
      (R[n].choices ++ (R.drop (n + 1)).flatMap Round.choices) := by
    conv_lhs => rw [hfull]
    exact run_flatMap_split hn
  rw [hsplit] at hVF
  obtain ⟨hV1, hV2⟩ := run_VF_append.1 hVF
  obtain ⟨hV3, _⟩ := run_VF_append.1 hV2
  obtain ⟨t, ht⟩ := run_choices_cons R[n]
  rw [ht] at hV3
  have hc := (run_VF_cons.1 hV3).1
  have hIs := run_PInv_run (run_PInv_start (G := G) (L := L) (q := q) (x := x) (a := a) (b := b) hA) hV1
  rw [← hd] at hok
  exact run_factor hD hq hx hE hAE hIs hpn hok hc

end Factor

/-! ### The data of a large inversion -/

section LargeFacts

variable [Nonempty V] {q : ℕ} {e : (V → ℕ) × (V → ℕ)}

private theorem run_root_mem (he : e ∈ Inv G L) : root e ∈ changed univ e.1 e.2 := by
  have h : (changed univ e.1 e.2).Nonempty := inv_nonempty (x := e.1) (x' := e.2) he
  exact Classical.epsilon_spec (p := fun v => v ∈ changed univ e.1 e.2) h

private theorem run_facts (he : e ∈ Inv G L) (hl : Large e) :
    e.1 ∈ Ω G L ∧ 65 ≤ exc e.1 ∧ (clsA e).card ≤ exc e.1 + 1 ∧ (clsA e).Nonempty := by
  have hr := run_root_mem he
  refine ⟨(inv_proper (x := e.1) (x' := e.2) he).1, ?_, ?_, ?_⟩
  · have h1 := inv_card_le (x := e.1) (x' := e.2) he hr
    have h2 : 67 ≤ (changed univ e.1 e.2).card := hl
    unfold exc; omega
  · calc (clsA e).card ≤ mult e.1 (nameA e) := by
          unfold clsA mult
          apply Finset.card_le_card
          intro v hv
          simp only [Finset.mem_filter] at hv ⊢
          exact ⟨Finset.mem_univ _, hv.2⟩
      _ ≤ exc e.1 + 1 := mult_le_exc _ _
  · exact ⟨root e, Finset.mem_filter.2 ⟨hr, rfl⟩⟩

/-- A complete plan is a valid sequence ending at a terminal reachable state. -/
private theorem run_plan_state (hD : IslandDense G L q) (hq : islandQ ≤ q) (he : e ∈ Inv G L)
    (hl : Large e) {π : List ℕ} (hπ : π ∈ plansOf G L q e) :
    run_VF (opts G L q e.1 (nameA e) (nameB e)) (step L e.1) (start (clsA e)) π ∧
    run_PInv G L q e.1 (nameA e) (nameB e) (clsA e)
      (Choice.run (step L e.1) (start (clsA e)) π) ∧
    (Choice.run (step L e.1) (start (clsA e)) π).pend = none ∧
    (Choice.run (step L e.1) (start (clsA e)) π).rem = ∅ := by
  obtain ⟨hx, hE, hAE, hA⟩ := run_facts he hl
  obtain ⟨hv, hend⟩ := Choice.mem_plans _ _ hπ
  have hVF : run_VF (opts G L q e.1 (nameA e) (nameB e)) (step L e.1) (start (clsA e)) π := hv
  have hI := run_PInv_run (run_PInv_start (G := G) (L := L) (q := q) (x := e.1) (a := nameA e)
    (b := nameB e) hA) hVF
  have hP := run_pot_run hVF
  have hP0 : run_pot (start (clsA e)) = 2 * (clsA e).card := by simp [run_pot, start]
  have hlen : π.length ≠ 2 * (clsA e).card + 1 := by omega
  have h0 := hend.resolve_left hlen
  exact ⟨hVF, hI, run_terminal hD hq hx hE hAE hI h0⟩

end LargeFacts


section Main

variable [Nonempty V] {q : ℕ} {e : (V → ℕ) × (V → ℕ)}

theorem root_mem (he : e ∈ Inv G L) : root e ∈ changed univ e.1 e.2 := by
  have h : (changed univ e.1 e.2).Nonempty := inv_nonempty (x := e.1) (x' := e.2) he
  exact Classical.epsilon_spec (p := fun v => v ∈ changed univ e.1 e.2) h

/-- Every complete plan of a large inversion finishes with good rounds and
consists exactly of their choices. -/
theorem plan_good (hD : IslandDense G L q) (hq : islandQ ≤ q) (he : e ∈ Inv G L) (hl : Large e)
    {π : List ℕ} (hπ : π ∈ plansOf G L q e) :
    GoodRounds G L q e.1 (nameA e) (nameB e) (clsA e) (roundsOf L e π) ∧
      π = (roundsOf L e π).flatMap Round.choices := by
  obtain ⟨_, hI, hp, hr⟩ := run_plan_state hD hq he hl hπ
  obtain ⟨_, _, _, hA⟩ := run_facts he hl
  refine ⟨run_good hA hI hp hr, ?_⟩
  have h1 := run_decomp_start (L := L) e.1 (clsA e) π
  have h2 : run_pc (Choice.run (step L e.1) (start (clsA e)) π) = [] := by simp [run_pc, hp]
  rw [h2, List.append_nil] at h1
  exact h1.symm

/-- The probability of the choices of the first `n` rounds: a factor `8/q`
per marker and `8/E` per temporary name. -/
theorem plan_prefix (hD : IslandDense G L q) (hq : islandQ ≤ q) (he : e ∈ Inv G L) (hl : Large e)
    {π : List ℕ} (hπ : π ∈ plansOf G L q e) (n : ℕ) (hn : n ≤ (roundsOf L e π).length) :
    wtOf G L q e (((roundsOf L e π).take n).flatMap Round.choices) ≤
      ∏ j ∈ range n, ((8 : ℝ) / q *
        (if ((roundsOf L e π).getD j default).hold.isSome then 8 / (exc e.1 : ℝ) else 1)) := by
  obtain ⟨hx, hE, hAE, hA⟩ := run_facts he hl
  obtain ⟨hVF, hI, -, -⟩ := run_plan_state hD hq he hl hπ
  have hfull := (plan_good hD hq he hl hπ).2
  induction n with
  | zero => simp [wtOf, Choice.wt]
  | succ n ih =>
    have hn' : n < (roundsOf L e π).length := by omega
    rw [Finset.prod_range_succ, run_getD hn', List.take_succ_eq_append_getElem hn',
      List.flatMap_append, List.flatMap_singleton]
    unfold wtOf
    rw [Choice.wt_append]
    refine mul_le_mul (ih (by omega)) ?_ (Choice.wt_nonneg _ _ _ _) ?_
    · exact run_prefix_step hD hq hx hE hAE hA hVF hI hfull hn'
    · exact Finset.prod_nonneg fun j _ => by positivity

end Main

end Endpoint.External
