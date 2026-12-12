import Endpoint.KeyData

/-! # The record of a visit determines the label sequence

Based on the reverse reconstruction argument in the parallel development. Two runs
of canonical routes of good sources realising the same visit with the same record
have the same label sequence (and, on the second half, the same tracked sites).

Every label is read from the record: the boundary and singleton lists, the islands with
their supports, `hset` and the donor order are functions of the discovery record, `T` and
`H_0` (`kd_main`); a moved site still has its original colour, recorded at its block or in
`H_0`/`H_1`; the vector is read from the flags (`kd_islFlag`); the `H₁` moves are the sorted
recorded `H_1` (`kd_lab_h1`). The visited colouring itself is not needed.
-/

open Finset ColoringFiveQuarters Endpoint.External.Route Endpoint.External.RouteModel
  Endpoint.External.Compression Endpoint.External.Discovery Endpoint.External.Fine
  Endpoint.External.RouteChain Endpoint.External.RouteExplore

noncomputable section

namespace Endpoint.External.RouteVisits

universe u

variable {W : Type u} [Fintype W] [LinearOrder W] {G : SimpleGraph W} [DecidableRel G.Adj]
  {q : ℕ}

section Run

variable {P : Endpoint.External.BlockPartition G q} (S : Setup P) {τ : ℕ} {l : List (State W)}

private lemma kd_tC : S.tC = S.bList.length + S.sList.length := rfl
private lemma kd_tD : S.tD = S.bList.length + S.sList.length + S.m := rfl
private lemma kd_tH : S.tH = S.bList.length + S.sList.length + S.m + 1 := rfl
private lemma kd_tR : S.tR = S.bList.length + S.sList.length + S.m + 1 + S.hset.card := rfl

private lemma kd_step (hl : l ∈ S.chain.runs 0 τ S.init) {k : ℕ} (hk : k < τ) :
    S.at' l (k + 1) ∈ S.opts k (S.at' l k) := by
  have h := S.chain.step_mem hl hk
  rw [zero_add] at h
  exact h

omit [Fintype W] [LinearOrder W] in
private lemma kd_getElem_mem_take (L : List W) (i : ℕ) (h : i < L.length) :
    L[i] ∈ L.take (i + 1) :=
  List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩

omit [Fintype W] [LinearOrder W] in
private lemma kd_not_mem_take {L : List W} (hn : L.Nodup) {i : ℕ} (h : i < L.length) :
    L[i] ∉ L.take i := by
  intro hm
  rw [List.mem_take_iff_getElem] at hm
  obtain ⟨i', hi', e⟩ := hm
  have := (List.Nodup.getElem_inj_iff hn).mp e
  omega

private lemma kd_opts_snd {k : ℕ} (hk : k ≠ S.tD) {st st' : State W} (h : st' ∈ S.opts k st) :
    st'.2 = st.2 := by
  unfold Setup.opts at h
  split_ifs at h
  all_goals first
    | (obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h; rfl)
    | (rw [Finset.mem_singleton.mp h])

open scoped Classical in
private lemma kd_opts_tD (st : State W) :
    S.opts S.tD st = (S.goodVectors st.1).image fun v => (st.1, List.ofFn v) := by
  have h1 : ¬ S.tD < S.bList.length := by rw [kd_tD]; omega
  have h2 : ¬ S.tD - S.bList.length < S.sList.length := by rw [kd_tD]; omega
  have h3 : ¬ S.tD - S.tC < S.m := by rw [kd_tD, kd_tC]; omega
  unfold Setup.opts
  rw [dif_neg h1, dif_neg h2, dif_neg h3, if_pos rfl]

private lemma kd_opts_h1 {r : ℕ} (hr : r < S.hset.card) (st : State W) :
    S.opts (S.tH + r) st = if h : (S.pending st.1 st.2).Nonempty then
      ((avail G (unifList q) st.1 ((S.pending st.1 st.2).min' h)) \
          ({S.a, S.b} ∪ Setup.donorColors st.2)).image
        fun c => (recolor st.1 ((S.pending st.1 st.2).min' h) c, st.2)
    else {st} := by
  have h1 : ¬ (S.tH + r < S.bList.length) := by rw [kd_tH]; omega
  have h2 : ¬ (S.tH + r - S.bList.length < S.sList.length) := by rw [kd_tH]; omega
  have h3 : ¬ (S.tH + r - S.tC < S.m) := by rw [kd_tH, kd_tC]; omega
  have h4 : ¬ (S.tH + r = S.tD) := by rw [kd_tH, kd_tD]; omega
  have h5 : S.tH + r < S.tR := by rw [kd_tH, kd_tR]; omega
  unfold Setup.opts
  rw [dif_neg h1, dif_neg h2, dif_neg h3, if_neg h4, if_pos h5]

/-- Before the donor step the vector is empty and only the sites moved so far differ
from the original colouring. -/
private lemma kd_early (hl : l ∈ S.chain.runs 0 τ S.init) :
    ∀ k, k ≤ τ → k ≤ S.tD → (S.at' l k).2 = [] ∧ ∀ w, (S.at' l k).1 w ≠ S.X w →
      w ∈ S.bList.take k ∨ w ∈ S.sList.take (k - S.bList.length) ∨
        ∃ i : Fin S.m, S.tC + i.val < k ∧ w ∈ S.Y i := by
  intro k
  induction k with
  | zero => intro _ _; exact ⟨rfl, fun w hw => absurd rfl hw⟩
  | succ k ih =>
    intro hkτ hkD
    obtain ⟨ih2, ih1⟩ := ih (by omega) (by omega)
    have mono : ∀ w, (w ∈ S.bList.take k ∨ w ∈ S.sList.take (k - S.bList.length) ∨
        ∃ i : Fin S.m, S.tC + i.val < k ∧ w ∈ S.Y i) →
        (w ∈ S.bList.take (k + 1) ∨ w ∈ S.sList.take (k + 1 - S.bList.length) ∨
        ∃ i : Fin S.m, S.tC + i.val < k + 1 ∧ w ∈ S.Y i) := by
      rintro w (h | h | ⟨i, hi, hw⟩)
      · exact Or.inl (List.take_subset_take_left _ (Nat.le_succ k) h)
      · exact Or.inr (Or.inl (List.take_subset_take_left _ (by omega) h))
      · exact Or.inr (Or.inr ⟨i, by omega, hw⟩)
    have h := kd_step S hl (k := k) (by omega)
    unfold Setup.opts at h
    by_cases h₁ : k < S.bList.length
    · rw [dif_pos h₁] at h
      obtain ⟨c, -, e⟩ := Finset.mem_image.mp h
      rw [← e]
      refine ⟨ih2, fun w hw => ?_⟩
      by_cases hwv : w = S.bList[k]
      · subst hwv
        exact Or.inl (kd_getElem_mem_take _ _ _)
      · dsimp only [recolor] at hw
        rw [Function.update_of_ne hwv] at hw
        exact mono w (ih1 w hw)
    rw [dif_neg h₁] at h
    by_cases h₂ : k - S.bList.length < S.sList.length
    · rw [dif_pos h₂] at h
      obtain ⟨c, -, e⟩ := Finset.mem_image.mp h
      rw [← e]
      refine ⟨ih2, fun w hw => ?_⟩
      by_cases hwv : w = S.sList[k - S.bList.length]
      · subst hwv
        refine Or.inr (Or.inl ?_)
        rw [show k + 1 - S.bList.length = k - S.bList.length + 1 by omega]
        exact kd_getElem_mem_take _ _ _
      · dsimp only [recolor] at hw
        rw [Function.update_of_ne hwv] at hw
        exact mono w (ih1 w hw)
    rw [dif_neg h₂] at h
    have h₃ : k - S.tC < S.m := by rw [kd_tC]; rw [kd_tD] at hkD; omega
    rw [dif_pos h₃] at h
    split_ifs at h with h127
    · obtain ⟨y, hy, e⟩ := Finset.mem_image.mp h
      rw [← e]
      unfold completions at hy
      rw [Finset.mem_filter] at hy
      refine ⟨ih2, fun w hw => ?_⟩
      by_cases hwY : w ∈ S.Y ⟨k - S.tC, h₃⟩
      · refine Or.inr (Or.inr ⟨⟨k - S.tC, h₃⟩, ?_, hwY⟩)
        simp only
        rw [kd_tC] at h₃ ⊢
        omega
      · dsimp only at hw
        rw [hy.2.1 w hwY] at hw
        exact mono w (ih1 w hw)
    · rw [Finset.mem_singleton.mp h]
      exact ⟨ih2, fun w hw => mono w (ih1 w hw)⟩

/-- After the donor step the vector does not change. -/
private lemma kd_snd_late (hl : l ∈ S.chain.runs 0 τ S.init) :
    ∀ k, S.tD < k → k ≤ τ → (S.at' l k).2 = (S.at' l (S.tD + 1)).2 := by
  intro k hk
  induction k, (show S.tD + 1 ≤ k by omega) using Nat.le_induction with
  | base => intro _; rfl
  | succ k hk' ih =>
    intro hkτ
    rw [kd_opts_snd S (by omega) (kd_step S hl (k := k) (by omega))]
    exact ih (by omega) (by omega)

/-- The donor step keeps the colouring and draws a vector of length `m'`. -/
private lemma kd_donor (hl : l ∈ S.chain.runs 0 τ S.init) (hτ : S.tD < τ) :
    (S.at' l (S.tD + 1)).1 = (S.at' l S.tD).1 ∧ (S.at' l (S.tD + 1)).2.length = S.m' := by
  classical
  have h := kd_step S hl (k := S.tD) hτ
  rw [kd_opts_tD] at h
  obtain ⟨v, -, e⟩ := Finset.mem_image.mp h
  rw [← e]
  exact ⟨rfl, List.length_ofFn⟩

/-- A boundary site still has its original colour when it is moved. -/
private lemma kd_colB (hS : S.Valid) (hl : l ∈ S.chain.runs 0 τ S.init) {k : ℕ} (hk : k < τ)
    (hkB : k < S.bList.length) : (S.at' l k).1 S.bList[k] = S.X S.bList[k] := by
  by_contra hne
  rcases (kd_early S hl k hk.le (by rw [kd_tD]; omega)).2 _ hne with h | h | ⟨i, hi, -⟩
  · exact kd_not_mem_take hS.bnodup hkB h
  · rw [show k - S.bList.length = 0 by omega, List.take_zero] at h
    simp at h
  · rw [kd_tC] at hi
    omega

/-- A singleton site still has its original colour when it is moved. -/
private lemma kd_colS (hS : S.Valid) (hl : l ∈ S.chain.runs 0 τ S.init) {k : ℕ} (hk : k < τ)
    (hk1 : S.bList.length ≤ k) (hk2 : k - S.bList.length < S.sList.length) :
    (S.at' l k).1 S.sList[k - S.bList.length] = S.X S.sList[k - S.bList.length] := by
  by_contra hne
  rcases (kd_early S hl k hk.le (by rw [kd_tD]; omega)).2 _ hne with h | h | ⟨i, hi, -⟩
  · exact Finset.disjoint_left.mp hS.bs (List.mem_toFinset.mpr (List.mem_of_mem_take h))
      (List.mem_toFinset.mpr (List.getElem_mem _))
  · exact kd_not_mem_take hS.snodup hk2 h
  · rw [kd_tC] at hi
    omega

/-- A site of `hset` off the singleton lists keeps its colour until the donor step. -/
private lemma kd_colH (hS : S.Valid) (hl : l ∈ S.chain.runs 0 τ S.init) (hτ : S.tD ≤ τ)
    {s : W} (hs : s ∈ S.hset) (hsB : s ∉ S.bList) (hsS : s ∉ S.sList) :
    (S.at' l S.tD).1 s = S.X s := by
  by_contra hne
  rcases (kd_early S hl S.tD hτ le_rfl).2 _ hne with h | h | ⟨i, -, hi⟩
  · exact hsB (List.mem_of_mem_take h)
  · exact hsS (List.mem_of_mem_take h)
  · exact Finset.disjoint_left.mp (hS.island_off i) hi (by simp [hs])

private lemma kd_pending_recolor (hS : S.Valid) {c : W → ℕ} {v : List (ℕ × ℕ)} {s₀ : W}
    (hs₀ : s₀ ∈ S.hset) {col : ℕ} (ha : col ≠ S.a) (hb : col ≠ S.b) :
    S.pending (recolor c s₀ col) v = (S.pending c v).erase s₀ := by
  ext s
  rw [mem_erase]
  unfold Setup.pending
  rw [mem_filter, mem_filter]
  simp only [recolor]
  by_cases hs : s = s₀
  · subst hs
    simp [ha, hb]
  · have hu : ∀ i : Fin S.m', ∀ u ∈ S.DY i, u ≠ s₀ := by
      intro i u hu e
      subst e
      exact disjoint_left.mp (hS.island_off (S.don i)) hu (by simp [hs₀])
    rw [Function.update_of_ne hs]
    constructor
    · rintro ⟨h1, h2, i, u, hu', hadj, hc⟩
      exact ⟨hs, h1, h2, i, u, hu', hadj, by rwa [Function.update_of_ne (hu i u hu')] at hc⟩
    · rintro ⟨-, h1, h2, i, u, hu', hadj, hc⟩
      exact ⟨h1, h2, i, u, hu', hadj, by rwa [Function.update_of_ne (hu i u hu')]⟩

omit [Fintype W] in
private lemma kd_min'_drop {L : List W} (hs : L.Pairwise (· ≤ ·)) {r : ℕ} (hr : r < L.length)
    (h : (L.drop r).toFinset.Nonempty) : (L.drop r).toFinset.min' h = L[r] := by
  have hd := List.drop_eq_getElem_cons hr
  have hp : (L.drop r).Pairwise (· ≤ ·) := hs.drop
  rw [hd] at hp
  apply le_antisymm
  · apply Finset.min'_le
    rw [List.mem_toFinset, hd]
    exact List.mem_cons_self
  · apply Finset.le_min'
    intro y hy
    rw [List.mem_toFinset, hd, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact le_rfl
    · exact (List.pairwise_cons.mp hp).1 y hy

omit [Fintype W] in
private lemma kd_drop_erase {L : List W} (hn : L.Nodup) {r : ℕ} (hr : r < L.length) :
    (L.drop r).toFinset.erase L[r] = (L.drop (r + 1)).toFinset := by
  have hd := List.drop_eq_getElem_cons hr
  have hnd : (L.drop r).Nodup := List.Nodup.sublist (List.drop_sublist _ _) hn
  rw [hd] at hnd ⊢
  rw [List.toFinset_cons, Finset.erase_insert]
  rw [List.mem_toFinset]
  exact (List.nodup_cons.mp hnd).1

omit [Fintype W] in
private lemma kd_min'_eq_of_eq {s t : Finset W} (e : s = t) (hs : s.Nonempty) (ht : t.Nonempty) :
    s.min' hs = t.min' ht := by
  subst e
  rfl

/-- The `H₁` stage of a run: the pending set loses its least site at every step and only
these sites change colour. -/
private lemma kd_h1 (hS : S.Valid) (hl : l ∈ S.chain.runs 0 τ S.init) (hτ : S.tH ≤ τ) :
    ∀ r, S.tH + r ≤ τ → r ≤ S.hset.card →
      (S.at' l (S.tH + r)).2 = (S.at' l S.tH).2 ∧
      S.pending (S.at' l (S.tH + r)).1 (S.at' l S.tH).2 = ((S.h1List l).drop r).toFinset ∧
      ∀ w, w ∉ (S.h1List l).take r → (S.at' l (S.tH + r)).1 w = (S.at' l S.tD).1 w := by
  have hL : (S.h1List l).Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hLn : (S.h1List l).Nodup := Finset.sort_nodup _ _
  have hD1 : (S.at' l S.tH).1 = (S.at' l S.tD).1 :=
    (kd_donor S hl (by rw [kd_tH] at hτ; rw [kd_tD]; omega)).1
  intro r
  induction r with
  | zero =>
    intro _ _
    refine ⟨rfl, ?_, fun w _ => by rw [Nat.add_zero, hD1]⟩
    rw [Nat.add_zero, List.drop_zero, Setup.h1List, Finset.sort_toFinset, hD1]
  | succ r ih =>
    intro hrτ hr
    obtain ⟨ih1, ih2, ih3⟩ := ih (by omega) (by omega)
    have h := kd_step S hl (k := S.tH + r) (by omega)
    rw [kd_opts_h1 S (by omega)] at h
    have hpe : S.pending (S.at' l (S.tH + r)).1 (S.at' l (S.tH + r)).2 =
        ((S.h1List l).drop r).toFinset := by rw [ih1, ih2]
    split_ifs at h with hne
    · obtain ⟨c, hc, e⟩ := Finset.mem_image.mp h
      have hlt : r < (S.h1List l).length := by
        by_contra hc'
        rw [hpe, List.drop_eq_nil_of_le (by omega)] at hne
        simp at hne
      have hm : (S.pending (S.at' l (S.tH + r)).1 (S.at' l (S.tH + r)).2).min' hne =
          (S.h1List l)[r] := by
        rw [kd_min'_eq_of_eq hpe hne (hpe ▸ hne), kd_min'_drop hL hlt]
      rw [hm] at e hc
      rw [← add_assoc, ← e]
      refine ⟨ih1, ?_, ?_⟩
      · have hmem : (S.h1List l)[r] ∈ S.hset := by
          have := (S.h1_mem l).mp (List.getElem_mem hlt)
          exact (Finset.mem_filter.mp this).1
        simp only [mem_sdiff, mem_union, mem_insert, mem_singleton, not_or] at hc
        show S.pending (recolor _ _ c) _ = _
        rw [kd_pending_recolor S hS hmem hc.2.1.1 hc.2.1.2, ih2, kd_drop_erase hLn hlt]
      · intro w hw
        have hw1 : w ≠ (S.h1List l)[r] := fun e' =>
          hw (e' ▸ kd_getElem_mem_take _ _ _)
        have hw2 : w ∉ (S.h1List l).take r := fun h' =>
          hw (List.take_subset_take_left _ (Nat.le_succ r) h')
        show recolor _ _ c w = _
        rw [recolor, Function.update_of_ne hw1]
        exact ih3 w hw2
    · rw [← add_assoc, Finset.mem_singleton.mp h]
      refine ⟨ih1, ?_, fun w hw => ih3 w fun h' =>
        hw (List.take_subset_take_left _ (Nat.le_succ r) h')⟩
      rw [ih2]
      rw [hpe, Finset.not_nonempty_iff_eq_empty, List.toFinset_eq_empty_iff,
        List.drop_eq_nil_iff] at hne
      rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]

/-! The labels of the phases. -/

private lemma kd_lab_b {k : ℕ} (h : k < S.bList.length) (st st' : State W) :
    S.label k st st' = .draw S.bList[k] (st.1 S.bList[k]) := by
  unfold Setup.label
  rw [dif_pos h]

private lemma kd_lab_s {k : ℕ} (h1 : S.bList.length ≤ k) (h2 : k - S.bList.length < S.sList.length)
    (st st' : State W) :
    S.label k st st' = .draw S.sList[k - S.bList.length] (st.1 S.sList[k - S.bList.length]) := by
  unfold Setup.label
  rw [dif_neg (by omega), dif_pos h2]

private lemma kd_lab_c {k : ℕ} (h1 : S.tC ≤ k) (h3 : k - S.tC < S.m) (st st' : State W) :
    S.label k st st' = if 127 < (S.zA ⟨k - S.tC, h3⟩).card + (S.zB ⟨k - S.tC, h3⟩).card then
      .redraw S.a S.b (S.Y ⟨k - S.tC, h3⟩) (S.zA ⟨k - S.tC, h3⟩) (S.zB ⟨k - S.tC, h3⟩)
        (S.RA ⟨k - S.tC, h3⟩) (S.RB ⟨k - S.tC, h3⟩) else .stay := by
  rw [kd_tC] at h1
  unfold Setup.label
  rw [dif_neg (by omega), dif_neg (by omega), dif_pos h3]

private lemma kd_lab_d (st st' : State W) : S.label S.tD st st' = .vector st'.2 := by
  unfold Setup.label
  rw [dif_neg (by rw [kd_tD]; omega), dif_neg (by rw [kd_tD]; omega),
    dif_neg (by rw [kd_tD, kd_tC]; omega), if_pos rfl]

private lemma kd_lab_r {k : ℕ} (h1 : S.tR ≤ k) (h5 : k - S.tR < S.m') (st st' : State W) :
    S.label k st st' = .swap S.a S.b (S.DY ⟨k - S.tR, h5⟩) (Setup.pairOf st.2 (k - S.tR)) := by
  rw [kd_tR] at h1
  unfold Setup.label
  rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by rw [kd_tC]; omega),
    if_neg (by rw [kd_tD]; omega), if_neg (by rw [kd_tR]; omega), dif_pos h5]

private lemma kd_lab_end {k : ℕ} (h1 : S.tR + S.m' ≤ k) (st st' : State W) :
    S.label k st st' = .stay := by
  rw [kd_tR] at h1
  unfold Setup.label
  rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by rw [kd_tC]; omega),
    if_neg (by rw [kd_tD]; omega), if_neg (by rw [kd_tR]; omega), dif_neg (by rw [kd_tR]; omega)]

/-- The label of an `H₁` step: the next site of the sorted pending list with its colour at
the donor step, or `stay`. -/
private lemma kd_lab_h1 (hS : S.Valid) (hl : l ∈ S.chain.runs 0 τ S.init) {r : ℕ}
    (hr : r < S.hset.card) (hrτ : S.tH + r < τ) :
    S.label (S.tH + r) (S.at' l (S.tH + r)) (S.at' l (S.tH + r + 1)) =
      if h : r < (S.h1List l).length then
        .draw (S.h1List l)[r] ((S.at' l S.tD).1 (S.h1List l)[r]) else .stay := by
  obtain ⟨e2, ep, ec⟩ := kd_h1 S hS hl (by omega) r hrτ.le hr.le
  have hL : (S.h1List l).Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hLn : (S.h1List l).Nodup := Finset.sort_nodup _ _
  unfold Setup.label
  rw [dif_neg (by rw [kd_tH]; omega), dif_neg (by rw [kd_tH]; omega),
    dif_neg (by rw [kd_tH, kd_tC]; omega), if_neg (by rw [kd_tH, kd_tD]; omega),
    if_pos (by rw [kd_tH, kd_tR]; rw [kd_tH] at hrτ; omega)]
  rw [e2, ep]
  by_cases h : r < (S.h1List l).length
  · have hne : ((S.h1List l).drop r).toFinset.Nonempty :=
      ⟨_, List.mem_toFinset.mpr (by rw [List.drop_eq_getElem_cons h]; exact List.mem_cons_self)⟩
    rw [dif_pos hne, dif_pos h, kd_min'_drop hL h hne, ec _ (kd_not_mem_take hLn h)]
  · have hne : ¬ ((S.h1List l).drop r).toFinset.Nonempty := by
      rw [List.drop_eq_nil_of_le (by omega)]
      simp
    rw [dif_neg hne, dif_neg h]

/-- Index versions of the phase labels. -/
private lemma kd_lab_s' {k i : ℕ} (hk : k = S.bList.length + i) (h2 : i < S.sList.length)
    (st st' : State W) : S.label k st st' = .draw S.sList[i] (st.1 S.sList[i]) := by
  subst hk
  rw [kd_lab_s S (by omega) (by simpa using h2)]
  simp

private lemma kd_colS' (hS : S.Valid) (hl : l ∈ S.chain.runs 0 τ S.init) {k i : ℕ} (hk : k < τ)
    (hki : k = S.bList.length + i) (h2 : i < S.sList.length) :
    (S.at' l k).1 S.sList[i] = S.X S.sList[i] := by
  subst hki
  have := kd_colS S hS hl hk (by omega) (by simpa using h2)
  simpa using this

private lemma kd_lab_c' {k i : ℕ} (hk : k = S.tC + i) (h3 : i < S.m) (st st' : State W) :
    S.label k st st' = if 127 < (S.zA ⟨i, h3⟩).card + (S.zB ⟨i, h3⟩).card then
      .redraw S.a S.b (S.Y ⟨i, h3⟩) (S.zA ⟨i, h3⟩) (S.zB ⟨i, h3⟩)
        (S.RA ⟨i, h3⟩) (S.RB ⟨i, h3⟩) else .stay := by
  subst hk
  have h3' : S.tC + i - S.tC < S.m := by simpa using h3
  rw [kd_lab_c S (by omega) h3']
  have e : (⟨S.tC + i - S.tC, h3'⟩ : Fin S.m) = ⟨i, h3⟩ := Fin.ext (by simp)
  rw [e]

private lemma kd_lab_r' {k i : ℕ} (hk : k = S.tR + i) (h5 : i < S.m') (st st' : State W) :
    S.label k st st' = .swap S.a S.b (S.DY ⟨i, h5⟩) (Setup.pairOf st.2 i) := by
  subst hk
  have h5' : S.tR + i - S.tR < S.m' := by simpa using h5
  rw [kd_lab_r S (by omega) h5']
  have e : (⟨S.tR + i - S.tR, h5'⟩ : Fin S.m') = ⟨i, h5⟩ := Fin.ext (by simp)
  rw [e]
  simp

end Run

/-! ## Flags carry the donor pairs -/

/-- The donor pair carried by a flag. -/
private def kdPair : Flag → ℕ × ℕ
  | Flag.pend e => e
  | Flag.pendComp e => e
  | Flag.repl e => e
  | Flag.replComp e => e
  | _ => (0, 0)

private lemma kd_islFlag {P : Endpoint.External.BlockPartition G q} (S : Setup P) {τ : ℕ}
    {l : List (State W)} (hS : S.Valid) (d : Fin S.m') (hτ : S.tD < τ) :
    kdPair (islFlag S l τ (S.don d)) = Setup.pairOf (S.at' l τ).2 d.val := by
  have h : ∃ d' : Fin S.m', S.don d' = S.don d ∧ S.tD < τ := ⟨d, rfl, hτ⟩
  unfold islFlag
  rw [dif_pos h]
  have hc : h.choose = d := hS.don_inj h.choose_spec.1
  rw [hc]
  split_ifs <;> rfl

omit [Fintype W] [LinearOrder W] in
private lemma kd_oiso_symm {N : ℕ} (C : Finset (Fin N)) (k : Fin C.card)
    (hm : C.orderEmbOfFin rfl k ∈ C) : (C.orderIsoOfFin rfl).symm ⟨C.orderEmbOfFin rfl k, hm⟩ = k := by
  rw [OrderIso.symm_apply_eq]
  apply Subtype.ext
  rw [Finset.coe_orderIsoOfFin_apply]

section Static

variable {E : Explorer G q}

private lemma kd_nodeFlag (af : ℝ) (j : W) (s : Source W) (l : List (State W)) (τ : ℕ)
    (k : Fin (disc E s.1 j).card) :
    nodeFlag E af j s l τ (Sum.inl (discIdx E s.1 j k)) =
      islFlag (setupOf E af j s.1 s.2.1 s.2.2) l τ k := by
  have hm : discIdx E s.1 j k ∈ disc E s.1 j := (disc E s.1 j).orderEmbOfFin_mem rfl k
  simp only [nodeFlag, dif_pos hm]
  congr 1
  exact kd_oiso_symm _ k hm

private lemma kd_disc_found {X : W → ℕ} {j : W} (k : Fin (disc E X j).card) :
    Sum.inl (discIdx E X j k) ∈ E.found X j :=
  List.mem_toFinset.mp (mem_filter.mp ((disc E X j).orderEmbOfFin_mem rfl k)).2

/-- Equal discovery records: the same discovered blocks with the same labels. -/
private lemma kd_found {X X' : W → ℕ} {j : W} (h : E.fullRecord X j = E.fullRecord X' j) :
    E.found X j = E.found X' j ∧ ∀ β ∈ E.found X j, E.label X β = E.label X' β := by
  have hn : (E.found X j).map (fun β => (β, E.label X β)) =
      (E.found X' j).map (fun β => (β, E.label X' β)) := congrArg Record.nodes h
  have hf : E.found X j = E.found X' j := by
    have := congrArg (List.map Prod.fst) hn
    simpa [List.map_map, Function.comp_def] using this
  refine ⟨hf, fun β hβ => ?_⟩
  rw [← hf] at hn
  exact (Prod.mk.inj (List.map_inj_left.mp hn β hβ)).2

/-- A site of a discovered block has the same pair labels in both colourings. -/
private lemma kd_lab_iff {X X' : W → ℕ} {β : Fin E.F.N ⊕ W} (e : E.label X β = E.label X' β)
    {v : W} (hv : v ∈ E.bset β) : (X v = E.a ↔ X' v = E.a) ∧ (X v = E.b ↔ X' v = E.b) := by
  constructor
  · have h1 : v ∈ (E.label X β).1 ↔ v ∈ (E.label X' β).1 := by rw [e]
    simpa only [Explorer.label, mem_filter, hv, true_and] using h1
  · have h1 : v ∈ (E.label X β).2 ↔ v ∈ (E.label X' β).2 := by rw [e]
    simpa only [Explorer.label, mem_filter, hv, true_and] using h1

omit [Fintype W] [LinearOrder W] [DecidableRel G.Adj] in
private lemma kd_eq_of_pair {x y a b : ℕ} (hx : x = a ∨ x = b) (h1 : x = a ↔ y = a)
    (h2 : x = b ↔ y = b) : x = y := by
  rcases hx with hx | hx
  · rw [hx, h1.mp hx]
  · rw [hx, h2.mp hx]

private lemma kd_RU_user {X : W → ℕ} {j v : W} (hv : v ∈ E.RU X j) : E.IsUser X v := by
  obtain ⟨β, -, hv⟩ := mem_biUnion.mp hv
  exact (mem_filter.mp hv).2

private lemma kd_RU_notH {X : W → ℕ} {j v : W} (hj : j ∈ E.core) (hv : v ∈ E.RU X j) :
    v ∉ E.H := by
  obtain ⟨β, hβ, hv⟩ := mem_biUnion.mp hv
  have hc := E.bset_core (E.found_core X hj β (List.mem_toFinset.mp hβ)) (mem_filter.mp hv).1
  simp only [Explorer.core, mem_sdiff] at hc
  exact hc.2

private lemma kd_RU_eq {X X' : W → ℕ} {j : W}
    (hlab : ∀ β ∈ E.found X j, E.label X β = E.label X' β) {v : W} (hv : v ∈ E.RU X j) :
    X v = X' v := by
  obtain ⟨β, hβ, hvu⟩ := mem_biUnion.mp hv
  have e := kd_lab_iff (hlab β (List.mem_toFinset.mp hβ)) (mem_filter.mp hvu).1
  exact kd_eq_of_pair (mem_filter.mp hvu).2 e.1 e.2

private lemma kd_isl_iff {X X' : W → ℕ} {j : W}
    (hlab : ∀ β ∈ E.found X j, E.label X β = E.label X' β) {i : Fin E.F.N}
    (hi : i ∈ disc E X j) {v : W} (hv : v ∈ E.F.Y i) :
    (X v = E.a ↔ X' v = E.a) ∧ (X v = E.b ↔ X' v = E.b) :=
  kd_lab_iff (hlab _ (List.mem_toFinset.mp (mem_filter.mp hi).2))
    (show v ∈ E.sb i from mem_union_left _ hv)

/-- Equal labelled supports of two sets of users: equal sets and equal colours. -/
private lemma kd_isup_eq {Y Y' : Finset W} {X X' : W → ℕ} (hY : ∀ v ∈ Y, E.IsUser X v)
    (hY' : ∀ v ∈ Y', E.IsUser X' v) (h : isup E Y X = isup E Y' X') :
    Y = Y' ∧ ∀ v ∈ Y, X v = X' v := by
  have h1 : ∀ v, v ∈ Y ∧ X v = E.a ↔ v ∈ Y' ∧ X' v = E.a := fun v => by
    have := congrArg (fun z => v ∈ z.1) h
    simpa only [isup, mem_filter, eq_iff_iff] using this
  have h2 : ∀ v, v ∈ Y ∧ X v = E.b ↔ v ∈ Y' ∧ X' v = E.b := fun v => by
    have := congrArg (fun z => v ∈ z.2) h
    simpa only [isup, mem_filter, eq_iff_iff] using this
  have hYY : Y = Y' := by
    ext v
    constructor
    · intro hv
      rcases hY v hv with e | e
      · exact ((h1 v).mp ⟨hv, e⟩).1
      · exact ((h2 v).mp ⟨hv, e⟩).1
    · intro hv
      rcases hY' v hv with e | e
      · exact ((h1 v).mpr ⟨hv, e⟩).1
      · exact ((h2 v).mpr ⟨hv, e⟩).1
  refine ⟨hYY, fun v hv => kd_eq_of_pair (hY v hv) ⟨fun e => ((h1 v).mp ⟨hv, e⟩).2,
    fun e => ((h1 v).mpr ⟨hYY ▸ hv, e⟩).2⟩ ⟨fun e => ((h2 v).mp ⟨hv, e⟩).2,
    fun e => ((h2 v).mpr ⟨hYY ▸ hv, e⟩).2⟩⟩

private lemma kd_pB {X X' : W → ℕ} {T : Finset W} {R R' : Finset W} (hR : R = R')
    (hsub : pairBoundary G E.a E.b T X ⊆ R) (hsub' : pairBoundary G E.a E.b T X' ⊆ R')
    (hXX : ∀ v ∈ R, X v = X' v) :
    pairBoundary G E.a E.b T X = pairBoundary G E.a E.b T X' := by
  ext w
  constructor
  · intro hw
    have e := hXX w (hsub hw)
    rw [mem_pairBoundary] at hw ⊢
    rwa [← e]
  · intro hw
    have e := hXX w (hR ▸ hsub' hw)
    rw [mem_pairBoundary] at hw ⊢
    rwa [e]

end Static

/-! ## Generic congruences for the sorted and reordered index lists -/

omit [Fintype W] [LinearOrder W] [DecidableRel G.Adj] in
private lemma kd_oe_congr {N : ℕ} {C C' : Finset (Fin N)} (hC : C = C') (i : ℕ)
    (h : i < C.card) (h' : i < C'.card) :
    C.orderEmbOfFin rfl ⟨i, h⟩ = C'.orderEmbOfFin rfl ⟨i, h'⟩ := by
  subst hC
  rfl

omit [Fintype W] [LinearOrder W] [DecidableRel G.Adj] in
private lemma kd_ofFn_len {α : Type*} {n n' : ℕ} {f : Fin n → α} {f' : Fin n' → α}
    (e : List.ofFn f = List.ofFn f') : n = n' := by
  simpa using congrArg List.length e

omit [Fintype W] [LinearOrder W] [DecidableRel G.Adj] in
private lemma kd_ofFn_get {α : Type*} {n n' : ℕ} {f : Fin n → α} {f' : Fin n' → α}
    (e : List.ofFn f = List.ofFn f') (i : ℕ) (h : i < n) (h' : i < n') :
    f ⟨i, h⟩ = f' ⟨i, h'⟩ := by
  have hn := kd_ofFn_len e
  subst hn
  rw [List.ofFn_injective e]

/-- The donor positions of a filtered set of discovered islands. -/
private def kdD {N : ℕ} (C : Finset (Fin N)) (g : Fin N → Finset W) : Finset (Fin C.card) :=
  univ.filter fun k => (g (C.orderEmbOfFin rfl k)).Nonempty

private lemma kd_don_congr2 {N n : ℕ} (e : Fin n → Fin N) {D D' : Finset (Fin n)} (hD : D = D')
    (Yf Uf Uf' : Fin N → Finset W) (hU : ∀ k ∈ D, Uf (e k) = Uf' (e k)) :
    List.ofFn (fun d : Fin D.card => e (D.orderEmbOfFin rfl
      (incOrder G q (fun k => Yf (e (D.orderEmbOfFin rfl k)))
        (fun k => Uf (e (D.orderEmbOfFin rfl k))) d))) =
    List.ofFn (fun d : Fin D'.card => e (D'.orderEmbOfFin rfl
      (incOrder G q (fun k => Yf (e (D'.orderEmbOfFin rfl k)))
        (fun k => Uf' (e (D'.orderEmbOfFin rfl k))) d))) := by
  subst hD
  have : (fun k => Uf (e (D.orderEmbOfFin rfl k))) = (fun k => Uf' (e (D.orderEmbOfFin rfl k))) :=
    funext fun k => hU _ (D.orderEmbOfFin_mem rfl k)
  rw [this]

private lemma kd_don_congr {N : ℕ} {C C' : Finset (Fin N)} (hC : C = C') (g g' : Fin N → Finset W)
    (hg : ∀ i ∈ C, g i = g' i) (Yf Uf Uf' : Fin N → Finset W) (hU : ∀ i ∈ C, Uf i = Uf' i) :
    List.ofFn (fun d : Fin (kdD C g).card => C.orderEmbOfFin rfl ((kdD C g).orderEmbOfFin rfl
      (incOrder G q (fun k => Yf (C.orderEmbOfFin rfl ((kdD C g).orderEmbOfFin rfl k)))
        (fun k => Uf (C.orderEmbOfFin rfl ((kdD C g).orderEmbOfFin rfl k))) d))) =
    List.ofFn (fun d : Fin (kdD C' g').card => C'.orderEmbOfFin rfl ((kdD C' g').orderEmbOfFin rfl
      (incOrder G q (fun k => Yf (C'.orderEmbOfFin rfl ((kdD C' g').orderEmbOfFin rfl k)))
        (fun k => Uf' (C'.orderEmbOfFin rfl ((kdD C' g').orderEmbOfFin rfl k))) d))) := by
  subst hC
  have hD : kdD C g = kdD C g' := by
    unfold kdD
    exact Finset.filter_congr fun k _ => by rw [hg _ (C.orderEmbOfFin_mem rfl k)]
  exact kd_don_congr2 (C.orderEmbOfFin rfl) hD Yf Uf Uf'
    (fun k _ => hU _ (C.orderEmbOfFin_mem rfl k))


omit [Fintype W] [LinearOrder W] in
private lemma kd_get_congr {L L' : List W} (e : L = L') (k : ℕ) (h : k < L.length)
    (h' : k < L'.length) : L[k] = L'[k] := by
  subst e
  rfl

/-! ## The record determines the labels -/

section Main

variable {E : Explorer G q} {af : ℝ} {j : W} {X X' : W → ℕ} {T : Finset W}
  {F F' : W → Finset ℕ}

local notation "S₁" => setupOf E af j X T F
local notation "S₂" => setupOf E af j X' T F'

private lemma kd_Y_eq (k : Fin (S₁).m) : (S₁).Y k = E.F.Y (discIdx E X j k) :=
  setupOf_Y E af j X T F k

private lemma kd_DY_eq (d : Fin (S₁).m') : (S₁).DY d = E.F.Y (discIdx E X j ((S₁).don d)) :=
  E.F.part_islandIndex _

private lemma kd_nodeFlag' (l : List (State W)) (τ : ℕ) (k : Fin (S₁).m) :
    nodeFlag E af j (X, T, F) l τ (Sum.inl (discIdx E X j k)) = islFlag (S₁) l τ k :=
  kd_nodeFlag af j (X, T, F) l τ k

private lemma kd_hdon (hdisc : disc E X j = disc E X' j)
    (hlab : ∀ β ∈ E.found X j, E.label X β = E.label X' β) :
    List.ofFn (fun d : Fin (S₁).m' => discIdx E X j ((S₁).don d)) =
      List.ofFn (fun d : Fin (S₂).m' => discIdx E X' j ((S₂).don d)) := by
  have hg : ∀ i ∈ disc E X j,
      (E.F.Y i).filter (E.IsUser X) = (E.F.Y i).filter (E.IsUser X') := by
    intro i hi
    refine Finset.filter_congr fun v hv => ?_
    have e := kd_isl_iff hlab hi hv
    show (X v = E.a ∨ X v = E.b) ↔ (X' v = E.a ∨ X' v = E.b)
    rw [e.1, e.2]
  have hU : ∀ i ∈ disc E X j, keptRows E (E.F.Y i) X = keptRows E (E.F.Y i) X' := by
    intro i hi
    have e : isup E (E.F.Y i) X = isup E (E.F.Y i) X' := by
      unfold isup
      rw [Finset.filter_congr fun v hv => (kd_isl_iff hlab hi hv).1,
        Finset.filter_congr fun v hv => (kd_isl_iff hlab hi hv).2]
    unfold keptRows
    rw [e]
  exact kd_don_congr hdisc (fun i => (E.F.Y i).filter (E.IsUser X))
    (fun i => (E.F.Y i).filter (E.IsUser X')) hg E.F.Y (fun i => keptRows E (E.F.Y i) X)
    (fun i => keptRows E (E.F.Y i) X') hU

/-- The sites of `hset` are not moved before the donor step. -/
private lemma kd_hset_off (hj : j ∈ E.core) (hT : TreeHyp E j X T) {s : W}
    (hs : s ∈ (S₁).hset) : s ∉ (S₁).bList ∧ s ∉ (S₁).sList := by
  have hs' : s ∈ E.H ∧ s ∉ E.VH X j af := mem_sdiff.mp hs
  have key : s ∉ E.RU X j ∪ E.H0 X j af := by
    intro h
    rcases mem_union.mp h with h | h
    · exact kd_RU_notH hj h hs'.1
    · exact hs'.2 (mem_filter.mp h).1
  have hsub := TreeHyp.singles_eq (af := af) F hT
  constructor
  · intro hb
    have : s ∈ (S₁).bList.toFinset ∪ (S₁).sList.toFinset :=
      mem_union_left _ (List.mem_toFinset.mpr hb)
    rw [hsub] at this
    exact key (mem_inter.mp this).1
  · intro hb
    have : s ∈ (S₁).bList.toFinset ∪ (S₁).sList.toFinset :=
      mem_union_right _ (List.mem_toFinset.mpr hb)
    rw [hsub] at this
    exact key (mem_inter.mp this).1

private theorem kd_main (hj : j ∈ E.core) (ha : E.a < q) (hb : E.b < q)
    (hX : X ∈ Ω G (unifList q)) (hX' : X' ∈ Ω G (unifList q))
    (hT : TreeHyp E j X T) (hT' : TreeHyp E j X' T) {τ : ℕ} {l l' : List (State W)}
    (hl : l ∈ (S₁).chain.runs 0 τ (S₁).init) (hl' : l' ∈ (S₂).chain.runs 0 τ (S₂).init)
    (hk : keyOf E af j (X, T, F) l τ false = keyOf E af j (X', T, F') l' τ false) :
    labelList (S₁).label (S₁).init l = labelList (S₂).label (S₂).init l' := by
  -- the fields of the record
  have hrec : E.fullRecord X j = E.fullRecord X' j := congrArg Key.record hk
  have hfl : (E.found X j).map (nodeFlag E af j (X, T, F) l τ) =
      (E.found X' j).map (nodeFlag E af j (X', T, F') l' τ) := congrArg Key.flags hk
  have hh0 : isup E (E.H0 X j af) X = isup E (E.H0 X' j af) X' := congrArg Key.h0 hk
  have hh1 : (if (S₁).tH ≤ τ then isup E ((S₁).pending ((S₁).at' l (S₁).tD).1
        ((S₁).at' l (S₁).tH).2) X else (∅, ∅)) =
      (if (S₂).tH ≤ τ then isup E ((S₂).pending ((S₂).at' l' (S₂).tD).1
        ((S₂).at' l' (S₂).tH).2) X' else (∅, ∅)) := congrArg Key.h1 hk
  obtain ⟨hf, hlab⟩ := kd_found hrec
  have hS : (S₁).Valid := setupOf_valid F hX ha hb hT
  have hS' : (S₂).Valid := setupOf_valid F' hX' ha hb hT'
  -- the discovered region
  have hdisc : disc E X j = disc E X' j := by
    unfold disc Explorer.U
    rw [hf]
  have hRU : E.RU X j = E.RU X' j := by rw [E.RU_eq_rec X hj, E.RU_eq_rec X' hj, hrec]
  have hVH : E.VH X j af = E.VH X' j af := by
    rw [Explorer.VH_eq_rec X hj, Explorer.VH_eq_rec X' hj, hrec]
  obtain ⟨hH0', hXH0'⟩ := kd_isup_eq (fun v hv => (mem_filter.mp hv).2)
    (fun v hv => (mem_filter.mp hv).2) hh0
  have hH0 : E.H0 X j af = E.H0 X' j af := hH0'
  have hXH0 : ∀ v ∈ E.H0 X j af, X v = X' v := hXH0'
  have hXs : ∀ v ∈ E.RU X j ∪ E.H0 X j af, X v = X' v := by
    intro v hv
    rcases mem_union.mp hv with hv | hv
    · exact kd_RU_eq hlab hv
    · exact hXH0 v hv
  have hpB : pairBoundary G E.a E.b T X = pairBoundary G E.a E.b T X' :=
    kd_pB (by rw [hRU, hH0]) (hT.boundary_sub (af := af)) (hT'.boundary_sub (af := af)) hXs
  -- the static data of the two setups
  have hbl : (S₁).bList = (S₂).bList := by
    show (pairBoundary G E.a E.b T X).sort (· ≤ ·) = (pairBoundary G E.a E.b T X').sort (· ≤ ·)
    rw [hpB]
  have hsl : (S₁).sList = (S₂).sList := by
    show (((E.RU X j ∪ E.H0 X j af) ∩ E.F.S) \ pairBoundary G E.a E.b T X).sort (· ≤ ·) =
      (((E.RU X' j ∪ E.H0 X' j af) ∩ E.F.S) \ pairBoundary G E.a E.b T X').sort (· ≤ ·)
    rw [hpB, hRU, hH0]
  have hhset : (S₁).hset = (S₂).hset := by
    show E.H \ E.VH X j af = E.H \ E.VH X' j af
    rw [hVH]
  have hm : (S₁).m = (S₂).m := by
    show (disc E X j).card = (disc E X' j).card
    rw [hdisc]
  have hdon := kd_hdon (af := af) (T := T) (F := F) (F' := F') hdisc hlab
  have hm' : (S₁).m' = (S₂).m' := kd_ofFn_len hdon
  have hnB : (S₁).bList.length = (S₂).bList.length := by rw [hbl]
  have htC : (S₁).tC = (S₂).tC := by rw [kd_tC, kd_tC, hbl, hsl]
  have htD : (S₁).tD = (S₂).tD := by rw [kd_tD, kd_tD, hbl, hsl, hm]
  have htH : (S₁).tH = (S₂).tH := by rw [kd_tH, kd_tH, hbl, hsl, hm]
  have htR : (S₁).tR = (S₂).tR := by rw [kd_tR, kd_tR, hbl, hsl, hm, hhset]
  have hY : ∀ (i : ℕ) (h : i < (S₁).m) (h' : i < (S₂).m), (S₁).Y ⟨i, h⟩ = (S₂).Y ⟨i, h'⟩ := by
    intro i h h'
    rw [kd_Y_eq, kd_Y_eq]
    exact congrArg E.F.Y (kd_oe_congr hdisc i h h')
  have hzA : ∀ (i : ℕ) (h : i < (S₁).m) (h' : i < (S₂).m),
      (S₁).zA ⟨i, h⟩ = (S₂).zA ⟨i, h'⟩ := by
    intro i h h'
    unfold Setup.zA
    rw [← hY i h h']
    refine Finset.filter_congr fun v hv => ?_
    rw [kd_Y_eq] at hv
    exact (kd_isl_iff hlab ((disc E X j).orderEmbOfFin_mem rfl _) hv).1
  have hzB : ∀ (i : ℕ) (h : i < (S₁).m) (h' : i < (S₂).m),
      (S₁).zB ⟨i, h⟩ = (S₂).zB ⟨i, h'⟩ := by
    intro i h h'
    unfold Setup.zB
    rw [← hY i h h']
    refine Finset.filter_congr fun v hv => ?_
    rw [kd_Y_eq] at hv
    exact (kd_isl_iff hlab ((disc E X j).orderEmbOfFin_mem rfl _) hv).2
  have hDY : ∀ (i : ℕ) (h : i < (S₁).m') (h' : i < (S₂).m'),
      (S₁).DY ⟨i, h⟩ = (S₂).DY ⟨i, h'⟩ := by
    intro i h h'
    rw [kd_DY_eq, kd_DY_eq]
    exact congrArg E.F.Y (kd_ofFn_get hdon i h h')
  -- the donor vector is read from the flags
  have hvτ : (S₁).tD < τ → ((S₁).at' l τ).2 = ((S₂).at' l' τ).2 := by
    intro hτ
    have hτ' : (S₂).tD < τ := htD ▸ hτ
    have hlen : ((S₁).at' l τ).2.length = (S₁).m' := by
      rw [kd_snd_late _ hl τ hτ le_rfl]
      exact (kd_donor _ hl hτ).2
    have hlen' : ((S₂).at' l' τ).2.length = (S₂).m' := by
      rw [kd_snd_late _ hl' τ hτ' le_rfl]
      exact (kd_donor _ hl' hτ').2
    apply List.ext_getElem (by rw [hlen, hlen', hm'])
    intro d h1 h2
    have hd : d < (S₁).m' := hlen ▸ h1
    have hd' : d < (S₂).m' := hlen' ▸ h2
    have e1 : ((S₁).at' l τ).2[d] = Setup.pairOf ((S₁).at' l τ).2 d := by
      unfold Setup.pairOf
      rw [List.getD_eq_getElem _ _ h1]
    have e2 : ((S₂).at' l' τ).2[d] = Setup.pairOf ((S₂).at' l' τ).2 d := by
      unfold Setup.pairOf
      rw [List.getD_eq_getElem _ _ h2]
    rw [e1, e2, ← kd_islFlag (S₁) hS ⟨d, hd⟩ hτ, ← kd_islFlag (S₂) hS' ⟨d, hd'⟩ hτ',
      ← kd_nodeFlag' l τ, ← kd_nodeFlag' l' τ]
    have e := kd_ofFn_get hdon d hd hd'
    rw [← e]
    rw [← hf] at hfl
    exact congrArg kdPair (List.map_inj_left.mp hfl _ (kd_disc_found (X := X) (j := j) ((S₁).don ⟨d, hd⟩)))
  have hvec : (S₁).tD < τ → ∀ k, (S₁).tD < k → k ≤ τ →
      ((S₁).at' l k).2 = ((S₂).at' l' k).2 := by
    intro hτ k hk1 hk2
    rw [kd_snd_late _ hl k hk1 hk2, kd_snd_late _ hl' k (htD ▸ hk1) hk2,
      ← kd_snd_late _ hl τ hτ le_rfl, ← kd_snd_late _ hl' τ (htD ▸ hτ) le_rfl]
    exact hvτ hτ
  -- the `H₁` moves are read from the record
  have hH1 : (S₁).tH ≤ τ → (S₁).h1List l = (S₂).h1List l' ∧
      ∀ s ∈ (S₁).h1List l, ((S₁).at' l (S₁).tD).1 s = ((S₂).at' l' (S₂).tD).1 s := by
    intro hτ
    have hτ' : (S₂).tH ≤ τ := htH ▸ hτ
    rw [if_pos hτ, if_pos hτ'] at hh1
    have hD : (S₁).tD ≤ τ := by rw [kd_tH] at hτ; rw [kd_tD]; omega
    have hD' : (S₂).tD ≤ τ := by rw [kd_tH] at hτ'; rw [kd_tD]; omega
    have hu : ∀ s ∈ (S₁).pending ((S₁).at' l (S₁).tD).1 ((S₁).at' l (S₁).tH).2,
        ((S₁).at' l (S₁).tD).1 s = X s ∧ E.IsUser X s := by
      intro s hs
      obtain ⟨hsH, hsu, -⟩ := mem_filter.mp hs
      have e : ((S₁).at' l (S₁).tD).1 s = X s :=
        kd_colH _ hS hl hD hsH (kd_hset_off hj hT hsH).1 (kd_hset_off hj hT hsH).2
      refine ⟨e, ?_⟩
      show X s = E.a ∨ X s = E.b
      rw [← e]
      exact hsu
    have hu' : ∀ s ∈ (S₂).pending ((S₂).at' l' (S₂).tD).1 ((S₂).at' l' (S₂).tH).2,
        ((S₂).at' l' (S₂).tD).1 s = X' s ∧ E.IsUser X' s := by
      intro s hs
      obtain ⟨hsH, hsu, -⟩ := mem_filter.mp hs
      have e : ((S₂).at' l' (S₂).tD).1 s = X' s :=
        kd_colH _ hS' hl' hD' hsH (kd_hset_off hj hT' hsH).1 (kd_hset_off hj hT' hsH).2
      refine ⟨e, ?_⟩
      show X' s = E.a ∨ X' s = E.b
      rw [← e]
      exact hsu
    obtain ⟨eP, eX⟩ := kd_isup_eq (fun s hs => (hu s hs).2) (fun s hs => (hu' s hs).2) hh1
    refine ⟨by unfold Setup.h1List; rw [eP], fun s hs => ?_⟩
    have hs1 := ((S₁).h1_mem l).mp hs
    rw [(hu s hs1).1, (hu' s (eP ▸ hs1)).1]
    exact eX s hs1
  -- compare the labels step by step
  unfold labelList
  rw [(S₁).chain.length_of_mem_runs hl, (S₂).chain.length_of_mem_runs hl']
  refine List.map_congr_left fun k hk => ?_
  rw [List.mem_range] at hk
  change (S₁).label k ((S₁).at' l k) ((S₁).at' l (k + 1)) =
    (S₂).label k ((S₂).at' l' k) ((S₂).at' l' (k + 1))
  by_cases c1 : k < (S₁).bList.length
  · have c1' : k < (S₂).bList.length := hnB ▸ c1
    rw [kd_lab_b _ c1, kd_lab_b _ c1', kd_colB _ hS hl hk c1, kd_colB _ hS' hl' hk c1']
    have hmem : (S₁).bList[k] ∈ E.RU X j ∪ E.H0 X j af := by
      have h := List.mem_toFinset.mpr (List.getElem_mem c1)
      rw [setupOf_b] at h
      exact hT.boundary_sub h
    have hc : X (S₁).bList[k] = X' (S₁).bList[k] := hXs _ hmem
    show Label.draw (S₁).bList[k] (X (S₁).bList[k]) = Label.draw (S₂).bList[k] (X' (S₂).bList[k])
    rw [← kd_get_congr hbl k c1 c1', hc]
  by_cases c2 : k - (S₁).bList.length < (S₁).sList.length
  · have c2' : k - (S₂).bList.length < (S₂).sList.length := by rw [← hnB, ← hsl]; exact c2
    have hki : k = (S₁).bList.length + (k - (S₁).bList.length) := by omega
    have hki' : k = (S₂).bList.length + (k - (S₁).bList.length) := by omega
    have c2'' : k - (S₁).bList.length < (S₂).sList.length := by rw [← hsl]; exact c2
    rw [kd_lab_s' _ hki c2, kd_lab_s' _ hki' c2'', kd_colS' _ hS hl hk hki c2,
      kd_colS' _ hS' hl' hk hki' c2'']
    have hmem : (S₁).sList[k - (S₁).bList.length] ∈ E.RU X j ∪ E.H0 X j af := by
      have h := List.mem_toFinset.mpr (List.getElem_mem c2)
      rw [setupOf_s] at h
      exact (mem_inter.mp (mem_sdiff.mp h).1).1
    have hc := hXs _ hmem
    show Label.draw (S₁).sList[k - (S₁).bList.length] (X (S₁).sList[k - (S₁).bList.length]) =
      Label.draw (S₂).sList[k - (S₁).bList.length] (X' (S₂).sList[k - (S₁).bList.length])
    rw [← kd_get_congr hsl _ c2 c2'', hc]
  by_cases c3 : k < (S₁).tD
  · have h3 : k - (S₁).tC < (S₁).m := by rw [kd_tD] at c3; rw [kd_tC]; omega
    have h3' : k - (S₁).tC < (S₂).m := hm ▸ h3
    have hki : k = (S₁).tC + (k - (S₁).tC) := by rw [kd_tC]; rw [kd_tC] at h3; omega
    have hki' : k = (S₂).tC + (k - (S₁).tC) := by rw [← htC]; exact hki
    rw [kd_lab_c' _ hki h3, kd_lab_c' _ hki' h3']
    simp only [Setup.RA, Setup.RB]
    rw [hY _ h3 h3', hzA _ h3 h3', hzB _ h3 h3']
    rfl
  by_cases c4 : k = (S₁).tD
  · have hτ : (S₁).tD < τ := c4 ▸ hk
    rw [c4, kd_lab_d, htD, kd_lab_d]
    congr 1
    rw [← htD]
    exact hvec hτ _ (by omega) (by omega)
  have hτ : (S₁).tD < τ := by omega
  by_cases c5 : k < (S₁).tR
  · have hr : k - (S₁).tH < (S₁).hset.card := by
      rw [kd_tR] at c5; rw [kd_tD] at c3 c4; rw [kd_tH]; omega
    have hr' : k - (S₁).tH < (S₂).hset.card := hhset ▸ hr
    have hkr : k = (S₁).tH + (k - (S₁).tH) := by rw [kd_tD] at c3 c4; rw [kd_tH]; omega
    have hkr' : k = (S₂).tH + (k - (S₁).tH) := by rw [← htH]; exact hkr
    have L1 := kd_lab_h1 _ hS hl hr (hkr ▸ hk)
    have L2 := kd_lab_h1 _ hS' hl' hr' (hkr' ▸ hk)
    rw [← hkr] at L1
    rw [← hkr'] at L2
    rw [L1, L2]
    obtain ⟨eL, ec⟩ := hH1 (by omega)
    by_cases h : k - (S₁).tH < ((S₁).h1List l).length
    · have h' : k - (S₁).tH < ((S₂).h1List l').length := eL ▸ h
      rw [dif_pos h, dif_pos h', ec _ (List.getElem_mem h),
        kd_get_congr eL (k - (S₁).tH) h h']
    · have h' : ¬ k - (S₁).tH < ((S₂).h1List l').length := eL ▸ h
      rw [dif_neg h, dif_neg h']
  by_cases c6 : k - (S₁).tR < (S₁).m'
  · have c6' : k - (S₁).tR < (S₂).m' := hm' ▸ c6
    have hki : k = (S₁).tR + (k - (S₁).tR) := by omega
    have hki' : k = (S₂).tR + (k - (S₁).tR) := by rw [← htR]; exact hki
    rw [kd_lab_r' _ hki c6, kd_lab_r' _ hki' c6', hDY _ c6 c6',
      hvec hτ k (by omega) hk.le]
    rfl
  · rw [kd_lab_end _ (by omega), kd_lab_end _ (by rw [← htR, ← hm']; omega)]

end Main

/-- The record of the second half without its tracked sites is the first-half record. -/
private lemma kd_key_false {E : Explorer G q} {af : ℝ} {j : W} {s s' : Source W} {τ : ℕ}
    {l l' : List (State W)} (hk : keyOf E af j s l τ true = keyOf E af j s' l' τ true) :
    keyOf E af j s l τ false = keyOf E af j s' l' τ false := by
  have ext : ∀ κ κ' : Key E.F.N W, κ.record = κ'.record → κ.flags = κ'.flags → κ.T = κ'.T →
      κ.h0 = κ'.h0 → κ.h1 = κ'.h1 → κ.tracked = κ'.tracked → κ = κ' := by
    rintro ⟨⟩ ⟨⟩ h1 h2 h3 h4 h5 h6
    simp only at h1 h2 h3 h4 h5 h6
    subst h1 h2 h3 h4 h5 h6
    rfl
  have h1 := congrArg Key.record hk
  have h2 := congrArg Key.flags hk
  have h3 := congrArg Key.T hk
  have h4 := congrArg Key.h0 hk
  have h5 := congrArg Key.h1 hk
  exact ext _ _ h1 h2 h3 h4 h5 rfl

variable {E : Explorer G q} {K : Constants} {j : W} {L : ℕ}

local notation "Sof" s => setupOf E K.af j (Prod.fst s) (Prod.fst (Prod.snd s)) (Prod.snd (Prod.snd s))

private theorem kd_det (hR : Regime E K L) (hj : j ∈ E.core) {s s' : Source W}
    (hok : SrcOK E K j L s) (hok' : SrcOK E K j L s') {τ : ℕ} {l l' : List (State W)}
    (hl : l ∈ (Sof s).chain.runs 0 τ (Sof s).init) (hl' : l' ∈ (Sof s').chain.runs 0 τ (Sof s').init)
    (hk : keyOf E K.af j s l τ false = keyOf E K.af j s' l' τ false) :
    labelList (Sof s).label (Sof s).init l = labelList (Sof s').label (Sof s').init l' := by
  obtain ⟨X, T, F⟩ := s
  obtain ⟨X', T', F'⟩ := s'
  have hT : T = T' := congrArg Key.T hk
  subst hT
  exact kd_main hj hR.aq hR.bq hok.good.proper hok'.good.proper hok.tree hok'.tree hl hl' hk

set_option linter.unusedVariables false in
/-- First half: the record determines the label sequence. -/
theorem first_determined (hR : Regime E K L) (hj : j ∈ E.core) {s s' : Source W}
    (hok : SrcOK E K j L s) (hok' : SrcOK E K j L s') {τ : ℕ} {l l' : List (State W)}
    (hl : l ∈ (Sof s).chain.runs 0 τ (Sof s).init) (hl' : l' ∈ (Sof s').chain.runs 0 τ (Sof s').init)
    (hy : ((Sof s).at' l τ).1 = ((Sof s').at' l' τ).1)
    (hk : keyOf E K.af j s l τ false = keyOf E K.af j s' l' τ false) :
    labelList (Sof s).label (Sof s).init l = labelList (Sof s').label (Sof s').init l' :=
  kd_det hR hj hok hok' hl hl' hk

set_option linter.unusedVariables false in
/-- Second half: the record (with the tracked sites) determines the label sequence and
the tracked sites. -/
theorem second_determined (hR : Regime E K L) (hj : j ∈ E.core) {s s' : Source W}
    (hok : SrcOK E K j L s) (hok' : SrcOK E K j L s') {τ : ℕ} {l l' : List (State W)}
    (hl : l ∈ (Sof s).chain.runs 0 τ (Sof s).init) (hl' : l' ∈ (Sof s').chain.runs 0 τ (Sof s').init)
    (hτ : (Sof s).nB ≤ τ) (hτ' : (Sof s').nB ≤ τ)
    (hy : (Sof s).secondAt l τ = (Sof s').secondAt l' τ)
    (hk : keyOf E K.af j s l τ true = keyOf E K.af j s' l' τ true) :
    labelList (Sof s).label (Sof s).init l = labelList (Sof s').label (Sof s').init l' ∧
      (Sof s).trackedAt l τ = (Sof s').trackedAt l' τ :=
  have ht := congrArg Key.tracked hk
  ⟨kd_det hR hj hok hok' hl hl' (kd_key_false hk), ht⟩

end Endpoint.External.RouteVisits
