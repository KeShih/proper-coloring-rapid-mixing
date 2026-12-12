import Endpoint.External.RouteProbabilitySetup

/-! # States of a run at the stage boundaries

Along a run of the route chain, the boundary stage recolours `B_T` in list
order, the singleton stage recolours the remaining singleton users, island `i`
is untouched before its compression, the donor vector is recorded at time
`tD`, the `H₁` stage recolours the pending singletons in increasing order, and
the replacement stage is the iterated replacement `donate`.
-/

open Finset ColoringFiveQuarters Endpoint.External.Donor Endpoint.External.Route
  Endpoint.External.Compression Endpoint.External.RouteChain

namespace Endpoint.External.RouteModel

universe u

variable {W : Type u} [Fintype W] [LinearOrder W] {G : SimpleGraph W} [DecidableRel G.Adj]
  {q : ℕ} {P : BlockPartition G q}

omit [Fintype W] [LinearOrder W] in
private lemma mem_take_succ {l : List W} {k : ℕ} (hk : k < l.length) (v : W) :
    v ∈ l.take (k + 1) ↔ v ∈ l.take k ∨ v = l[k]'hk := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.mem_append,
    List.mem_singleton]

omit [Fintype W] in
/-- A sequence of colourings changing at step `j < n` only the site `l[j]` is the
sequential recolouring of `l` towards its final colouring. -/
private lemma seq_of_local {C : Type*} {l : List W} (hl : l.Nodup) (y : ℕ → W → C) {n : ℕ}
    (hn : n ≤ l.length)
    (h : ∀ j (hj : j < n), ∀ v, v ≠ l[j]'(by omega) → y (j + 1) v = y j v) :
    ∀ k ≤ n, y k = seqRecolor l (y n) (y 0) k := by
  have off : ∀ k ≤ n, ∀ v, v ∉ l.take k → y k v = y 0 v := by
    intro k
    induction k with
    | zero => intros; rfl
    | succ k ih =>
      intro hk v hv
      have hk' : k < l.length := by omega
      rw [mem_take_succ hk'] at hv
      push Not at hv
      rw [h k (by omega) v hv.2, ih (by omega) v hv.1]
  have stable : ∀ j (hj : j < n), ∀ k, j + 1 ≤ k → k ≤ n →
      y k (l[j]'(by omega)) = y (j + 1) (l[j]'(by omega)) := by
    intro j hj k hk1 hk2
    induction k, hk1 using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      rw [h k (by omega) _ ?_, ih (by omega)]
      intro e
      have := (hl.getElem_inj_iff).mp e
      omega
  intro k hk
  funext v
  unfold seqRecolor
  by_cases hv : v ∈ (l.take k).toFinset
  · rw [overwrite_of_mem hv]
    rw [List.mem_toFinset, List.mem_iff_getElem] at hv
    obtain ⟨j, hj, rfl⟩ := hv
    have hj' : j < k := by simp at hj; omega
    simp only [List.getElem_take]
    rw [stable j (by omega) k (by omega) hk, stable j (by omega) n (by omega) le_rfl]
  · rw [overwrite_of_not_mem hv]
    exact off k hk v (by simpa using hv)

namespace Setup

variable (S : Setup P) {l : List (State W)}

private lemma len_eq : S.len = S.bList.length + S.sList.length + S.m + 1 + S.hset.card + S.m' :=
  rfl
private lemma tR_eq : S.tR = S.bList.length + S.sList.length + S.m + 1 + S.hset.card := rfl
private lemma tH_eq : S.tH = S.bList.length + S.sList.length + S.m + 1 := rfl
private lemma tD_eq : S.tD = S.bList.length + S.sList.length + S.m := rfl
private lemma tC_eq : S.tC = S.bList.length + S.sList.length := rfl
private lemma nB_eq : S.nB = S.bList.length := rfl

private lemma step (hl : l ∈ S.chain.runs 0 S.len S.init) {j : ℕ} (hj : j < S.len) :
    S.at' l (j + 1) ∈ S.opts j (S.at' l j) := by
  have h := S.chain.step_mem hl hj
  rw [zero_add] at h
  exact h

private lemma opts_bd {k : ℕ} (hk : k < S.bList.length) (st : State W) :
    S.opts k st = (clearChoices G (unifList q) S.a S.b S.X (S.forbid S.bList[k])
        (earlierColors G S.bList st.1 k S.bList[k]) S.bList[k]).image
      fun c => (recolor st.1 S.bList[k] c, st.2) := by
  rw [opts, dif_pos hk]

private lemma opts_single {k : ℕ} (hk : k < S.sList.length) (st : State W) :
    S.opts (S.nB + k) st = ((avail G (unifList q) S.X S.sList[k] ∩
        avail G (unifList q) st.1 S.sList[k]) \ {S.a, S.b}).image
      fun c => (recolor st.1 S.sList[k] c, st.2) := by
  have h1 : ¬ (S.nB + k < S.bList.length) := by simp [nB]
  have e : S.nB + k - S.bList.length = k := by simp [nB]
  have h2 : S.nB + k - S.bList.length < S.sList.length := by rw [e]; exact hk
  rw [opts, dif_neg h1, dif_pos h2]
  simp only [e]

private lemma opts_comp (i : Fin S.m) (st : State W) :
    S.opts (S.tC + i) st = if 127 < (S.zA i).card + (S.zB i).card then
      (completions G (unifList q) (S.Y i) S.a S.b st.1 (S.RA i) (S.RB i)).image
        fun y => (y, st.2) else {st} := by
  have h1 : ¬ (S.tC + i < S.bList.length) := by simp only [tC, nB]; omega
  have h2 : ¬ (S.tC + i - S.bList.length < S.sList.length) := by simp only [tC, nB]; omega
  have h3 : S.tC + i - S.tC < S.m := by simp
  rw [opts, dif_neg h1, dif_neg h2, dif_pos h3]
  have e : (⟨S.tC + i - S.tC, h3⟩ : Fin S.m) = i := Fin.ext (by simp)
  rw [e]

private lemma opts_donor (st : State W) :
    S.opts S.tD st = (S.goodVectors st.1).image fun v => (st.1, List.ofFn v) := by
  have h1 : ¬ (S.tD < S.bList.length) := by simp [tD, tC, nB]; omega
  have h2 : ¬ (S.tD - S.bList.length < S.sList.length) := by simp [tD, tC, nB]; omega
  have h3 : ¬ (S.tD - S.tC < S.m) := by simp [tD]
  rw [opts, dif_neg h1, dif_neg h2, dif_neg h3, if_pos rfl]

private lemma opts_h1 {r : ℕ} (hr : r < S.hset.card) (st : State W) :
    S.opts (S.tH + r) st = if h : (S.pending st.1 st.2).Nonempty then
      ((avail G (unifList q) st.1 ((S.pending st.1 st.2).min' h)) \
          ({S.a, S.b} ∪ donorColors st.2)).image
        fun c => (recolor st.1 ((S.pending st.1 st.2).min' h) c, st.2)
    else {st} := by
  have h1 : ¬ (S.tH + r < S.bList.length) := by simp [tH, tD, tC, nB]; omega
  have h2 : ¬ (S.tH + r - S.bList.length < S.sList.length) := by simp [tH, tD, tC, nB]; omega
  have h3 : ¬ (S.tH + r - S.tC < S.m) := by simp [tH, tD, tC, nB]; omega
  have h4 : ¬ (S.tH + r = S.tD) := by simp only [tH]; omega
  have h5 : S.tH + r < S.tR := by simp [tR]; omega
  rw [opts, dif_neg h1, dif_neg h2, dif_neg h3, if_neg h4, if_pos h5]

private lemma opts_rep (i : Fin S.m') (st : State W) :
    S.opts (S.tR + i) st = {(S.replace i st.1 st.2, st.2)} := by
  have h1 : ¬ (S.tR + i < S.bList.length) := by simp [tR, tH, tD, tC, nB]; omega
  have h2 : ¬ (S.tR + i - S.bList.length < S.sList.length) := by
    simp [tR, tH, tD, tC, nB]; omega
  have h3 : ¬ (S.tR + i - S.tC < S.m) := by simp [tR, tH, tD, tC, nB]; omega
  have h4 : ¬ (S.tR + i = S.tD) := by simp [tR, tH, tD]; omega
  have h5 : ¬ (S.tR + i < S.tR) := by simp
  have h6 : S.tR + i - S.tR < S.m' := by simp
  rw [opts, dif_neg h1, dif_neg h2, dif_neg h3, if_neg h4, if_neg h5, dif_pos h6]
  have e : (⟨S.tR + i - S.tR, h6⟩ : Fin S.m') = i := Fin.ext (by simp)
  rw [e]

private lemma step_bd (hl : l ∈ S.chain.runs 0 S.len S.init) {k : ℕ}
    (hk : k < S.bList.length) :
    ∃ c ∈ clearChoices G (unifList q) S.a S.b S.X (S.forbid S.bList[k])
        (earlierColors G S.bList (S.at' l k).1 k S.bList[k]) S.bList[k],
      S.at' l (k + 1) = (recolor (S.at' l k).1 S.bList[k] c, (S.at' l k).2) := by
  have h := S.step hl (j := k) (by rw [len_eq]; omega)
  rw [S.opts_bd hk] at h
  obtain ⟨c, hc, e⟩ := Finset.mem_image.mp h
  exact ⟨c, hc, e.symm⟩

private lemma step_single (hl : l ∈ S.chain.runs 0 S.len S.init) {k : ℕ}
    (hk : k < S.sList.length) :
    ∃ c ∈ (avail G (unifList q) S.X S.sList[k] ∩
        avail G (unifList q) (S.at' l (S.nB + k)).1 S.sList[k]) \ {S.a, S.b},
      S.at' l (S.nB + k + 1) =
        (recolor (S.at' l (S.nB + k)).1 S.sList[k] c, (S.at' l (S.nB + k)).2) := by
  have h := S.step hl (j := S.nB + k) (by rw [len_eq, nB_eq]; omega)
  rw [S.opts_single hk] at h
  obtain ⟨c, hc, e⟩ := Finset.mem_image.mp h
  exact ⟨c, hc, e.symm⟩

private lemma step_comp (hl : l ∈ S.chain.runs 0 S.len S.init) (i : Fin S.m) :
    (127 < (S.zA i).card + (S.zB i).card →
      ∃ y ∈ completions G (unifList q) (S.Y i) S.a S.b (S.at' l (S.tC + i)).1 (S.RA i) (S.RB i),
        S.at' l (S.tC + i + 1) = (y, (S.at' l (S.tC + i)).2)) ∧
    (¬ 127 < (S.zA i).card + (S.zB i).card → S.at' l (S.tC + i + 1) = S.at' l (S.tC + i)) := by
  have hi := i.isLt
  have h := S.step hl (j := S.tC + i) (by rw [len_eq, tC_eq]; omega)
  rw [S.opts_comp i] at h
  constructor
  · intro hb
    rw [if_pos hb] at h
    obtain ⟨y, hy, e⟩ := Finset.mem_image.mp h
    exact ⟨y, hy, e.symm⟩
  · intro hb
    rw [if_neg hb] at h
    exact Finset.mem_singleton.mp h

private lemma step_donor (hl : l ∈ S.chain.runs 0 S.len S.init) :
    ∃ v ∈ S.goodVectors (S.at' l S.tD).1, S.at' l S.tH = ((S.at' l S.tD).1, List.ofFn v) := by
  have h := S.step hl (j := S.tD) (by rw [len_eq, tD_eq]; omega)
  rw [S.opts_donor] at h
  obtain ⟨v, hv, e⟩ := Finset.mem_image.mp h
  exact ⟨v, hv, e.symm⟩

private lemma step_rep (hl : l ∈ S.chain.runs 0 S.len S.init) (i : Fin S.m') :
    S.at' l (S.tR + i + 1) =
      (S.replace i (S.at' l (S.tR + i)).1 (S.at' l (S.tR + i)).2, (S.at' l (S.tR + i)).2) := by
  have hi := i.isLt
  have h := S.step hl (j := S.tR + i) (by rw [len_eq, tR_eq]; omega)
  rw [S.opts_rep i] at h
  exact Finset.mem_singleton.mp h

private lemma snd_step (hl : l ∈ S.chain.runs 0 S.len S.init) {k : ℕ} (hk : k < S.len)
    (hkD : k ≠ S.tD) : (S.at' l (k + 1)).2 = (S.at' l k).2 := by
  have e := S.len_eq; have e1 := S.tR_eq; have e2 := S.tH_eq; have e3 := S.tD_eq
  have e4 := S.tC_eq; have e5 := S.nB_eq
  by_cases h1 : k < S.bList.length
  · obtain ⟨c, -, h⟩ := S.step_bd hl h1
    rw [h]
  by_cases h2 : k < S.tC
  · obtain ⟨k', rfl⟩ : ∃ k', k = S.nB + k' := ⟨k - S.nB, by omega⟩
    obtain ⟨c, -, h⟩ := S.step_single hl (k := k') (by omega)
    rw [h]
  by_cases h3 : k < S.tD
  · obtain ⟨i, rfl⟩ : ∃ i : Fin S.m, k = S.tC + i := ⟨⟨k - S.tC, by omega⟩, by simp; omega⟩
    by_cases hb : 127 < (S.zA i).card + (S.zB i).card
    · obtain ⟨y, -, h⟩ := (S.step_comp hl i).1 hb
      rw [h]
    · rw [(S.step_comp hl i).2 hb]
  by_cases h4 : k < S.tR
  · obtain ⟨r, rfl⟩ : ∃ r, k = S.tH + r := ⟨k - S.tH, by omega⟩
    have h := S.step hl hk
    rw [S.opts_h1 (by omega)] at h
    split_ifs at h with hne
    · obtain ⟨c, -, e⟩ := Finset.mem_image.mp h
      rw [← e]
    · rw [Finset.mem_singleton.mp h]
  · obtain ⟨i, rfl⟩ : ∃ i : Fin S.m', k = S.tR + i := ⟨⟨k - S.tR, by omega⟩, by simp; omega⟩
    rw [S.step_rep hl i]

private lemma snd_early (hl : l ∈ S.chain.runs 0 S.len S.init) :
    ∀ k ≤ S.tD, (S.at' l k).2 = [] := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    rw [S.snd_step hl (by rw [len_eq]; rw [tD_eq] at hk; omega) (by omega), ih (by omega)]

private lemma snd_late (hl : l ∈ S.chain.runs 0 S.len S.init) :
    ∀ k, S.tH ≤ k → k ≤ S.len → (S.at' l k).2 = (S.at' l S.tH).2 := by
  intro k hk1
  induction k, hk1 using Nat.le_induction with
  | base => intro _; rfl
  | succ k hk ih =>
    intro hk2
    rw [S.snd_step hl (by omega) (by rw [tH_eq] at hk; rw [tD_eq]; omega), ih (by omega)]

theorem run_length (hl : l ∈ S.chain.runs 0 S.len S.init) : l.length = S.len :=
  S.chain.length_of_mem_runs hl

/-- The boundary stage. -/
theorem at_boundary (hS : S.Valid) (hl : l ∈ S.chain.runs 0 S.len S.init) {k : ℕ}
    (hk : k ≤ S.nB) : S.at' l k = (seqRecolor S.bList (S.at' l S.nB).1 S.X k, []) := by
  have key := seq_of_local hS.bnodup (fun k => (S.at' l k).1) (n := S.bList.length) le_rfl
    (fun j hj v hv => by
      obtain ⟨c, -, h⟩ := S.step_bd hl hj
      show (S.at' l (j + 1)).1 v = (S.at' l j).1 v
      rw [h]
      exact Function.update_of_ne hv _ _) k hk
  refine Prod.ext key ?_
  exact S.snd_early hl k (by rw [tD_eq]; rw [nB_eq] at hk; omega)

theorem boundary_choice (hS : S.Valid) (hl : l ∈ S.chain.runs 0 S.len S.init) {k : ℕ}
    (hk : k < S.bList.length) :
    (S.at' l S.nB).1 S.bList[k] ∈ clearChoices G (unifList q) S.a S.b S.X (S.forbid S.bList[k])
      (earlierColors G S.bList (S.at' l S.nB).1 k S.bList[k]) S.bList[k] := by
  obtain ⟨c, hc, h⟩ := S.step_bd hl hk
  have h1 := S.at_boundary hS hl (k := k + 1) (by rw [nB_eq]; omega)
  have h0 := S.at_boundary hS hl (k := k) (by rw [nB_eq]; omega)
  have hcv : (S.at' l S.nB).1 S.bList[k] = c := by
    have e := congrArg (fun st => st.1 S.bList[k]) h1
    simp only [h, recolor, Function.update_self] at e
    rw [e, seqRecolor, overwrite_of_mem (List.mem_toFinset.mpr ((mem_take_succ hk _).mpr
      (Or.inr rfl)))]
  have he : earlierColors G S.bList (S.at' l k).1 k S.bList[k] =
      earlierColors G S.bList (S.at' l S.nB).1 k S.bList[k] := by
    unfold earlierColors
    apply Finset.image_congr
    intro w hw
    have hw' := (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).1
    rw [h0]
    exact overwrite_of_mem hw'
  rw [hcv, ← he]
  exact hc

/-- The singleton stage. -/
theorem at_singles (hS : S.Valid) (hl : l ∈ S.chain.runs 0 S.len S.init) {k : ℕ}
    (hk : k ≤ S.sList.length) :
    S.at' l (S.nB + k) = (seqRecolor S.sList (S.at' l S.tC).1 (S.at' l S.nB).1 k, []) := by
  have key := seq_of_local hS.snodup (fun k => (S.at' l (S.nB + k)).1) (n := S.sList.length)
    le_rfl (fun j hj v hv => by
      obtain ⟨c, -, h⟩ := S.step_single hl hj
      show (S.at' l (S.nB + j + 1)).1 v = (S.at' l (S.nB + j)).1 v
      rw [h]
      exact Function.update_of_ne hv _ _) k hk
  refine Prod.ext key ?_
  exact S.snd_early hl _ (by rw [tD_eq, nB_eq]; omega)

theorem single_choice (hS : S.Valid) (hl : l ∈ S.chain.runs 0 S.len S.init) {k : ℕ}
    (hk : k < S.sList.length) :
    (S.at' l S.tC).1 S.sList[k] ∈ (avail G (unifList q) S.X S.sList[k] ∩
      avail G (unifList q) (S.at' l (S.nB + k)).1 S.sList[k]) \ {S.a, S.b} := by
  obtain ⟨c, hc, h⟩ := S.step_single hl hk
  have h1 := S.at_singles hS hl (k := k + 1) (by omega)
  have hcv : (S.at' l S.tC).1 S.sList[k] = c := by
    have e := congrArg (fun st => st.1 S.sList[k]) h1
    have h' : S.at' l (S.nB + (k + 1)) = S.at' l (S.nB + k + 1) := rfl
    simp only [h', h, recolor, Function.update_self] at e
    rw [e, seqRecolor, overwrite_of_mem (List.mem_toFinset.mpr ((mem_take_succ hk _).mpr
      (Or.inr rfl)))]
  rw [hcv]
  exact hc

/-- Island `i` keeps its original colours until its compression. -/
theorem island_before (hS : S.Valid) (hl : l ∈ S.chain.runs 0 S.len S.init) (i : Fin S.m)
    {v : W} (hv : v ∈ S.Y i) : (S.at' l (S.tC + i)).1 v = S.X v := by
  have hoff := hS.island_off i
  have hi := i.isLt
  have e3 := S.tD_eq; have e4 := S.tC_eq; have e5 := S.nB_eq
  have loc : ∀ j < S.tC + i, (S.at' l (j + 1)).1 v = (S.at' l j).1 v := by
    intro j hj
    by_cases h1 : j < S.bList.length
    · obtain ⟨c, -, h⟩ := S.step_bd hl h1
      rw [h]
      refine Function.update_of_ne ?_ _ _
      rintro rfl
      exact disjoint_left.mp hoff hv (by simp)
    by_cases h2 : j < S.tC
    · obtain ⟨k', rfl⟩ : ∃ k', j = S.nB + k' := ⟨j - S.nB, by omega⟩
      obtain ⟨c, -, h⟩ := S.step_single hl (k := k') (by omega)
      rw [h]
      refine Function.update_of_ne ?_ _ _
      rintro rfl
      exact disjoint_left.mp hoff hv (by simp)
    · obtain ⟨i', rfl⟩ : ∃ i' : Fin S.m, j = S.tC + i' :=
        ⟨⟨j - S.tC, by omega⟩, by simp; omega⟩
      have hii : S.isl i' ≠ S.isl i := by
        intro e
        have := hS.isl_inj e
        subst this
        omega
      have hd : v ∉ S.Y i' := disjoint_left.mp (P.disjoint _ _ hii.symm) hv
      by_cases hb : 127 < (S.zA i').card + (S.zB i').card
      · obtain ⟨y, hy, h⟩ := (S.step_comp hl i').1 hb
        rw [h]
        exact (Finset.mem_filter.mp hy).2.1 v hd
      · rw [(S.step_comp hl i').2 hb]
  have : ∀ j ≤ S.tC + i, (S.at' l j).1 v = S.X v := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih => intro hj; rw [loc j (by omega), ih (by omega)]
  exact this _ le_rfl

/-- A compression step redraws island `i` with exact support `R(Z_i)`; an
island with at most `127` users stays. -/
theorem comp_step (hS : S.Valid) (hl : l ∈ S.chain.runs 0 S.len S.init) (i : Fin S.m) :
    (127 < (S.zA i).card + (S.zB i).card →
      (S.at' l (S.tC + i + 1)).1 ∈ completions G (unifList q) (S.Y i) S.a S.b
        (S.at' l (S.tC + i)).1 (S.RA i) (S.RB i)) ∧
    (¬ 127 < (S.zA i).card + (S.zB i).card → S.at' l (S.tC + i + 1) = S.at' l (S.tC + i)) ∧
    (S.at' l (S.tC + i + 1)).2 = [] := by
  have hi := i.isLt
  refine ⟨fun hb => ?_, fun hb => (S.step_comp hl i).2 hb, ?_⟩
  · obtain ⟨y, hy, h⟩ := (S.step_comp hl i).1 hb
    rw [h]
    exact hy
  · exact S.snd_early hl _ (by rw [tD_eq, tC_eq]; omega)

/-- The donor vector is drawn at time `tD` from the good vectors. -/
theorem donor_step (hS : S.Valid) (hl : l ∈ S.chain.runs 0 S.len S.init) :
    ∃ v ∈ S.goodVectors (S.at' l S.tD).1,
      S.at' l S.tH = ((S.at' l S.tD).1, List.ofFn v) :=
  S.step_donor hl

private lemma h1_mem' (l : List (State W)) {s : W} :
    s ∈ S.h1List l ↔ s ∈ S.pending (S.at' l S.tD).1 (S.at' l S.tH).2 := by
  unfold h1List
  exact Finset.mem_sort _

private lemma h1_length' (l : List (State W)) :
    (S.h1List l).length ≤ S.hset.card := by
  unfold h1List
  rw [Finset.length_sort]
  exact Finset.card_filter_le _ _

private lemma pending_recolor (hS : S.Valid) {c : W → ℕ} {v : List (ℕ × ℕ)} {s₀ : W}
    (hs₀ : s₀ ∈ S.hset) {col : ℕ} (ha : col ≠ S.a) (hb : col ≠ S.b) :
    S.pending (recolor c s₀ col) v = (S.pending c v).erase s₀ := by
  ext s
  rw [mem_erase]
  unfold pending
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
private lemma min'_drop {L : List W} (hs : L.Pairwise (· ≤ ·)) {r : ℕ} (hr : r < L.length)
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
private lemma drop_erase {L : List W} (hn : L.Nodup) {r : ℕ} (hr : r < L.length) :
    (L.drop r).toFinset.erase L[r] = (L.drop (r + 1)).toFinset := by
  have hd := List.drop_eq_getElem_cons hr
  have hnd : (L.drop r).Nodup := List.Nodup.sublist (List.drop_sublist _ _) hn
  rw [hd] at hnd ⊢
  rw [List.toFinset_cons, Finset.erase_insert]
  rw [List.mem_toFinset]
  exact (List.nodup_cons.mp hnd).1

omit [Fintype W] in
private lemma min'_eq_of_eq {s t : Finset W} (e : s = t) (hs : s.Nonempty) (ht : t.Nonempty) :
    s.min' hs = t.min' ht := by
  subst e
  rfl

private lemma h1_inv (hS : S.Valid) (hl : l ∈ S.chain.runs 0 S.len S.init) :
    ∀ r ≤ S.hset.card, (S.at' l (S.tH + r)).2 = (S.at' l S.tH).2 ∧
      S.pending (S.at' l (S.tH + r)).1 (S.at' l S.tH).2 = ((S.h1List l).drop r).toFinset := by
  have hL : (S.h1List l).Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hLn : (S.h1List l).Nodup := Finset.sort_nodup _ _
  intro r
  induction r with
  | zero =>
    intro _
    refine ⟨rfl, ?_⟩
    obtain ⟨v, -, hD⟩ := S.step_donor hl
    show S.pending (S.at' l S.tH).1 (S.at' l S.tH).2 = ((S.h1List l).drop 0).toFinset
    rw [List.drop_zero, h1List, Finset.sort_toFinset, hD]
  | succ r ih =>
    intro hr
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have h := S.step hl (j := S.tH + r) (by rw [len_eq, tH_eq]; omega)
    rw [S.opts_h1 (by omega)] at h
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
        rw [min'_eq_of_eq hpe hne (hpe ▸ hne), min'_drop hL hlt]
      rw [hm] at e hc
      rw [← add_assoc, ← e]
      refine ⟨ih1, ?_⟩
      have hmem : (S.h1List l)[r] ∈ S.hset := by
        have := (S.h1_mem' l).mp (List.getElem_mem hlt)
        exact (Finset.mem_filter.mp this).1
      simp only [mem_sdiff, mem_union, mem_insert, mem_singleton, not_or] at hc
      show S.pending (recolor _ _ c) _ = _
      rw [S.pending_recolor hS hmem hc.2.1.1 hc.2.1.2, ih2, drop_erase hLn hlt]
    · rw [← add_assoc, Finset.mem_singleton.mp h]
      refine ⟨ih1, ?_⟩
      rw [ih2]
      rw [hpe, Finset.not_nonempty_iff_eq_empty, List.toFinset_eq_empty_iff,
        List.drop_eq_nil_iff] at hne
      rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]

/-- An `H₁` step recolours the next site of the sorted list. -/
private lemma h1_move (hS : S.Valid) (hl : l ∈ S.chain.runs 0 S.len S.init) {r : ℕ}
    (hr : r < (S.h1List l).length) :
    ∃ c ∈ avail G (unifList q) (S.at' l (S.tH + r)).1 (S.h1List l)[r] \
        ({S.a, S.b} ∪ donorColors (S.at' l S.tH).2),
      S.at' l (S.tH + r + 1) =
        (recolor (S.at' l (S.tH + r)).1 (S.h1List l)[r] c, (S.at' l S.tH).2) := by
  have hL : (S.h1List l).Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hlen := S.h1_length' l
  obtain ⟨ih1, ih2⟩ := S.h1_inv hS hl r (by omega)
  have h := S.step hl (j := S.tH + r) (by rw [len_eq, tH_eq]; omega)
  rw [S.opts_h1 (by omega)] at h
  have hpe : S.pending (S.at' l (S.tH + r)).1 (S.at' l (S.tH + r)).2 =
      ((S.h1List l).drop r).toFinset := by rw [ih1, ih2]
  have hne : (S.pending (S.at' l (S.tH + r)).1 (S.at' l (S.tH + r)).2).Nonempty := by
    rw [hpe]
    exact ⟨_, List.mem_toFinset.mpr (by rw [List.drop_eq_getElem_cons hr]; exact
      List.mem_cons_self)⟩
  rw [dif_pos hne] at h
  obtain ⟨c, hc, e⟩ := Finset.mem_image.mp h
  have hm : (S.pending (S.at' l (S.tH + r)).1 (S.at' l (S.tH + r)).2).min' hne =
      (S.h1List l)[r] := by
    rw [min'_eq_of_eq hpe hne (hpe ▸ hne), min'_drop hL hr]
  rw [hm, ih1] at hc
  rw [hm, ih1] at e
  exact ⟨c, hc, e.symm⟩

/-- Once the pending set is exhausted the `H₁` steps stay. -/
private lemma h1_still (hS : S.Valid) (hl : l ∈ S.chain.runs 0 S.len S.init) {r : ℕ}
    (hr₁ : (S.h1List l).length ≤ r) (hr₂ : r < S.hset.card) :
    S.at' l (S.tH + r + 1) = S.at' l (S.tH + r) := by
  obtain ⟨ih1, ih2⟩ := S.h1_inv hS hl r (by omega)
  have h := S.step hl (j := S.tH + r) (by rw [len_eq, tH_eq]; omega)
  rw [S.opts_h1 hr₂] at h
  have hpe : S.pending (S.at' l (S.tH + r)).1 (S.at' l (S.tH + r)).2 = ∅ := by
    rw [ih1, ih2, List.drop_eq_nil_of_le hr₁]
    rfl
  have hne : ¬ (S.pending (S.at' l (S.tH + r)).1 (S.at' l (S.tH + r)).2).Nonempty := by
    rw [hpe]
    exact Finset.not_nonempty_empty
  rw [dif_neg hne] at h
  exact Finset.mem_singleton.mp h

private lemma h1_stay' (hS : S.Valid) (hl : l ∈ S.chain.runs 0 S.len S.init) {r : ℕ}
    (hr₁ : (S.h1List l).length ≤ r) (hr₂ : r ≤ S.hset.card) :
    S.at' l (S.tH + r) = S.at' l S.tR := by
  have key : ∀ r', r ≤ r' → r' ≤ S.hset.card → S.at' l (S.tH + r') = S.at' l (S.tH + r) := by
    intro r' hr'
    induction r', hr' using Nat.le_induction with
    | base => intro _; rfl
    | succ r' hr' ih =>
      intro h2
      rw [← add_assoc, S.h1_still hS hl (by omega) (by omega), ih (by omega)]
  exact (key S.hset.card hr₂ le_rfl).symm

/-- The `H₁` stage recolours the pending singletons in increasing order. -/
theorem at_h1 (hS : S.Valid) (hl : l ∈ S.chain.runs 0 S.len S.init) {r : ℕ}
    (hr : r ≤ (S.h1List l).length) :
    S.at' l (S.tH + r) =
      (seqRecolor (S.h1List l) (S.at' l S.tR).1 (S.at' l S.tD).1 r, (S.at' l S.tH).2) := by
  have hn : (S.h1List l).Nodup := Finset.sort_nodup _ _
  have hlen := S.h1_length' l
  have key := seq_of_local hn (fun r => (S.at' l (S.tH + r)).1) (n := (S.h1List l).length)
    le_rfl (fun j hj v hv => by
      obtain ⟨c, -, h⟩ := S.h1_move hS hl hj
      show (S.at' l (S.tH + j + 1)).1 v = (S.at' l (S.tH + j)).1 v
      rw [h]
      exact Function.update_of_ne hv _ _) r hr
  have hend : (S.at' l (S.tH + (S.h1List l).length)).1 = (S.at' l S.tR).1 := by
    rw [S.h1_stay' hS hl le_rfl hlen]
  have h0 : (S.at' l (S.tH + 0)).1 = (S.at' l S.tD).1 := by
    obtain ⟨v, -, hD⟩ := S.step_donor hl
    show (S.at' l S.tH).1 = _
    rw [hD]
  simp only [hend, h0] at key
  refine Prod.ext key ?_
  exact (S.h1_inv hS hl r (by omega)).1

theorem h1_length (hS : S.Valid) (hl : l ∈ S.chain.runs 0 S.len S.init) :
    (S.h1List l).length ≤ S.hset.card := by
  exact S.h1_length' l

theorem h1_stay (hS : S.Valid) (hl : l ∈ S.chain.runs 0 S.len S.init) {r : ℕ}
    (hr₁ : (S.h1List l).length ≤ r) (hr₂ : r ≤ S.hset.card) :
    S.at' l (S.tH + r) = S.at' l S.tR :=
  S.h1_stay' hS hl hr₁ hr₂

theorem h1_choice (hS : S.Valid) (hl : l ∈ S.chain.runs 0 S.len S.init) {r : ℕ}
    (hr : r < (S.h1List l).length) :
    (S.at' l S.tR).1 (S.h1List l)[r] ∈ avail G (unifList q) (S.at' l (S.tH + r)).1 (S.h1List l)[r] \
      ({S.a, S.b} ∪ donorColors (S.at' l S.tH).2) := by
  obtain ⟨c, hc, h⟩ := S.h1_move hS hl hr
  have h1 := S.at_h1 hS hl (r := r + 1) (by omega)
  have hcv : (S.at' l S.tR).1 (S.h1List l)[r] = c := by
    have e := congrArg (fun st => st.1 (S.h1List l)[r]) h1
    have h' : S.at' l (S.tH + (r + 1)) = S.at' l (S.tH + r + 1) := rfl
    simp only [h', h, recolor, Function.update_self] at e
    rw [e, seqRecolor, overwrite_of_mem (List.mem_toFinset.mpr ((mem_take_succ hr _).mpr
      (Or.inr rfl)))]
  rw [hcv]
  exact hc

/-- The `H₁` sites are the pending singletons of `H` at the drawn vector. -/
theorem h1_mem (l : List (State W)) {s : W} :
    s ∈ S.h1List l ↔ s ∈ S.pending (S.at' l S.tD).1 (S.at' l S.tH).2 :=
  S.h1_mem' l

/-- The replacement stage is the iterated replacement. -/
theorem at_replace (hS : S.Valid) (hl : l ∈ S.chain.runs 0 S.len S.init) {i : ℕ}
    (hi : i ≤ S.m') :
    (S.at' l (S.tR + i)).1 = donate S.DY S.a S.b (fun j => pairOf (S.at' l S.tH).2 j)
      (S.at' l S.tR).1 i := by
  have hdisj : ∀ i j : Fin S.m', i ≠ j → Disjoint (S.DY i) (S.DY j) := fun i j hij =>
    P.disjoint _ _ (fun e => hij (hS.don_inj (hS.isl_inj e)))
  induction i with
  | zero =>
    rw [donate_zero]
    rfl
  | succ i ih =>
    have hi' : i < S.m' := by omega
    have hsnd := S.snd_late hl (S.tR + i) (by rw [tR_eq, tH_eq]; omega)
      (by rw [len_eq, tR_eq]; omega)
    have h := S.step_rep hl ⟨i, hi'⟩
    simp only at h
    rw [← add_assoc, h, hsnd]
    funext w
    simp only [replace]
    split_ifs with hw
    · rw [donate_of_mem hdisj _ _ _ _ (i := ⟨i, hi'⟩) (by simp) hw, ih (by omega)]
      rw [donate_of_not_mem]
      intro j hj hwj
      exact disjoint_left.mp (hdisj j ⟨i, hi'⟩ (fun e => by rw [e] at hj; simp at hj)) hwj hw
    · rw [ih (by omega)]
      exact (donate_local hdisj _ _ _ _ ⟨i, hi'⟩ hw).symm

end Setup

end Endpoint.External.RouteModel
