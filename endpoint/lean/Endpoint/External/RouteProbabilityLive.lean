import Endpoint.External.RouteProbabilityStates
import Endpoint.External.RouteProbabilityDonor

/-! # Normalisation of the route distribution

Under the numeric conditions every option set met by a run is nonempty: the
boundary and singleton draws have at least `A/2` choices, a compression has a
completion with the retained support by `eq:retain` at the present exterior
(`global_retain`, since the present assignment is a completion with the
original support), the donor stage is nonempty by `goodVectors_nonempty`,
and an `H₁` move has at least `A/2` choices. Hence the probabilities of the
runs sum to one (`sum_prob_route`).
-/

open Finset ColoringFiveQuarters Endpoint.External.Donor Endpoint.External.Route
  Endpoint.External.Compression Endpoint.External.RouteChain

namespace Endpoint.External.RouteModel

universe u

variable {W : Type u} [Fintype W] [LinearOrder W] {G : SimpleGraph W} [DecidableRel G.Adj]
  {q : ℕ} {P : BlockPartition G q}

namespace Setup

variable (S : Setup P)

/-- A boundary draw has at least `A/2` choices. -/
theorem boundary_card (hS : S.Valid) {A : ℕ} (hN : S.Numeric A) {k : ℕ} (hk : k < S.bList.length)
    (c : W → ℕ) :
    A ≤ 2 * (clearChoices G (unifList q) S.a S.b S.X (S.forbid S.bList[k])
      (earlierColors G S.bList c k S.bList[k]) S.bList[k]).card := by
  have h1 := clearChoices_card (G := G) (L := unifList q) S.a S.b S.X (S.forbid S.bList[k])
    (earlierColors G S.bList c k S.bList[k]) S.bList[k]
  have hmem : S.bList[k] ∈ S.bList := List.getElem_mem hk
  have h2 := hN.bavail _ hmem
  have h3 := hN.bforbid _ hmem
  have h4 := hN.bsmall
  have h5 : (earlierColors G S.bList c k S.bList[k]).card ≤ S.bList.length := by
    unfold earlierColors
    refine card_image_le.trans ((card_filter_le _ _).trans ((List.toFinset_card_le _).trans ?_))
    rw [List.length_take]; omega
  omega

private lemma reach_step {k : ℕ} {l : List (State W)} (hl : l ∈ S.chain.runs 0 k S.init) {j : ℕ}
    (hj : j < k) : S.at' l (j + 1) ∈ S.opts j (S.at' l j) := by
  have h := S.chain.step_mem hl hj
  rw [Nat.zero_add] at h
  exact h

private lemma reach {Q : ℕ → State W → Prop} (h0 : Q 0 S.init)
    (hstep : ∀ j st, Q j st → ∀ t ∈ S.opts j st, Q (j + 1) t) {k : ℕ} {l : List (State W)}
    (hl : l ∈ S.chain.runs 0 k S.init) : Q k (S.at' l k) := by
  suffices h : ∀ j ≤ k, Q j (S.at' l j) from h k le_rfl
  intro j hj
  induction j with
  | zero => exact h0
  | succ j ih => exact hstep j _ (ih (by omega)) _ (S.reach_step hl (by omega))

private lemma mem_opts {j : ℕ} {st t : State W} (ht : t ∈ S.opts j st) :
    (∃ h : j < S.bList.length, ∃ c ∈ clearChoices G (unifList q) S.a S.b S.X (S.forbid S.bList[j])
        (earlierColors G S.bList st.1 j S.bList[j]) S.bList[j],
        t = (recolor st.1 S.bList[j] c, st.2)) ∨
    (S.bList.length ≤ j ∧ ∃ h : j - S.bList.length < S.sList.length,
      ∃ c ∈ (avail G (unifList q) S.X S.sList[j - S.bList.length] ∩
          avail G (unifList q) st.1 S.sList[j - S.bList.length]) \ {S.a, S.b},
        t = (recolor st.1 S.sList[j - S.bList.length] c, st.2)) ∨
    (S.tC ≤ j ∧ ∃ h : j - S.tC < S.m,
      t.1 ∈ completions G (unifList q) (S.Y ⟨j - S.tC, h⟩) S.a S.b st.1
          (S.RA ⟨j - S.tC, h⟩) (S.RB ⟨j - S.tC, h⟩) ∧ t.2 = st.2) ∨
    (j = S.tD ∧ ∃ v ∈ S.goodVectors st.1, t = (st.1, List.ofFn v)) ∨
    (S.tH ≤ j ∧ j < S.tR ∧ ∃ h : (S.pending st.1 st.2).Nonempty,
      ∃ c ∈ avail G (unifList q) st.1 ((S.pending st.1 st.2).min' h) \
          ({S.a, S.b} ∪ donorColors st.2),
        t = (recolor st.1 ((S.pending st.1 st.2).min' h) c, st.2)) ∨
    (S.tR ≤ j ∧ ∃ h : j - S.tR < S.m', t = (S.replace ⟨j - S.tR, h⟩ st.1 st.2, st.2)) ∨
    (j ≠ S.tD ∧ t = st) := by
  have e1 : S.tC = S.bList.length + S.sList.length := rfl
  have e2 : S.tD = S.tC + S.m := rfl
  have e3 : S.tH = S.tD + 1 := rfl
  unfold opts at ht
  split_ifs at ht
  · obtain ⟨c, hc, rfl⟩ := mem_image.mp ht
    exact Or.inl ⟨‹_›, c, hc, rfl⟩
  · obtain ⟨c, hc, rfl⟩ := mem_image.mp ht
    exact Or.inr (Or.inl ⟨by omega, ‹_›, c, hc, rfl⟩)
  · obtain ⟨y, hy, rfl⟩ := mem_image.mp ht
    exact Or.inr (Or.inr (Or.inl ⟨by omega, ‹_›, hy, rfl⟩))
  · rw [mem_singleton] at ht
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, ht⟩)))))
  · obtain ⟨v, hv, rfl⟩ := mem_image.mp ht
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨‹_›, v, hv, rfl⟩)))
  · obtain ⟨c, hc, rfl⟩ := mem_image.mp ht
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, ‹_›, ‹_›, c, hc, rfl⟩))))
  · rw [mem_singleton] at ht
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨‹_›, ht⟩)))))
  · rw [mem_singleton] at ht
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, ‹_›, ht⟩)))))
  · rw [mem_singleton] at ht
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨‹_›, ht⟩)))))

private structure Inv (j : ℕ) (st : State W) : Prop where
  bd : j ≤ S.bList.length → ∀ w, st.1 w ≠ S.X w → w ∈ S.bList.take j
  sg : j ≤ S.tC → ∀ w, st.1 w ≠ S.X w → w ∈ S.bList ∨ w ∈ S.sList
  isl : ∀ i : Fin S.m, j ≤ S.tC + i → ∀ v ∈ S.Y i, st.1 v = S.X v
  ch : j ≤ S.tD → ∀ w, st.1 w ≠ S.X w → w ∈ S.bList ∨ w ∈ S.sList ∨ ∃ i, w ∈ S.Y i
  nil : j ≤ S.tD → st.2 = []
  len : S.tD < j → st.2.length = S.m'
  proper : j ≤ S.tD → st.1 ∈ Ω G (unifList q)

private lemma inv_init (hS : S.Valid) : S.Inv 0 S.init :=
  ⟨fun _ _ h => absurd rfl h, fun _ _ h => absurd rfl h, fun _ _ _ _ => rfl,
    fun _ _ h => absurd rfl h, fun _ => rfl, fun h => absurd h (Nat.not_lt_zero _),
    fun _ => hS.proper⟩

omit [Fintype W] [LinearOrder W] in
private lemma mem_take_succ {l : List W} {j : ℕ} (hj : j < l.length) {w : W} :
    w ∈ l.take (j + 1) ↔ w ∈ l.take j ∨ w = l[j] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.mem_append,
    List.mem_singleton]

omit [Fintype W] in
private lemma recolor_ne {y : W → ℕ} {s w : W} (c : ℕ) (h : w ≠ s) : recolor y s c w = y w := by
  simp [recolor, h]

private lemma inv_step (hS : S.Valid) {j : ℕ} {st : State W} (hst : S.Inv j st) {t : State W}
    (ht : t ∈ S.opts j st) : S.Inv (j + 1) t := by
  have e1 : S.tC = S.bList.length + S.sList.length := rfl
  have e2 : S.tD = S.tC + S.m := rfl
  have e3 : S.tH = S.tD + 1 := rfl
  have e4 : S.tR = S.tH + S.hset.card := rfl
  rcases S.mem_opts ht with ⟨hj, c, hc, rfl⟩ | ⟨hj, hj', c, hc, rfl⟩ | ⟨hj, hj', hy, h2⟩ |
    ⟨hj, v, hv, rfl⟩ | ⟨hj, hj', hp, c, hc, rfl⟩ | ⟨hj, hj', rfl⟩ | ⟨hj, rfl⟩
  · -- boundary
    have hs : S.bList[j] ∈ S.bList := List.getElem_mem hj
    have hsY : ∀ i, S.bList[j] ∉ S.Y i := fun i h =>
      disjoint_left.mp (hS.island_off i) h (by simp [hs])
    refine ⟨fun hj1 w hw => ?_, fun hj1 w hw => ?_, fun i hi v hv => ?_, fun hj1 w hw => ?_,
      fun hj1 => hst.nil (by omega), fun hj1 => by omega, fun hj1 => ?_⟩
    · by_cases hws : w = S.bList[j]
      · exact (mem_take_succ hj).mpr (Or.inr hws)
      · dsimp only at hw
        rw [recolor_ne c hws] at hw
        exact (mem_take_succ hj).mpr (Or.inl (hst.bd (by omega) w hw))
    · by_cases hws : w = S.bList[j]
      · exact Or.inl (hws ▸ hs)
      · dsimp only at hw
        rw [recolor_ne c hws] at hw
        exact hst.sg (by omega) w hw
    · have hvs : v ≠ S.bList[j] := fun h => hsY i (h ▸ hv)
      dsimp only
      rw [recolor_ne c hvs]
      exact hst.isl i (by omega) v hv
    · by_cases hws : w = S.bList[j]
      · exact Or.inl (hws ▸ hs)
      · dsimp only at hw
        rw [recolor_ne c hws] at hw
        exact hst.ch (by omega) w hw
    · have hcs := hc
      simp only [clearChoices, mem_sdiff, mem_union, not_or] at hcs
      obtain ⟨hav, -, hprev⟩ := hcs
      rw [avail, mem_filter] at hav
      apply recolor_mem_Ω (hst.proper (by omega))
      rw [avail, mem_filter]
      refine ⟨hav.1, fun u hu heq => ?_⟩
      by_cases hux : st.1 u = S.X u
      · exact hav.2 u hu (hux ▸ heq)
      · apply hprev
        rw [earlierColors, mem_image]
        exact ⟨u, mem_filter.mpr ⟨List.mem_toFinset.mpr (hst.bd (by omega) u hux), hu⟩, heq⟩
  · -- singles
    have hs : S.sList[j - S.bList.length] ∈ S.sList := List.getElem_mem hj'
    have hsY : ∀ i, S.sList[j - S.bList.length] ∉ S.Y i := fun i h =>
      disjoint_left.mp (hS.island_off i) h (by simp [hs])
    refine ⟨fun hj1 => by omega, fun hj1 w hw => ?_, fun i hi v hv => ?_, fun hj1 w hw => ?_,
      fun hj1 => hst.nil (by omega), fun hj1 => by omega, fun hj1 => ?_⟩
    · by_cases hws : w = S.sList[j - S.bList.length]
      · exact Or.inr (hws ▸ hs)
      · dsimp only at hw
        rw [recolor_ne c hws] at hw
        exact hst.sg (by omega) w hw
    · have hvs : v ≠ S.sList[j - S.bList.length] := fun h => hsY i (h ▸ hv)
      dsimp only
      rw [recolor_ne c hvs]
      exact hst.isl i (by omega) v hv
    · by_cases hws : w = S.sList[j - S.bList.length]
      · exact Or.inr (Or.inl (hws ▸ hs))
      · dsimp only at hw
        rw [recolor_ne c hws] at hw
        exact hst.ch (by omega) w hw
    · exact recolor_mem_Ω (hst.proper (by omega)) (mem_inter.mp (mem_sdiff.mp hc).1).2
  · -- compression
    obtain ⟨hyΩ, hyout, -, -⟩ := mem_filter.mp hy
    refine ⟨fun hj1 => by omega, fun hj1 => by omega, fun i hi v hv => ?_, fun hj1 w hw => ?_,
      fun hj1 => h2.trans (hst.nil (by omega)), fun hj1 => by omega, fun _ => hyΩ⟩
    · have hne : S.isl i ≠ S.isl ⟨j - S.tC, hj'⟩ := fun h => by
        have := congrArg Fin.val (hS.isl_inj h)
        simp only at this
        omega
      have hv' : v ∉ S.Y ⟨j - S.tC, hj'⟩ := disjoint_left.mp (P.disjoint _ _ hne) hv
      rw [hyout v hv']
      exact hst.isl i (by omega) v hv
    · by_cases hwY : w ∈ S.Y ⟨j - S.tC, hj'⟩
      · exact Or.inr (Or.inr ⟨_, hwY⟩)
      · rw [hyout w hwY] at hw
        exact hst.ch (by omega) w hw
  · -- donor
    refine ⟨fun hj1 => by omega, fun hj1 => by omega, fun i hi => by have := i.isLt; omega,
      fun hj1 => by omega, fun hj1 => by omega, fun _ => List.length_ofFn, fun hj1 => by omega⟩
  · -- H₁
    exact ⟨fun hj1 => by omega, fun hj1 => by omega, fun i hi => by have := i.isLt; omega,
      fun hj1 => by omega, fun hj1 => by omega, fun _ => hst.len (by omega), fun hj1 => by omega⟩
  · -- replacement
    exact ⟨fun hj1 => by omega, fun hj1 => by omega, fun i hi => by have := i.isLt; omega,
      fun hj1 => by omega, fun hj1 => by omega, fun _ => hst.len (by omega), fun hj1 => by omega⟩
  · -- stay
    refine ⟨fun hj1 w hw => List.take_subset_take_left _ (by omega) (hst.bd (by omega) w hw),
      fun hj1 => hst.sg (by omega), fun i hi => hst.isl i (by omega), fun hj1 => hst.ch (by omega),
      fun hj1 => hst.nil (by omega), fun hj1 => hst.len (by omega), fun hj1 => hst.proper (by omega)⟩

private lemma inv_of_runs (hS : S.Valid) {k : ℕ} {l : List (State W)}
    (hl : l ∈ S.chain.runs 0 k S.init) : S.Inv k (S.at' l k) :=
  S.reach (Q := S.Inv) (S.inv_init hS) (fun _ _ h _ ht => S.inv_step hS h ht) hl

omit [LinearOrder W] in
private lemma avail_card_le (x y : W → ℕ) (s : W) (D : Finset W)
    (hD : ∀ w, G.Adj s w → y w ≠ x w → w ∈ D) :
    (avail G (unifList q) x s).card ≤
      (avail G (unifList q) x s ∩ avail G (unifList q) y s).card + D.card := by
  have hsub : avail G (unifList q) x s ⊆
      (avail G (unifList q) x s ∩ avail G (unifList q) y s) ∪ D.image y := by
    intro c hc
    by_cases h : ∀ u, G.Adj s u → y u ≠ c
    · have hc' := hc
      rw [avail, mem_filter] at hc'
      exact mem_union_left _ (mem_inter.mpr ⟨hc, by rw [avail, mem_filter]; exact ⟨hc'.1, h⟩⟩)
    · push Not at h
      obtain ⟨u, hu, hyu⟩ := h
      rw [avail, mem_filter] at hc
      exact mem_union_right _
        (mem_image.mpr ⟨u, hD u hu (by rw [hyu]; exact (hc.2 u hu).symm), hyu⟩)
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

private lemma card_image_recolor (y : W → ℕ) (s : W) (v : List (ℕ × ℕ)) (F : Finset ℕ) :
    (F.image fun c => (recolor y s c, v)).card = F.card := by
  refine card_image_of_injective _ fun c c' h => ?_
  have := congrFun (congrArg Prod.fst h) s
  simpa [recolor] using this

private lemma donorColors_card (v : List (ℕ × ℕ)) : (donorColors v).card ≤ 2 * v.length := by
  unfold donorColors
  refine (card_union_le _ _).trans ?_
  have h1 := List.toFinset_card_le (v.map Prod.fst)
  have h2 := List.toFinset_card_le (v.map Prod.snd)
  simp only [List.length_map] at h1 h2
  omega

private lemma opts_bdry {j : ℕ} (h : j < S.bList.length) (st : State W) :
    S.opts j st = (clearChoices G (unifList q) S.a S.b S.X (S.forbid S.bList[j])
        (earlierColors G S.bList st.1 j S.bList[j]) S.bList[j]).image
      fun c => (recolor st.1 S.bList[j] c, st.2) := by
  unfold opts
  rw [dif_pos h]

private lemma opts_single {j : ℕ} (h1 : S.bList.length ≤ j)
    (h2 : j - S.bList.length < S.sList.length) (st : State W) :
    S.opts j st = ((avail G (unifList q) S.X S.sList[j - S.bList.length] ∩
        avail G (unifList q) st.1 S.sList[j - S.bList.length]) \ {S.a, S.b}).image
      fun c => (recolor st.1 S.sList[j - S.bList.length] c, st.2) := by
  unfold opts
  rw [dif_neg (by omega), dif_pos h2]

private lemma opts_h1 {j : ℕ} (h1 : S.tH ≤ j) (h2 : j < S.tR) (st : State W)
    (h : (S.pending st.1 st.2).Nonempty) :
    S.opts j st = (avail G (unifList q) st.1 ((S.pending st.1 st.2).min' h) \
        ({S.a, S.b} ∪ donorColors st.2)).image
      fun c => (recolor st.1 ((S.pending st.1 st.2).min' h) c, st.2) := by
  have e1 : S.tC = S.bList.length + S.sList.length := rfl
  have e2 : S.tD = S.tC + S.m := rfl
  have e3 : S.tH = S.tD + 1 := rfl
  unfold opts
  rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), if_neg (by omega), if_pos h2,
    dif_pos h]

/-- The donor vector of a run reaching the `H₁` stage is drawn at time `tD`. -/
private lemma donor_mem {k : ℕ} {l : List (State W)} (hl : l ∈ S.chain.runs 0 k S.init)
    (hk : S.tH ≤ k) :
    ∃ v ∈ S.goodVectors (S.at' l S.tD).1, S.at' l S.tH = ((S.at' l S.tD).1, List.ofFn v) := by
  have e1 : S.tC = S.bList.length + S.sList.length := rfl
  have e2 : S.tD = S.tC + S.m := rfl
  have e3 : S.tH = S.tD + 1 := rfl
  have e4 : S.tR = S.tH + S.hset.card := rfl
  have h := S.reach_step hl (j := S.tD) (by omega)
  rcases S.mem_opts h with ⟨hj, -⟩ | ⟨hj, hj', -⟩ | ⟨hj, hj', -⟩ |
    ⟨-, v, hv, e⟩ | ⟨hj, -⟩ | ⟨hj, -⟩ | ⟨hj, -⟩
  · omega
  · omega
  · omega
  · exact ⟨v, hv, e⟩
  · omega
  · omega
  · exact absurd rfl hj

/-- A colouring differing from `z` only on pending sites of `z` has no other pending sites:
donor positions lie in islands, which avoid `H`. -/
private lemma pending_sub (hS : S.Valid) {z c : W → ℕ} {vv : List (ℕ × ℕ)}
    (hc : ∀ w, c w ≠ z w → w ∈ S.pending z vv) : S.pending c vv ⊆ S.pending z vv := by
  intro s hs
  by_cases hsz : c s = z s
  · obtain ⟨hsH, hab, i, u, hu, hadj, hcu⟩ := mem_filter.mp hs
    have huz : c u = z u := by
      by_contra hne
      have huH : u ∈ S.hset := (mem_filter.mp (hc u hne)).1
      exact disjoint_left.mp (hS.island_off (S.don i)) hu (mem_union_right _ huH)
    exact mem_filter.mpr ⟨hsH, by rw [← hsz]; exact hab, i, u, hu, hadj,
      by rw [← huz]; exact hcu⟩
  · exact hc s hsz

/-- One step of the `H₁` stage: the sites changed since time `tD` stay pending sites of the
colouring at time `tD`, and they no longer use the pair. -/
private lemma h1_step (hS : S.Valid) {z : W → ℕ} {vv : List (ℕ × ℕ)} {j : ℕ} (hj1 : S.tH ≤ j)
    (hj2 : j < S.tR) {st : State W}
    (hst : st.2 = vv ∧ ∀ w, st.1 w ≠ z w → w ∈ S.pending z vv ∧ st.1 w ≠ S.a ∧ st.1 w ≠ S.b)
    {t : State W} (ht : t ∈ S.opts j st) :
    t.2 = vv ∧ ∀ w, t.1 w ≠ z w → w ∈ S.pending z vv ∧ t.1 w ≠ S.a ∧ t.1 w ≠ S.b := by
  have e1 : S.tC = S.bList.length + S.sList.length := rfl
  have e2 : S.tD = S.tC + S.m := rfl
  have e3 : S.tH = S.tD + 1 := rfl
  rcases S.mem_opts ht with ⟨hj, -⟩ | ⟨hj, hj', -⟩ | ⟨hj, hj', -⟩ |
    ⟨hj, -⟩ | ⟨-, -, hp, c, hc, rfl⟩ | ⟨hj, -⟩ | ⟨-, rfl⟩
  · omega
  · omega
  · omega
  · omega
  · refine ⟨hst.1, fun w hw => ?_⟩
    have hsub : S.pending st.1 st.2 ⊆ S.pending z vv := by
      rw [hst.1]
      exact S.pending_sub hS fun w hw => (hst.2 w hw).1
    have hsP := hsub ((S.pending st.1 st.2).min'_mem hp)
    simp only [mem_sdiff, mem_union, mem_insert, mem_singleton, not_or] at hc
    by_cases hws : w = (S.pending st.1 st.2).min' hp
    · subst hws
      refine ⟨hsP, ?_⟩
      simp only [recolor, Function.update_self]
      exact ⟨hc.2.1.1, hc.2.1.2⟩
    · dsimp only at hw ⊢
      rw [recolor_ne c hws] at hw ⊢
      exact hst.2 w hw
  · omega
  · exact hst

/-- Along a prefix ending in the `H₁` stage, the sites changed since time `tD` are pending
sites of the colouring at time `tD` for the drawn vector. -/
private lemma h1_reach (hS : S.Valid) {k : ℕ} {l : List (State W)}
    (hl : l ∈ S.chain.runs 0 k S.init) (hk1 : S.tH ≤ k) (hk2 : k ≤ S.tR) :
    ∀ j, S.tH ≤ j → j ≤ k →
      (S.at' l j).2 = (S.at' l S.tH).2 ∧ ∀ w, (S.at' l j).1 w ≠ (S.at' l S.tD).1 w →
        w ∈ S.pending (S.at' l S.tD).1 (S.at' l S.tH).2 ∧ (S.at' l j).1 w ≠ S.a ∧
          (S.at' l j).1 w ≠ S.b := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    intro _
    obtain ⟨v, -, e⟩ := S.donor_mem hl hk1
    exact ⟨rfl, fun w hw => absurd (congrFun (congrArg Prod.fst e) w) hw⟩
  | succ j hj ih =>
    intro hjk
    exact S.h1_step hS (by omega) (by omega) (ih (by omega)) (S.reach_step hl (by omega))

omit [Fintype W] [LinearOrder W] [DecidableRel G.Adj] in
private lemma pairOf_ofFn {n : ℕ} (v : Fin n → ℕ × ℕ) (i : Fin n) :
    pairOf (List.ofFn v) i = v i := by
  unfold pairOf
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

open scoped Classical in
/-- By Test 4 the pending sites at a good vector number at most `h1cap`. -/
private lemma pending_card {A : ℕ} (hN : S.Numeric A) {z : W → ℕ} {v : Fin S.m' → ℕ × ℕ}
    (hv : v ∈ S.goodVectors z) : (S.pending z (List.ofFn v)).card ≤ S.h1cap := by
  have hq : 0 < q := by have := hN.q1000; omega
  have hT : ∀ i, incidences G (S.DY i) z (S.hUsers z) (v i) ≤ 128 * S.tcap i / q := by
    intro i
    have h1 := (mem_filter.mp hv).1
    rw [Fintype.mem_piFinset] at h1
    have h2 : q * incidences G (S.DY i) z (S.hUsers z) (v i) ≤ 128 * S.tcap i :=
      (mem_filter.mp (h1 i)).2.2.2.2
    rw [Nat.le_div_iff_mul_le hq]
    exact (Nat.mul_comm _ _).trans_le h2
  calc (S.pending z (List.ofFn v)).card
      ≤ (univ.biUnion fun i => ((S.DY i).filter fun u => z u = (v i).1 ∨ z u = (v i).2).biUnion
          fun u => G.neighborFinset u ∩ S.hUsers z).card := by
        apply card_le_card
        intro s hs
        obtain ⟨hsH, hab, i, u, hu, hadj, hc⟩ := mem_filter.mp hs
        rw [pairOf_ofFn] at hc
        refine mem_biUnion.mpr ⟨i, mem_univ _, mem_biUnion.mpr ⟨u, mem_filter.mpr ⟨hu, hc⟩, ?_⟩⟩
        exact mem_inter.mpr ⟨(G.mem_neighborFinset u s).mpr hadj, mem_filter.mpr ⟨hsH, hab⟩⟩
    _ ≤ ∑ i, (((S.DY i).filter fun u => z u = (v i).1 ∨ z u = (v i).2).biUnion
          fun u => G.neighborFinset u ∩ S.hUsers z).card := card_biUnion_le
    _ ≤ ∑ i, incidences G (S.DY i) z (S.hUsers z) (v i) :=
        sum_le_sum fun i _ => by unfold incidences; exact card_biUnion_le
    _ ≤ ∑ i, 128 * S.tcap i / q := sum_le_sum fun i _ => hT i
    _ = S.h1cap := rfl

/-- Every option set of a draw step met by a run has at least `A/2` elements. -/
theorem draw_card (hS : S.Valid) {A : ℕ} (hN : S.Numeric A) {k : ℕ} {l : List (State W)}
    (hl : l ∈ S.chain.runs 0 k S.init)
    (hdraw : k < S.tC ∨ (S.tH ≤ k ∧ k < S.tR ∧ (S.pending (S.at' l k).1 (S.at' l k).2).Nonempty)) :
    A ≤ 2 * (S.opts k (S.at' l k)).card := by
  have e1 : S.tC = S.bList.length + S.sList.length := rfl
  have e2 : S.tD = S.tC + S.m := rfl
  have e3 : S.tH = S.tD + 1 := rfl
  have e4 : S.tR = S.tH + S.hset.card := rfl
  have hI := S.inv_of_runs hS hl
  rcases hdraw with hk | ⟨hk1, hk2, hp⟩
  · generalize S.at' l k = st at hI ⊢
    by_cases hkb : k < S.bList.length
    · rw [S.opts_bdry hkb, card_image_recolor]
      exact S.boundary_card hS hN hkb st.1
    · have hkb' : k - S.bList.length < S.sList.length := by omega
      rw [S.opts_single (by omega) hkb', card_image_recolor]
      have hs : S.sList[k - S.bList.length] ∈ S.sList := List.getElem_mem hkb'
      have h1 := avail_card_le (G := G) (q := q) S.X st.1 S.sList[k - S.bList.length]
        (S.bList.toFinset ∪ S.sList.toFinset) (fun w _ hw => by
          rcases hI.sg (by omega) w hw with h | h
          · exact mem_union_left _ (List.mem_toFinset.mpr h)
          · exact mem_union_right _ (List.mem_toFinset.mpr h))
      have h2 := card_le_card_sdiff_add_card
        (s := avail G (unifList q) S.X S.sList[k - S.bList.length] ∩
          avail G (unifList q) st.1 S.sList[k - S.bList.length]) (t := ({S.a, S.b} : Finset ℕ))
      have h3 : ({S.a, S.b} : Finset ℕ).card ≤ 2 := card_le_two
      have h4 := card_union_le S.bList.toFinset S.sList.toFinset
      have h5 := List.toFinset_card_le S.bList
      have h6 := List.toFinset_card_le S.sList
      have h7 := hN.savail _ hs
      have h8 := hN.ssmall
      omega
  · obtain ⟨v, hv, eH⟩ := S.donor_mem hl hk1
    have hH := S.h1_reach hS hl hk1 hk2.le k hk1 le_rfl
    have hT : S.Inv S.tD (S.at' l S.tD) := by
      have h := S.inv_of_runs hS (S.chain.take_mem_runs hl (m := S.tD) (by omega))
      have e : S.at' (l.take S.tD) S.tD = S.at' l S.tD := UChain.stateAt_take le_rfl
      rw [e] at h
      exact h
    have hP : (S.pending (S.at' l S.tD).1 (S.at' l S.tH).2).card ≤ S.h1cap := by
      rw [eH]
      exact S.pending_card hN hv
    generalize S.at' l k = st at hI hp hH ⊢
    rw [S.opts_h1 hk1 hk2 st hp, card_image_recolor]
    have hs : (S.pending st.1 st.2).min' hp ∈ S.hset :=
      (mem_filter.mp ((S.pending st.1 st.2).min'_mem hp)).1
    set s := (S.pending st.1 st.2).min' hp
    set Pz := S.pending (S.at' l S.tD).1 (S.at' l S.tH).2 with hPz
    set D := S.bList.toFinset ∪ S.sList.toFinset ∪ Pz ∪
      (G.neighborFinset s).filter fun w => ∃ i, w ∈ S.Y i with hD
    have h1 := avail_card_le (G := G) (q := q) S.X st.1 s D (fun w hsw hw => by
      by_cases hzw : (S.at' l S.tD).1 w = S.X w
      · have hw' : st.1 w ≠ (S.at' l S.tD).1 w := by rw [hzw]; exact hw
        exact mem_union_left _ (mem_union_right _ (hH.2 w hw').1)
      · rcases hT.ch le_rfl w hzw with h | h | h
        · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (List.mem_toFinset.mpr h)))
        · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (List.mem_toFinset.mpr h)))
        · exact mem_union_right _ (mem_filter.mpr ⟨(G.mem_neighborFinset s w).mpr hsw, h⟩))
    have h2 : (avail G (unifList q) S.X s ∩ avail G (unifList q) st.1 s).card ≤
        (avail G (unifList q) st.1 s).card := card_le_card inter_subset_right
    have h3 := card_le_card_sdiff_add_card (s := avail G (unifList q) st.1 s)
      (t := ({S.a, S.b} ∪ donorColors st.2 : Finset ℕ))
    have h4 := card_union_le ({S.a, S.b} : Finset ℕ) (donorColors st.2)
    have h5 : ({S.a, S.b} : Finset ℕ).card ≤ 2 := card_le_two
    have h6 := donorColors_card st.2
    have h7 := hI.len (by omega)
    have h8 : D.card ≤ S.bList.length + S.sList.length + Pz.card +
        ((G.neighborFinset s).filter fun w => ∃ i, w ∈ S.Y i).card := by
      rw [hD]
      have := card_union_le (S.bList.toFinset ∪ S.sList.toFinset ∪ Pz)
        ((G.neighborFinset s).filter fun w => ∃ i, w ∈ S.Y i)
      have := card_union_le (S.bList.toFinset ∪ S.sList.toFinset) Pz
      have := card_union_le S.bList.toFinset S.sList.toFinset
      have := List.toFinset_card_le S.bList
      have := List.toFinset_card_le S.sList
      omega
    have h9 := hN.havail s hs
    omega

private lemma live_of_nonempty {σ : Type*} [DecidableEq σ] (C : UChain σ) :
    ∀ (n k : ℕ) (s : σ), (∀ j < n, ∀ l ∈ C.runs k j s,
      (C.opts (k + j) (UChain.stateAt s l j)).Nonempty) → C.Live k n s
  | 0, _, _, _ => trivial
  | n + 1, k, s, h => by
    refine ⟨?_, fun t ht => live_of_nonempty C n (k + 1) t fun j hj l hl => ?_⟩
    · have h0 := h 0 (Nat.succ_pos n) [] (by rw [UChain.runs_zero]; exact mem_singleton_self _)
      rw [Nat.add_zero, UChain.stateAt_zero] at h0
      exact h0
    · have h1 := h (j + 1) (by omega) (t :: l) (C.cons_mem_runs.mpr ⟨ht, hl⟩)
      have hlen := C.length_of_mem_runs hl
      have e : UChain.stateAt s (t :: l) (j + 1) = UChain.stateAt t l j := by
        simp only [UChain.stateAt, List.getD_cons_succ]
        rw [List.getD_eq_getElem _ _ (by simp [hlen]), List.getD_eq_getElem _ _ (by simp [hlen])]
      rw [e, show k + (j + 1) = k + 1 + j by omega] at h1
      exact h1

private lemma comp_nonempty (hS : S.Valid) {A : ℕ} (hN : S.Numeric A) (i : Fin S.m) {y : W → ℕ}
    (hy : y ∈ Ω G (unifList q)) (hY : ∀ v ∈ S.Y i, y v = S.X v)
    (h127 : 127 < (S.zA i).card + (S.zB i).card) :
    (completions G (unifList q) (S.Y i) S.a S.b y (S.RA i) (S.RB i)).Nonempty := by
  have hdis : Disjoint (S.zA i) (S.zB i) := by
    rw [disjoint_left]
    intro v hva hvb
    exact hS.ne ((mem_filter.mp hva).2.symm.trans (mem_filter.mp hvb).2)
  have hret := retained_card (G := islandGraph G (S.Y i)) hdis
  have hmem : y ∈ completions G (unifList q) (S.Y i) S.a S.b y (S.zA i) (S.zB i) := by
    refine mem_filter.mpr ⟨hy, fun _ _ => rfl, ?_, ?_⟩
    · unfold zA; exact filter_congr fun v hv => by rw [hY v hv]
    · unfold zB; exact filter_congr fun v hv => by rw [hY v hv]
  have hg := global_retain hN.q1000 hN.deg (hN.dense i) hy hS.ne
    (retainedA_subset (G := islandGraph G (S.Y i)) (S.zA i) (S.zB i))
    (retainedB_subset (G := islandGraph G (S.Y i)) (S.zA i) (S.zB i)) (by omega)
  have hpos : 0 < (completions G (unifList q) (S.Y i) S.a S.b y (S.zA i) (S.zB i)).card :=
    card_pos.mpr ⟨y, hmem⟩
  rw [← card_pos]
  by_contra h0
  have h0' : (completions G (unifList q) (S.Y i) S.a S.b y (S.RA i) (S.RB i)).card = 0 := by
    omega
  unfold RA RB at h0'
  rw [h0', Nat.cast_zero, zero_mul, zero_mul] at hg
  have : (0 : ℝ) < (completions G (unifList q) (S.Y i) S.a S.b y (S.zA i) (S.zB i)).card := by
    exact_mod_cast hpos
  linarith

/-- The route chain is live. -/
theorem live (hS : S.Valid) {A : ℕ} (hA : 0 < A) (hN : S.Numeric A)
    (hD : ∀ l ∈ S.chain.runs 0 S.tD S.init, S.DonorInputs (S.at' l S.tD).1) :
    S.chain.Live 0 S.len S.init := by
  have e1 : S.tC = S.bList.length + S.sList.length := rfl
  have e2 : S.tD = S.tC + S.m := rfl
  have e3 : S.tH = S.tD + 1 := rfl
  have e4 : S.tR = S.tH + S.hset.card := rfl
  have e5 : S.len = S.tR + S.m' := rfl
  refine live_of_nonempty S.chain S.len 0 S.init fun j hj l hl => ?_
  rw [Nat.zero_add]
  show (S.opts j (S.at' l j)).Nonempty
  have hI := S.inv_of_runs hS hl
  rcases lt_or_ge j S.tC with hjC | hjC
  · exact card_pos.mp (by have := S.draw_card hS hN hl (Or.inl hjC); omega)
  rcases lt_or_ge j S.tD with hjD | hjD
  · have h3 : j - S.tC < S.m := by omega
    have hP := hI.proper (by omega)
    have hY := hI.isl ⟨j - S.tC, h3⟩ (by simp only; omega)
    generalize S.at' l j = st at hP hY ⊢
    unfold opts
    rw [dif_neg (by omega), dif_neg (by omega), dif_pos h3]
    split_ifs with h127
    · exact (S.comp_nonempty hS hN _ hP hY h127).image _
    · exact singleton_nonempty _
  rcases eq_or_lt_of_le hjD with hjD' | hjD'
  · obtain rfl := hjD'
    have hG := S.goodVectors_nonempty hS (hD l hl)
    generalize S.at' l S.tD = st at hG ⊢
    unfold opts
    rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), if_pos rfl]
    exact hG.image _
  rcases lt_or_ge j S.tR with hjR | hjR
  · by_cases hp : (S.pending (S.at' l j).1 (S.at' l j).2).Nonempty
    · exact card_pos.mp (by have := S.draw_card hS hN hl (Or.inr ⟨by omega, hjR, hp⟩); omega)
    · generalize S.at' l j = st at hp ⊢
      unfold opts
      rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), if_neg (by omega),
        if_pos hjR, dif_neg hp]
      exact singleton_nonempty _
  · unfold opts
    rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), if_neg (by omega),
      if_neg (by omega), dif_pos (by omega)]
    exact singleton_nonempty _

/-- Normalisation of the route distribution. -/
theorem sum_prob_route (hS : S.Valid) {A : ℕ} (hA : 0 < A) (hN : S.Numeric A)
    (hD : ∀ l ∈ S.chain.runs 0 S.tD S.init, S.DonorInputs (S.at' l S.tD).1) :
    ∑ l ∈ S.chain.runs 0 S.len S.init, S.chain.prob 0 S.init l = 1 :=
  S.chain.sum_prob (S.live hS hA hN hD)

end Setup

end Endpoint.External.RouteModel
