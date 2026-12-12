import Endpoint.External.RouteVisitsReplay
import Endpoint.External.RouteExploreDonor
import Endpoint.External.RouteCongestionReduce
import Endpoint.External.DiscoveryTested

/-! # The stage sums along an actual reconstruction

A colouring `y` is *visited* at time `τ` by the canonical route of a source if a
run reaches it there, on the first half (the chain state) or on the second half
(the chain state flipped on the tracked tree sites, `secondAt`): `IsVisit`.

Route facts at a visit (`route.tex`, "Recovering the original coloring"):

* `visit_outside`: the core blocks outside `U` agree with `X`;
* `visit_users`: inside `U` there are at most `W + 2m ≤ 3W` visible users
  (singleton moves and compressions only delete users, a replaced island has at
  most two users by Test 1).

Exploration facts: the new positions of distinct events are disjoint
(`newPos_disjoint`), inside a block they lie in `V_β^*` (`newPos_Vstar`).

Hence along the complete record of a good source the potential is at most
`B = 3L + C₇ (6 + C₃) L` (`pot_le`): visible blocks at most `3L`; positions at most
`|tested|/q ≤ 3W` (`explore:tested`); the shadow inside `U` at most one per visible
island user; the shadow outside `U` at most `Ψ ≤ C₃ L` (`eq:good`).
-/

open Finset ColoringFiveQuarters Endpoint.External.Route Endpoint.External.RouteModel
  Endpoint.External.Compression Endpoint.External.Discovery Endpoint.External.Fine
  Endpoint.External.RouteChain Endpoint.External.RouteExplore

noncomputable section

namespace Endpoint.External.RouteVisits

universe u

variable {W : Type u} [Fintype W] [LinearOrder W] {G : SimpleGraph W} [DecidableRel G.Adj]
  {q : ℕ}

/-- `y` is visited at time `τ` by a run of `S`, on the first or on the second half. -/
def IsVisit {P : BlockPartition G q} (S : Setup P) (τ : ℕ) (y : W → ℕ) : Prop :=
  ∃ l ∈ S.chain.runs 0 τ S.init, (S.at' l τ).1 = y ∨ (S.nB ≤ τ ∧ S.secondAt l τ = y)

/-- The potential bound `B = 3L + C₇ (6 + C₃) L`. -/
def Bpot (E : Explorer G q) (K : Constants) (L : ℕ) : ℝ :=
  3 * L + C7 E K.af * (6 + K.C3) * L

variable {E : Explorer G q} {K : Constants} {j : W} {X : W → ℕ} {T : Finset W}
  {forbid : W → Finset ℕ} {L : ℕ}

local notation "Sx" => setupOf E K.af j X T forbid

private lemma rv_step {P : BlockPartition G q} (S : Setup P) {τ : ℕ} {l : List (State W)}
    (hl : l ∈ S.chain.runs 0 τ S.init) {k : ℕ} (hk : k < τ) :
    S.at' l (k + 1) ∈ S.opts k (S.at' l k) := by
  have h := S.chain.step_mem hl hk
  rw [Nat.zero_add] at h
  exact h

omit [Fintype W] in
private lemma recolor_user {y : W → ℕ} {s w : W} {c a b : ℕ} (hc : ¬ (c = a ∨ c = b))
    (hw : recolor y s c w = a ∨ recolor y s c w = b) : y w = a ∨ y w = b := by
  by_cases h : w = s
  · subst h
    simp only [recolor, Function.update_self] at hw
    exact absurd hw hc
  · simpa only [recolor, Function.update_of_ne h] using hw

/-- Before the replacements, a step creates no user of the pair except original users. -/
private lemma opts_early {P : BlockPartition G q} (S : Setup P) {k : ℕ} {st t : State W}
    (ht : t ∈ S.opts k st) (hk : k < S.tR) (w : W) (hw : t.1 w = S.a ∨ t.1 w = S.b) :
    (st.1 w = S.a ∨ st.1 w = S.b) ∨ (S.X w = S.a ∨ S.X w = S.b) := by
  unfold Setup.opts at ht
  split_ifs at ht with h₁ h₂ h₃ h₄ h₅ h₆
  · obtain ⟨c, hc, rfl⟩ := mem_image.mp ht
    left
    refine recolor_user ?_ hw
    unfold clearChoices at hc
    simp only [mem_sdiff, mem_union, mem_insert, mem_singleton] at hc
    tauto
  · obtain ⟨c, hc, rfl⟩ := mem_image.mp ht
    left
    refine recolor_user ?_ hw
    simp only [mem_sdiff, mem_insert, mem_singleton] at hc
    tauto
  · obtain ⟨y, hy, rfl⟩ := mem_image.mp ht
    have hy' := (mem_filter.mp hy).2
    by_cases hwY : w ∈ S.Y ⟨k - S.tC, h₃⟩
    · right
      rcases hw with hw | hw
      · have h1 : w ∈ (S.Y ⟨k - S.tC, h₃⟩).filter (fun v => y v = S.a) :=
          mem_filter.mpr ⟨hwY, hw⟩
        rw [hy'.2.1] at h1
        exact Or.inl (mem_filter.mp (retainedA_subset _ _ h1)).2
      · have h1 : w ∈ (S.Y ⟨k - S.tC, h₃⟩).filter (fun v => y v = S.b) :=
          mem_filter.mpr ⟨hwY, hw⟩
        rw [hy'.2.2] at h1
        exact Or.inr (mem_filter.mp (retainedB_subset _ _ h1)).2
    · left
      rw [← hy'.1 w hwY]
      exact hw
  · rw [mem_singleton.mp ht] at hw
    exact Or.inl hw
  · obtain ⟨v, -, rfl⟩ := mem_image.mp ht
    exact Or.inl hw
  · obtain ⟨c, hc, rfl⟩ := mem_image.mp ht
    left
    refine recolor_user ?_ hw
    simp only [mem_sdiff, mem_union, mem_insert, mem_singleton] at hc
    tauto
  · rw [mem_singleton.mp ht] at hw
    exact Or.inl hw

/-- The donor step records a good vector and keeps the colouring. -/
private lemma opts_donor {P : BlockPartition G q} (S : Setup P) {st t : State W}
    (ht : t ∈ S.opts S.tD st) : t.1 = st.1 ∧ ∃ v ∈ S.goodVectors st.1, t.2 = List.ofFn v := by
  have e1 : S.tC = S.bList.length + S.sList.length := rfl
  have e2 : S.tD = S.tC + S.m := rfl
  unfold Setup.opts at ht
  split_ifs at ht with h₁ h₂ h₃ h₄
  all_goals first
    | omega
    | skip
  obtain ⟨v, hv, rfl⟩ := mem_image.mp ht
  exact ⟨rfl, v, hv, rfl⟩

/-- Between the donor step and the replacements only `hset` changes. -/
private lemma opts_mid {P : BlockPartition G q} (S : Setup P) {k : ℕ} {st t : State W}
    (ht : t ∈ S.opts k st) (hk1 : S.tD < k) (hk2 : k < S.tR) :
    t.2 = st.2 ∧ ∀ w ∉ S.hset, t.1 w = st.1 w := by
  have e1 : S.tC = S.bList.length + S.sList.length := rfl
  have e2 : S.tD = S.tC + S.m := rfl
  unfold Setup.opts at ht
  split_ifs at ht with h₁ h₂ h₃ h₄ h₅ h₆
  all_goals first
    | omega
    | (rw [mem_singleton.mp ht]; exact ⟨rfl, fun _ _ => rfl⟩)
    | skip
  · obtain ⟨c, -, rfl⟩ := mem_image.mp ht
    refine ⟨rfl, fun w hw => Function.update_of_ne (fun e => hw ?_) _ _⟩
    rw [e]
    exact (mem_filter.mp ((S.pending st.1 st.2).min'_mem ‹_›)).1

/-- From the replacements on, a step replaces one donor island or stays. -/
private lemma opts_late {P : BlockPartition G q} (S : Setup P) {k : ℕ} {st t : State W}
    (ht : t ∈ S.opts k st) (hk : S.tR ≤ k) :
    t.2 = st.2 ∧ (t.1 = st.1 ∨ ∃ h : k - S.tR < S.m', t.1 = S.replace ⟨k - S.tR, h⟩ st.1 st.2) := by
  have e1 : S.tC = S.bList.length + S.sList.length := rfl
  have e2 : S.tD = S.tC + S.m := rfl
  have e3 : S.tR = S.tD + 1 + S.hset.card := rfl
  unfold Setup.opts at ht
  split_ifs at ht with h₁ h₂ h₃ h₄ h₅ h₆ h₇
  all_goals first
    | omega
    | (rw [mem_singleton.mp ht]; exact ⟨rfl, Or.inl rfl⟩)
    | skip
  rw [mem_singleton.mp ht]
  exact ⟨rfl, Or.inr ⟨‹_›, rfl⟩⟩

private lemma DY_disj {P : BlockPartition G q} {S : Setup P} (hS : S.Valid) {i i' : Fin S.m'}
    (h : i ≠ i') : Disjoint (S.DY i) (S.DY i') := by
  unfold Setup.DY Setup.Y
  exact P.disjoint _ _ fun e => h (hS.don_inj (hS.isl_inj e))

private lemma run_early {P : BlockPartition G q} (S : Setup P) {τ : ℕ} {l : List (State W)}
    (hl : l ∈ S.chain.runs 0 τ S.init) : ∀ t ≤ τ, t ≤ S.tR → ∀ w,
      ((S.at' l t).1 w = S.a ∨ (S.at' l t).1 w = S.b) → (S.X w = S.a ∨ S.X w = S.b) := by
  intro t ht htR
  induction t with
  | zero => intro w hw; exact hw
  | succ t ih =>
    intro w hw
    rcases opts_early S (rv_step S hl (k := t) (by omega)) (by omega) w hw with h | h
    · exact ih (by omega) (by omega) w h
    · exact h

private lemma run_mid {P : BlockPartition G q} (S : Setup P) {τ : ℕ} {l : List (State W)}
    (hl : l ∈ S.chain.runs 0 τ S.init) (hD : S.tD < τ) :
    ∃ v ∈ S.goodVectors (S.at' l S.tD).1, ∀ t, S.tD + 1 ≤ t → t ≤ τ → t ≤ S.tR →
      (S.at' l t).2 = List.ofFn v ∧ ∀ w ∉ S.hset, (S.at' l t).1 w = (S.at' l S.tD).1 w := by
  obtain ⟨h1, v, hv, h2⟩ := opts_donor S (rv_step S hl hD)
  refine ⟨v, hv, fun t ht1 ht2 ht3 => ?_⟩
  induction t, ht1 using Nat.le_induction with
  | base => exact ⟨h2, fun w _ => by rw [h1]⟩
  | succ t ht ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega) (by omega)
    obtain ⟨e1, e2⟩ := opts_mid S (rv_step S hl (k := t) (by omega)) (by omega) (by omega)
    exact ⟨e1.trans ih1, fun w hw => (e2 w hw).trans (ih2 w hw)⟩

private lemma run_late {P : BlockPartition G q} (S : Setup P) (hS : S.Valid) {τ : ℕ}
    {l : List (State W)} (hl : l ∈ S.chain.runs 0 τ S.init) :
    ∀ t, S.tR ≤ t → t ≤ τ → (S.at' l t).2 = (S.at' l S.tR).2 ∧ ∀ w,
      (S.at' l t).1 w = (S.at' l S.tR).1 w ∨ ∃ i : Fin S.m', i.val < t - S.tR ∧ w ∈ S.DY i ∧
        (S.at' l t).1 w = Donor.donorSwap S.a S.b (Setup.pairOf (S.at' l S.tR).2 i)
          ((S.at' l S.tR).1 w) := by
  intro t ht1 ht2
  induction t, ht1 using Nat.le_induction with
  | base => exact ⟨rfl, fun w => Or.inl rfl⟩
  | succ t ht ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    obtain ⟨e1, e2⟩ := opts_late S (rv_step S hl (k := t) (by omega)) ht
    refine ⟨e1.trans ih1, fun w => ?_⟩
    rcases e2 with e2 | ⟨h, e2⟩
    · rw [e2]
      rcases ih2 w with h' | ⟨i, hi, hw, h'⟩
      · exact Or.inl h'
      · exact Or.inr ⟨i, by omega, hw, h'⟩
    · rw [e2]
      by_cases hw : w ∈ S.DY ⟨t - S.tR, h⟩
      · right
        refine ⟨⟨t - S.tR, h⟩, by simp only; omega, hw, ?_⟩
        simp only [Setup.replace, if_pos hw, ih1]
        rcases ih2 w with h' | ⟨i, hi, hwi, h'⟩
        · rw [h']
        · exfalso
          have hne : i ≠ ⟨t - S.tR, h⟩ := fun e => by
            have := congrArg Fin.val e
            simp only at this
            omega
          exact disjoint_left.mp (DY_disj hS hne) hwi hw
      · simp only [Setup.replace, if_neg hw]
        rcases ih2 w with h' | ⟨i, hi, hwi, h'⟩
        · exact Or.inl h'
        · exact Or.inr ⟨i, by omega, hwi, h'⟩

omit [Fintype W] [LinearOrder W] in
private lemma donorSwap_user {q a b : ℕ} {e : ℕ × ℕ} (he : e ∈ Donor.donorPairs q a b)
    {c : ℕ} (h : Donor.donorSwap a b e c = a ∨ Donor.donorSwap a b e c = b) :
    c = e.1 ∨ c = e.2 := by
  simp only [Donor.donorPairs, mem_filter, mem_product, mem_sdiff, mem_range, mem_insert,
    mem_singleton] at he
  unfold Donor.donorSwap at h
  simp only [Equiv.swap_apply_def] at h
  split_ifs at h <;> omega

private lemma vis_pairFlip (a b : ℕ) (T : Finset W) (x : W → ℕ) :
    vis a b (pairFlip a b T x) = vis a b x := by
  ext w
  simp only [vis, mem_filter, mem_univ, true_and]
  by_cases h : w ∈ T
  · rw [pairFlip_of_mem h, Equiv.swap_apply_eq_iff, Equiv.swap_apply_eq_iff,
      Equiv.swap_apply_left, Equiv.swap_apply_right, or_comm]
  · rw [pairFlip_of_not_mem h]

private lemma opts_frame {P : BlockPartition G q} (S : Setup P) {k : ℕ} {st t : State W}
    (ht : t ∈ S.opts k st) {v : W} (hb : v ∉ S.bList) (hs : v ∉ S.sList)
    (hY : ∀ i, v ∉ S.Y i) (hH : v ∉ S.hset) : t.1 v = st.1 v := by
  unfold Setup.opts at ht
  split_ifs at ht with h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  · obtain ⟨c, -, rfl⟩ := mem_image.mp ht
    exact Function.update_of_ne (fun e => hb (by rw [e]; exact List.getElem_mem h₁)) _ _
  · obtain ⟨c, -, rfl⟩ := mem_image.mp ht
    exact Function.update_of_ne (fun e => hs (by rw [e]; exact List.getElem_mem h₂)) _ _
  · obtain ⟨y, hy, rfl⟩ := mem_image.mp ht
    exact (mem_filter.mp hy).2.1 v (hY _)
  · rw [mem_singleton.mp ht]
  · obtain ⟨w, -, rfl⟩ := mem_image.mp ht
    rfl
  · obtain ⟨c, -, rfl⟩ := mem_image.mp ht
    refine Function.update_of_ne (fun e => hH ?_) _ _
    rw [e]
    exact (mem_filter.mp ((S.pending st.1 st.2).min'_mem ‹_›)).1
  · rw [mem_singleton.mp ht]
  · rw [mem_singleton.mp ht]
    show (if v ∈ S.Y (S.don _) then _ else _) = _
    rw [if_neg (hY _)]
  · rw [mem_singleton.mp ht]

private lemma rv_frame {P : BlockPartition G q} (S : Setup P) {τ : ℕ} {l : List (State W)}
    (hl : l ∈ S.chain.runs 0 τ S.init) {v : W} (hb : v ∉ S.bList) (hs : v ∉ S.sList)
    (hY : ∀ i, v ∉ S.Y i) (hH : v ∉ S.hset) : ∀ t ≤ τ, (S.at' l t).1 v = S.X v := by
  intro t ht
  induction t with
  | zero => rfl
  | succ t ih => rw [opts_frame S (rv_step S hl (by omega)) hb hs hY hH, ih (by omega)]

private lemma not_mem_RU (hj : j ∈ E.core) {v : W} (hvU : E.blk v ∉ E.U X j) :
    v ∉ E.RU X j := by
  intro h
  obtain ⟨β, hβ, hvβ⟩ := mem_biUnion.mp h
  have hβc := E.found_core X hj β (List.mem_toFinset.mp hβ)
  rw [← E.blk_eq hβc (mem_filter.mp hvβ).1] at hβ
  exact hvU hβ

/-- The core blocks outside `U` agree with `X` at every visit. -/
theorem visit_outside (hX : X ∈ Ω G (unifList q)) (ha : E.a < q) (hb : E.b < q)
    (hT : TreeHyp E j X T) {τ : ℕ} {y : W → ℕ} (hy : IsVisit (Sx) τ y)
    {v : W} (hv : v ∈ E.core) (hvU : E.blk v ∉ E.U X j) : y v = X v := by
  have hj : j ∈ E.core := hT.core hT.mark
  have hvRU := not_mem_RU hj hvU
  have hvH : v ∉ E.H := by simpa [Explorer.core] using hv
  have hvH0 : v ∉ E.H0 X j K.af := fun h => hvH (mem_filter.mp (mem_filter.mp h).1).1
  have hvb : v ∉ (Sx).bList := by
    rw [← List.mem_toFinset, setupOf_b]
    intro h
    rcases mem_union.mp (hT.boundary_sub (af := K.af) h) with h | h
    exacts [hvRU h, hvH0 h]
  have hvs : v ∉ (Sx).sList := by
    rw [← List.mem_toFinset, setupOf_s]
    intro h
    rcases mem_union.mp (mem_inter.mp (mem_sdiff.mp h).1).1 with h | h
    exacts [hvRU h, hvH0 h]
  have hvY : ∀ i, v ∉ (Sx).Y i := by
    intro i h
    rw [setupOf_Y E K.af j X T forbid i] at h
    apply hvU
    have hbk := E.blk_eq (β := Sum.inl (discIdx E X j i)) (by simp [Explorer.coreBlocks])
      (mem_union_left _ h)
    rw [hbk]
    exact (mem_filter.mp ((disc E X j).orderEmbOfFin_mem rfl i)).2
  have hvh : v ∉ (Sx).hset := fun h => hvH (mem_sdiff.mp h).1
  obtain ⟨l, hl, hy⟩ := hy
  have hframe := rv_frame (Sx) hl hvb hvs hvY hvh τ le_rfl
  rcases hy with hy | ⟨-, hy⟩
  · rw [← hy]; exact hframe
  · rw [← hy]
    unfold Setup.secondAt
    rw [pairFlip_of_not_mem]
    · exact hframe
    · intro h
      exact hvRU (hT.sub_RU (mem_filter.mp h).1)

/-- At most `W + 2m ≤ 3W` visible users inside the discovered blocks. -/
theorem visit_users (hK : Choice E K) (hg : Good E K j L X) (ha : E.a < q) (hb : E.b < q)
    (hT : TreeHyp E j X T) (hη : E.F.η ≤ 1 / 100000) (hq : 10000 ≤ q)
    {τ : ℕ} {y : W → ℕ} (hy : IsVisit (Sx) τ y) :
    (vis E.a E.b y ∩ (E.U X j).biUnion E.bset).card ≤ 3 * E.Wc X j := by
  have hj : j ∈ E.core := hT.core hT.mark
  have hjX : E.IsUser X j := hT.user _ hT.mark
  have hS : (Sx).Valid := setupOf_valid forbid hg.proper ha hb hT
  obtain ⟨hm', hm⟩ := RouteExplore.m_le (af := K.af) (T := T) (forbid := forbid) hj hjX
  obtain ⟨l, hl, hy⟩ := hy
  have hvis : vis E.a E.b y = vis E.a E.b ((Sx).at' l τ).1 := by
    rcases hy with hy | ⟨-, hy⟩
    · rw [hy]
    · rw [← hy]
      exact vis_pairFlip _ _ _ _
  have hRU : ∀ w ∈ (E.U X j).biUnion E.bset, E.IsUser X w → w ∈ E.RU X j := by
    intro w hw hwX
    obtain ⟨β, hβ, hwβ⟩ := mem_biUnion.mp hw
    exact mem_biUnion.mpr ⟨β, hβ, mem_filter.mpr ⟨hwβ, hwX⟩⟩
  have hW : (E.RU X j).card = E.Wc X j := rfl
  rw [hvis]
  by_cases hτ : τ ≤ (Sx).tR
  · have hsub : vis E.a E.b ((Sx).at' l τ).1 ∩ (E.U X j).biUnion E.bset ⊆ E.RU X j := by
      intro w hw
      obtain ⟨hw1, hw2⟩ := mem_inter.mp hw
      exact hRU w hw2 (run_early (Sx) hl τ le_rfl hτ w (mem_filter.mp hw1).2)
    have := card_le_card hsub
    omega
  · push Not at hτ
    have hDR : (Sx).tD < (Sx).tR := by
      show (Sx).tD < (Sx).tD + 1 + (Sx).hset.card
      omega
    obtain ⟨v, hv, hmid⟩ := run_mid (Sx) hl (by omega)
    obtain ⟨hR2, hR1⟩ := hmid (Sx).tR (by omega) hτ.le le_rfl
    obtain ⟨-, hlate⟩ := run_late (Sx) hS hl τ hτ.le le_rfl
    set z := ((Sx).at' l (Sx).tD).1 with hz
    have hv' := hv
    unfold Setup.goodVectors at hv'
    have hv'' : ∀ i, v i ∈ Donor.goodPairs G q E.a E.b ((Sx).DY i) z ((Sx).guarded z i)
        ((Sx).hUsers z) ((Sx).tcap i) := by
      classical
      exact Fintype.mem_piFinset.mp (mem_filter.mp hv').1
    have hgood : ∀ i, v i ∈ Donor.donorPairs q E.a E.b ∧ Donor.Test1 ((Sx).DY i) z (v i) := by
      intro i
      have h := mem_filter.mp (hv'' i)
      exact ⟨h.1, h.2.1⟩
    set Dset := univ.biUnion fun i : Fin (Sx).m' =>
      ((Sx).DY i).filter (fun w => z w = (v i).1 ∨ z w = (v i).2) with hDset
    have hsub : vis E.a E.b ((Sx).at' l τ).1 ∩ (E.U X j).biUnion E.bset ⊆ E.RU X j ∪ Dset := by
      intro w hw
      obtain ⟨hw1, hw2⟩ := mem_inter.mp hw
      have hu := (mem_filter.mp hw1).2
      rcases hlate w with h | ⟨i, -, hwi, h⟩
      · rw [h] at hu
        exact mem_union_left _ (hRU w hw2 (run_early (Sx) hl _ hτ.le le_rfl w hu))
      · rw [h, hR2] at hu
        have hpair : Setup.pairOf (List.ofFn v) i = v i := by simp [Setup.pairOf]
        have hoff : w ∉ (Sx).hset := fun hh =>
          disjoint_left.mp (hS.island_off ((Sx).don i)) hwi (mem_union_right _ hh)
        rw [hpair, hR1 w hoff] at hu
        refine mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨hwi, ?_⟩⟩)
        exact donorSwap_user (hgood i).1 hu
    have hDcard : Dset.card ≤ 2 * (Sx).m' := by
      refine card_biUnion_le.trans ?_
      calc ∑ i : Fin (Sx).m', (((Sx).DY i).filter
              (fun w => z w = (v i).1 ∨ z w = (v i).2)).card
          ≤ ∑ _i : Fin (Sx).m', 2 := by
            refine sum_le_sum fun i _ => ?_
            rw [filter_or]
            refine (card_union_le _ _).trans ?_
            have := (hgood i).2
            unfold Donor.Test1 at this
            omega
        _ = 2 * (Sx).m' := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
    have h1 := card_le_card hsub
    have h2 := card_union_le (E.RU X j) Dset
    omega

/-- The new positions of distinct events are disjoint. -/
theorem newPos_disjoint (r : Record E.F.N W) {k k' : ℕ} (h : k ≠ k') :
    Disjoint (newPos E r k) (newPos E r k') := by
  have key : ∀ {a b : ℕ}, a < b → Disjoint (newPos E r a) (newPos E r b) := by
    intro a b hab
    rw [Finset.disjoint_left]
    intro v hva hvb
    unfold newPos at hva hvb
    rw [mem_sdiff] at hva hvb
    exact hvb.2 (mem_biUnion.mpr ⟨a, mem_range.mpr hab, hva.1⟩)
  rcases lt_or_gt_of_ne h with hlt | hlt
  · exact key hlt
  · exact (key hlt).symm

/-- Inside a block the new positions of the complete record lie in `V_β^*`, and
together they are the tested positions. -/
theorem newPos_Vstar (hj : j ∈ E.core) (k : ℕ) (β : Fin E.F.N ⊕ W) :
    newPos E (E.fullRecord X j) k ∩ E.bset β ⊆ E.Vstar X j β ∧
      newPos E (E.fullRecord X j) k ⊆ E.tested X j := by
  have h2 : newPos E (E.fullRecord X j) k ⊆ E.tested X j := by
    intro v hv
    have hv1 : v ∈ E.testedRec (E.fullRecord X j) k := (mem_sdiff.mp hv).1
    rw [E.tested_eq_rec X j, mem_filter]
    refine ⟨mem_univ _, k, ?_, hv1⟩
    by_contra hk
    rw [not_lt] at hk
    have h0 : E.testedRec (E.fullRecord X j) k = ∅ := by
      unfold Explorer.testedRec Record.eventAt
      simp only [Explorer.fullRecord]
      rw [List.getElem?_eq_none hk]
    rw [h0] at hv1
    simp at hv1
  refine ⟨fun v hv => ?_, h2⟩
  rw [mem_inter] at hv
  exact mem_inter.mpr ⟨h2 hv.1, hv.2⟩

/-- A block with a visible user among the new positions of a stage lies in `U`
(otherwise the user is an original hit of a successful stage). -/
theorem visible_block_mem (hX : X ∈ Ω G (unifList q)) (ha : E.a < q) (hb : E.b < q)
    (hT : TreeHyp E j X T) {τ : ℕ} {y : W → ℕ} (hy : IsVisit (Sx) τ y)
    {k : ℕ} {β : Fin E.F.N ⊕ W} (hβ : β ∈ E.coreBlocks)
    (hvis : (newPos E (E.fullRecord X j) k ∩ E.bset β ∩ vis E.a E.b y).Nonempty) :
    β ∈ E.U X j := by
  by_contra hβU
  have hj : j ∈ E.core := hT.core hT.mark
  obtain ⟨v, hv⟩ := hvis
  rw [mem_inter, mem_inter] at hv
  obtain ⟨⟨hvN, hvβ⟩, hvy⟩ := hv
  have hvc : v ∈ E.core := E.bset_core hβ hvβ
  have hblk : E.blk v = β := E.blk_eq hβ hvβ
  have hyv := visit_outside hX ha hb hT hy hvc (by rw [hblk]; exact hβU)
  have hstar : v ∈ E.Vstar X j β := (newPos_Vstar hj k β).1 (mem_inter.mpr ⟨hvN, hvβ⟩)
  apply E.Vstar_exterior X j hβ hβU hstar
  have := (mem_filter.mp hvy).2
  rw [hyv] at this
  exact this

private lemma sum_card_le_vis {E : Explorer G q} {X : W → ℕ} {j : W} (hj : j ∈ E.core)
    (y : W → ℕ) (f : Fin E.F.N ⊕ W → Finset W)
    (hf : ∀ β ∈ E.U X j, f β ⊆ vis E.a E.b y ∩ E.bset β) :
    ∑ β ∈ E.U X j, (f β).card ≤ (vis E.a E.b y ∩ (E.U X j).biUnion E.bset).card := by
  have hc := E.found_core X hj
  rw [← card_biUnion]
  · apply card_le_card
    intro w hw
    obtain ⟨β, hβ, hwβ⟩ := mem_biUnion.mp hw
    have h := hf β hβ hwβ
    exact mem_inter.mpr ⟨(mem_inter.mp h).1, mem_biUnion.mpr ⟨β, hβ, (mem_inter.mp h).2⟩⟩
  · intro β hβ β' hβ' hne
    exact (E.bset_disjoint (hc β (List.mem_toFinset.mp hβ)) (hc β' (List.mem_toFinset.mp hβ'))
      hne).mono (fun w hw => (mem_inter.mp (hf β hβ hw)).2)
        (fun w hw => (mem_inter.mp (hf β' hβ' hw)).2)

private lemma A_biUnion (E : Explorer G q) (β : Fin E.F.N ⊕ W) (s : Finset ℕ)
    (f : ℕ → Finset W) (hf : (s : Set ℕ).PairwiseDisjoint f) (x : W → ℕ) :
    E.A β (s.biUnion f) x = ∑ k ∈ s, E.A β (f k) x := by
  unfold Explorer.A Endpoint.Explore.shadow
  simp only [sum_biUnion hf]
  exact sum_comm

private lemma A_le_users (E : Explorer G q) (β : Fin E.F.N ⊕ W) (V : Finset W) (x : W → ℕ) :
    E.A β V x ≤ (((E.isl β).filter (E.IsUser x)).card : ℝ) := by
  unfold Explorer.A
  rw [card_eq_sum_ones, Nat.cast_sum]
  refine sum_le_sum fun u _ => ?_
  refine (Explorer.coef_le (G := G) (E.isl β) V u).trans ?_
  rw [Nat.cast_one]
  exact div_le_one_of_le₀ (by linarith) (by positivity)

private lemma isl_sub_bset (E : Explorer G q) (β : Fin E.F.N ⊕ W) : E.isl β ⊆ E.bset β := by
  cases β with
  | inl i => exact subset_union_left
  | inr v => exact empty_subset _

private lemma C7_nonneg (E : Explorer G q) {af : ℝ} (haf : 0 < af) : 0 ≤ C7 E af := by
  unfold C7
  have h := releaseC_pos.{u}
  have h1 : 0 ≤ 8 / af := by positivity
  have h2 : 0 ≤ 256 * (1 + releaseC.{u}) * Real.exp (2 * releaseC.{u} + 1) := by positivity
  simp only [zero_mul, add_zero]
  linarith

/-- The potential of the complete record of a good source at a visit is at most `B`. -/
theorem pot_le (hK : Choice E K) (hg : Good E K j L X) (ha : E.a < q) (hb : E.b < q)
    (hT : TreeHyp E j X T) (hη : E.F.η ≤ 1 / 100000) (hq : 10000 ≤ q)
    {τ : ℕ} {y : W → ℕ} (hy : IsVisit (Sx) τ y) :
    pot E y K.af (E.fullRecord X j) (E.pattern X j).length ≤ Bpot E K L := by
  have hj : j ∈ E.core := hT.core hT.mark
  have hjX : E.IsUser X j := hT.user _ hT.mark
  set r := E.fullRecord X j with hr
  set n := (E.pattern X j).length with hn
  have hWL : (E.Wc X j : ℝ) ≤ L := by exact_mod_cast hg.W_le
  have hvisU := visit_users hK hg ha hb hT hη hq hy
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hC7 : 0 ≤ C7 E K.af := C7_nonneg E hK.af
  have hdisj : ∀ (β : Fin E.F.N ⊕ W), ((range n : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun k => newPos E r k ∩ E.bset β) := by
    intro β k _ k' _ hkk'
    exact (newPos_disjoint r hkk').mono inter_subset_left inter_subset_left
  -- the visible blocks
  have hA : ∑ k ∈ range n, visCount E y r k ≤ 3 * E.Wc X j := by
    have h1 : ∀ k ∈ range n, visCount E y r k ≤
        ∑ β ∈ E.U X j, (newPos E r k ∩ E.bset β ∩ vis E.a E.b y).card := by
      intro k _
      unfold visCount
      rw [card_eq_sum_ones]
      refine (sum_le_sum fun β hβ => (mem_filter.mp hβ).2.card_pos).trans ?_
      exact sum_le_sum_of_subset_of_nonneg (fun β hβ =>
          visible_block_mem hg.proper ha hb hT hy (mem_filter.mp hβ).1 (mem_filter.mp hβ).2)
        (fun _ _ _ => Nat.zero_le _)
    refine (sum_le_sum h1).trans ?_
    rw [sum_comm]
    refine le_trans ?_ (le_trans (sum_card_le_vis hj y (fun β => (range n).biUnion
      fun k => newPos E r k ∩ E.bset β ∩ vis E.a E.b y) ?_) hvisU)
    · refine sum_le_sum fun β _ => ?_
      rw [card_biUnion]
      intro k _ k' _ hkk'
      exact (newPos_disjoint r hkk').mono (inter_subset_left.trans inter_subset_left)
        (inter_subset_left.trans inter_subset_left)
    · intro β _ w hw
      obtain ⟨k, _, hw⟩ := mem_biUnion.mp hw
      rw [mem_inter] at hw
      exact mem_inter.mpr ⟨hw.2, (mem_inter.mp hw.1).2⟩
  -- the positions
  have hB : ∑ k ∈ range n, ∑ β ∈ E.coreBlocks, (newPos E r k ∩ E.bset β).card ≤
      3 * q * E.Wc X j := by
    have h1 : ∀ k, ∑ β ∈ E.coreBlocks, (newPos E r k ∩ E.bset β).card ≤
        (newPos E r k).card := by
      intro k
      rw [← card_biUnion]
      · exact card_le_card (biUnion_subset.mpr fun β _ => inter_subset_left)
      · intro β hβ β' hβ' hne
        exact (E.bset_disjoint hβ hβ' hne).mono inter_subset_right inter_subset_right
    refine (sum_le_sum fun k _ => h1 k).trans ?_
    rw [← card_biUnion]
    · refine (card_le_card ?_).trans (E.tested_three X hj hjX hK.lam_le_ξ)
      exact biUnion_subset.mpr fun k _ => (newPos_Vstar hj k (Sum.inr j)).2
    · intro k _ k' _ hkk'
      exact newPos_disjoint r hkk'
  have hB' : ∑ k ∈ range n, ∑ β ∈ E.coreBlocks, ((newPos E r k ∩ E.bset β).card : ℝ) / q ≤
      3 * E.Wc X j := by
    simp only [← sum_div]
    rw [div_le_iff₀ hq0]
    have : ((∑ k ∈ range n, ∑ β ∈ E.coreBlocks, (newPos E r k ∩ E.bset β).card : ℕ) : ℝ) ≤
        ((3 * q * E.Wc X j : ℕ) : ℝ) := by exact_mod_cast hB
    push_cast at this
    linarith
  -- the shadow
  have hC : ∑ k ∈ range n, ∑ β ∈ E.coreBlocks, E.A β (newPos E r k ∩ E.bset β) y ≤
      3 * E.Wc X j + E.Ψ X j := by
    rw [sum_comm]
    have h1 : ∀ β, ∑ k ∈ range n, E.A β (newPos E r k ∩ E.bset β) y =
        E.A β ((range n).biUnion fun k => newPos E r k ∩ E.bset β) y :=
      fun β => (A_biUnion E β _ _ (hdisj β) y).symm
    simp only [h1]
    have hVs : ∀ β, ((range n).biUnion fun k => newPos E r k ∩ E.bset β) ⊆ E.Vstar X j β :=
      fun β => biUnion_subset.mpr fun k _ => (newPos_Vstar hj k β).1
    rw [← sum_filter_add_sum_filter_not E.coreBlocks (· ∈ E.U X j)]
    refine add_le_add ?_ ?_
    · calc ∑ β ∈ E.coreBlocks.filter (· ∈ E.U X j),
            E.A β ((range n).biUnion fun k => newPos E r k ∩ E.bset β) y
          ≤ ∑ β ∈ E.U X j, (((E.isl β).filter (E.IsUser y)).card : ℝ) := by
            refine (sum_le_sum fun β _ => A_le_users E β _ y).trans ?_
            exact sum_le_sum_of_subset_of_nonneg (fun β hβ => (mem_filter.mp hβ).2)
              (fun _ _ _ => Nat.cast_nonneg _)
        _ ≤ 3 * E.Wc X j := by
            rw [← Nat.cast_sum]
            have := (sum_card_le_vis hj y (fun β => (E.isl β).filter (E.IsUser y)) ?_).trans
              hvisU
            · exact_mod_cast this
            · intro β _ w hw
              obtain ⟨hw1, hw2⟩ := mem_filter.mp hw
              exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hw2⟩, isl_sub_bset E β hw1⟩
    · unfold Explorer.Ψ
      rw [sdiff_eq_filter]
      refine sum_le_sum fun β hβ => ?_
      obtain ⟨hβc, hβU⟩ := mem_filter.mp hβ
      refine (E.A_mono β (hVs β) y).trans (le_of_eq ?_)
      apply E.A_congr
      intro v hv
      have hvb := isl_sub_bset E β hv
      exact visit_outside hg.proper ha hb hT hy (E.bset_core hβc hvb)
        (by rw [E.blk_eq hβc hvb]; exact hβU)
  have e1 : pot E y K.af r n = (∑ k ∈ range n, (visCount E y r k : ℝ)) +
      C7 E K.af * ∑ k ∈ range n, ∑ β ∈ E.coreBlocks,
        (((newPos E r k ∩ E.bset β).card : ℝ) / q + E.A β (newPos E r k ∩ E.bset β) y) := by
    unfold pot stageH
    rw [sum_add_distrib, ← mul_sum]
  have e2 : ∑ k ∈ range n, ∑ β ∈ E.coreBlocks,
        (((newPos E r k ∩ E.bset β).card : ℝ) / q + E.A β (newPos E r k ∩ E.bset β) y) =
      ∑ k ∈ range n, ∑ β ∈ E.coreBlocks, ((newPos E r k ∩ E.bset β).card : ℝ) / q +
      ∑ k ∈ range n, ∑ β ∈ E.coreBlocks, E.A β (newPos E r k ∩ E.bset β) y := by
    simp only [sum_add_distrib]
  rw [e1, e2]
  have hA' : (∑ k ∈ range n, (visCount E y r k : ℝ)) ≤ 3 * L := by
    have : ((∑ k ∈ range n, visCount E y r k : ℕ) : ℝ) ≤ ((3 * E.Wc X j : ℕ) : ℝ) := by
      exact_mod_cast hA
    push_cast at this
    linarith
  have hΨ := hg.Ψ_le
  have hsum : ∑ k ∈ range n, ∑ β ∈ E.coreBlocks, ((newPos E r k ∩ E.bset β).card : ℝ) / q +
      ∑ k ∈ range n, ∑ β ∈ E.coreBlocks, E.A β (newPos E r k ∩ E.bset β) y ≤
      (6 + K.C3) * L := by
    nlinarith
  have := mul_le_mul_of_nonneg_left hsum hC7
  unfold Bpot
  nlinarith

end Endpoint.External.RouteVisits
