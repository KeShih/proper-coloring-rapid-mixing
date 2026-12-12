import Endpoint.KeyData

/-! # The contribution of an island to the weight of a visit

A discovered island is touched at most twice. The compression fixes its
visible rows and the replacement changes which two colours mark these rows.
The latter colours are disjoint from the pair flipped on the second path.
-/

open Finset ColoringFiveQuarters Endpoint.External.Route Endpoint.External.RouteModel
  Endpoint.External.Compression Endpoint.External.Discovery Endpoint.External.Fine
  Endpoint.External.RouteChain Endpoint.External.RouteExplore

noncomputable section
namespace Endpoint.External.RouteVisits

universe u

variable {W : Type u} [Fintype W] [LinearOrder W] {G : SimpleGraph W} [DecidableRel G.Adj]
  {q : ℕ} {P : BlockPartition G q} (S : Setup P)

private lemma kfi_step {τ : ℕ} {l : List (State W)} (hl : l ∈ S.chain.runs 0 τ S.init)
    {k : ℕ} (hk : k < τ) : S.at' l (k + 1) ∈ S.opts k (S.at' l k) := by
  have h := S.chain.step_mem hl hk
  rw [Nat.zero_add] at h
  exact h

private lemma kfi_disj (hS : S.Valid) {i j : Fin S.m} (hij : i ≠ j) :
    Disjoint (S.Y i) (S.Y j) := P.disjoint _ _ fun h => hij (hS.isl_inj h)

set_option maxHeartbeats 1000000 in
private lemma kfi_same (hS : S.Valid) {k : ℕ} {st t : State W} (ht : t ∈ S.opts k st)
    (i : Fin S.m) (hc : 127 < (S.zA i).card + (S.zB i).card → S.tC + i.val ≠ k)
    (hr : ∀ d : Fin S.m', S.don d = i → S.tR + d.val ≠ k) :
    ∀ w ∈ S.Y i, t.1 w = st.1 w := by
  intro w hw
  have hoff := disjoint_left.mp (hS.island_off i) hw
  have e1 : S.tC = S.bList.length + S.sList.length := rfl
  have e2 : S.tD = S.tC + S.m := rfl
  unfold Setup.opts at ht
  split_ifs at ht with h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  · obtain ⟨c, -, rfl⟩ := mem_image.mp ht
    refine Function.update_of_ne (fun h => hoff ?_) _ _
    rw [h]
    exact mem_union_left _ (mem_union_left _ (List.mem_toFinset.mpr (List.getElem_mem h₁)))
  · obtain ⟨c, -, rfl⟩ := mem_image.mp ht
    refine Function.update_of_ne (fun h => hoff ?_) _ _
    rw [h]
    exact mem_union_left _ (mem_union_right _ (List.mem_toFinset.mpr (List.getElem_mem h₂)))
  · obtain ⟨z, hz, rfl⟩ := mem_image.mp ht
    refine (mem_filter.mp hz).2.1 w (disjoint_left.mp (kfi_disj S hS ?_) hw)
    intro h
    subst i
    apply hc h₄
    simp only
    omega
  · rw [mem_singleton.mp ht]
  · obtain ⟨v, -, rfl⟩ := mem_image.mp ht
    rfl
  · obtain ⟨c, -, rfl⟩ := mem_image.mp ht
    refine Function.update_of_ne (fun h => hoff ?_) _ _
    rw [h]
    exact mem_union_right _ (mem_filter.mp ((S.pending st.1 st.2).min'_mem ‹_›)).1
  · rw [mem_singleton.mp ht]
  · rw [mem_singleton.mp ht]
    have hi : S.tD + 1 + S.hset.card = S.tR := rfl
    have hn : i ≠ S.don ⟨k - S.tR, h₈⟩ := by
      intro h
      apply hr _ h.symm
      simp only
      omega
    exact if_neg (disjoint_left.mp (kfi_disj S hS hn) hw)
  · rw [mem_singleton.mp ht]

private lemma kfi_comp {i : Fin S.m} {st t : State W}
    (ht : t ∈ S.opts (S.tC + i.val) st)
    (h : 127 < (S.zA i).card + (S.zB i).card) :
    rows (retained G (S.Y i) (S.zA i, S.zB i)) = vis S.a S.b t.1 ∩ S.Y i := by
  have e1 : S.tC = S.bList.length + S.sList.length := rfl
  have h₁ : ¬S.tC + i.val < S.bList.length := by omega
  have h₂ : ¬S.tC + i.val - S.bList.length < S.sList.length := by omega
  unfold Setup.opts at ht
  rw [dif_neg h₁, dif_neg h₂] at ht
  simp only [Nat.add_sub_cancel_left, i.isLt, dif_pos, Fin.eta, if_pos h] at ht
  obtain ⟨z, hz, rfl⟩ := mem_image.mp ht
  obtain ⟨-, ha, hb⟩ := (mem_filter.mp hz).2
  change S.RA i ∪ S.RB i = vis S.a S.b z ∩ S.Y i
  rw [← ha, ← hb]
  ext w
  simp only [mem_union, mem_filter, mem_inter, vis, mem_univ]
  tauto

private lemma kfi_plain (hS : S.Valid) {τ : ℕ} {l : List (State W)}
    (hl : l ∈ S.chain.runs 0 τ S.init) (i : Fin S.m)
    {t : ℕ} (ht : t ≤ τ) (hno : ∀ d : Fin S.m', S.don d = i → t ≤ S.tR + d.val) :
    (if 127 < (S.zA i).card + (S.zB i).card ∧ S.tC + i.val < t then
      rows (retained G (S.Y i) (S.zA i, S.zB i)) else rows (S.zA i, S.zB i)) =
      vis S.a S.b (S.at' l t).1 ∩ S.Y i := by
  induction t with
  | zero =>
    simp only [Nat.not_lt_zero, and_false, if_false]
    change S.zA i ∪ S.zB i = vis S.a S.b S.X ∩ S.Y i
    ext w
    simp only [Setup.zA, Setup.zB, mem_union, mem_filter, vis, mem_inter, mem_univ]
    tauto
  | succ k ih =>
    have hs := kfi_step S hl (k := k) (by omega)
    by_cases h : 127 < (S.zA i).card + (S.zB i).card ∧ S.tC + i.val = k
    · obtain ⟨hc, rfl⟩ := h
      rw [if_pos ⟨hc, by omega⟩]
      exact kfi_comp S hs hc
    have he := kfi_same S hS hs i (fun hc e => h ⟨hc, e⟩)
      (fun d e => by have := hno d e; omega)
    have heq : (127 < (S.zA i).card + (S.zB i).card ∧ S.tC + i.val < k + 1) ↔
        (127 < (S.zA i).card + (S.zB i).card ∧ S.tC + i.val < k) := by omega
    rw [if_congr heq rfl rfl, ih (by omega) (fun d e => by have := hno d e; omega)]
    ext w
    by_cases hw : w ∈ S.Y i
    · simp [vis, he w hw, hw]
    · simp [hw]

private lemma kfi_snd {k : ℕ} {st t : State W} (ht : t ∈ S.opts k st) (hk : k ≠ S.tD) :
    t.2 = st.2 := by
  unfold Setup.opts at ht
  split_ifs at ht <;> simp only [mem_image, mem_singleton] at ht
  all_goals (obtain ⟨_, _, rfl⟩ := ht; rfl)

private lemma kfi_donor {τ : ℕ} {l : List (State W)} (hl : l ∈ S.chain.runs 0 τ S.init)
    (ht : S.tD < τ) (d : Fin S.m') :
    Setup.pairOf (S.at' l τ).2 d ∈ Donor.donorPairs q S.a S.b := by
  have hs := kfi_step S hl ht
  have e1 : S.tC = S.bList.length + S.sList.length := rfl
  have e2 : S.tD = S.tC + S.m := rfl
  have h₁ : ¬S.tD < S.bList.length := by omega
  have h₂ : ¬S.tD - S.bList.length < S.sList.length := by omega
  have h₃ : ¬S.tD - S.tC < S.m := by omega
  unfold Setup.opts at hs
  rw [dif_neg h₁, dif_neg h₂, dif_neg h₃, if_pos rfl] at hs
  obtain ⟨v, hv, he⟩ := mem_image.mp hs
  have h2 : ∀ t, S.tD + 1 ≤ t → t ≤ τ → (S.at' l t).2 = List.ofFn v := by
    intro t h
    induction t, h using Nat.le_induction with
    | base => intro _; rw [← he]
    | succ t h ih =>
      intro ht'
      rw [kfi_snd S (kfi_step S hl (k := t) (by omega)) (by omega), ih (by omega)]
  rw [h2 τ ht le_rfl]
  simp only [Setup.pairOf, List.getD_eq_getElem?_getD, List.getElem?_ofFn, d.isLt, dif_pos,
    Fin.eta, Option.getD_some]
  classical
  exact (mem_filter.mp (Fintype.mem_piFinset.mp (mem_filter.mp hv).1 d)).1

private lemma kfi_swap {d : Fin S.m'} {st t : State W}
    (ht : t ∈ S.opts (S.tR + d.val) st) :
    t.1 = S.replace d st.1 st.2 := by
  have e1 : S.tC = S.bList.length + S.sList.length := rfl
  have e2 : S.tD = S.tC + S.m := rfl
  have e3 : S.tR = S.tD + 1 + S.hset.card := rfl
  have h₁ : ¬S.tR + d.val < S.bList.length := by omega
  have h₂ : ¬S.tR + d.val - S.bList.length < S.sList.length := by omega
  have h₃ : ¬S.tR + d.val - S.tC < S.m := by omega
  have h₄ : S.tR + d.val ≠ S.tD := by omega
  have h₅ : ¬S.tR + d.val < S.tR := by omega
  unfold Setup.opts at ht
  rw [dif_neg h₁, dif_neg h₂, dif_neg h₃, if_neg h₄, if_neg h₅] at ht
  simp only [Nat.add_sub_cancel_left, d.isLt, dif_pos, Fin.eta, mem_singleton] at ht
  rw [ht]

private lemma kfi_replaced (hS : S.Valid) {τ : ℕ} {l : List (State W)}
    (hl : l ∈ S.chain.runs 0 τ S.init) (i : Fin S.m) (d : Fin S.m') (hd : S.don d = i)
    (h : S.tR + d.val < τ) :
    (if 127 < (S.zA i).card + (S.zB i).card then
      rows (retained G (S.Y i) (S.zA i, S.zB i)) else rows (S.zA i, S.zB i)) =
      visPair (S.Y i) (Setup.pairOf (S.at' l τ).2 d) (S.at' l τ).1 := by
  have e2 : S.tD = S.tC + S.m := rfl
  have e3 : S.tR = S.tD + 1 + S.hset.card := rfl
  have hb := kfi_plain S hS hl i (t := S.tR + d.val) h.le
    (fun d' e => by rw [hS.don_inj (e.trans hd.symm)])
  have hi : S.tC + i.val < S.tR + d.val := by omega
  simp only [hi, and_true] at hb
  have hv : ∀ k, S.tR + d.val + 1 ≤ k → k ≤ τ →
      (S.at' l k).2 = (S.at' l (S.tR + d.val)).2 ∧
      ∀ w ∈ S.Y i, (S.at' l k).1 w =
        Donor.donorSwap S.a S.b (Setup.pairOf (S.at' l (S.tR + d.val)).2 d)
          ((S.at' l (S.tR + d.val)).1 w) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro _
      have hs := kfi_step S hl h
      refine ⟨kfi_snd S hs (by omega), fun w hw => ?_⟩
      rw [kfi_swap S hs, Setup.replace, Setup.DY, hd, if_pos hw]
    | succ k hk ih =>
      intro hτ
      obtain ⟨hs, hw⟩ := ih (by omega)
      have ht := kfi_step S hl (k := k) (by omega)
      refine ⟨(kfi_snd S ht (by omega)).trans hs, fun w hiw => ?_⟩
      exact (kfi_same S hS ht i (fun _ => by omega)
        (fun d' e => by rw [hS.don_inj (e.trans hd.symm)]; omega) w hiw).trans (hw w hiw)
  obtain ⟨hs, hw⟩ := hv τ h le_rfl
  have hg := kfi_donor S hl (by omega) d
  rw [hs] at hg
  rw [hb, hs]
  ext w
  by_cases hwi : w ∈ S.Y i
  · simp only [vis, visPair, mem_filter, mem_inter, mem_univ, hwi, true_and, and_true, hw w hwi]
    have hne := hS.ne
    simp only [Donor.donorPairs, mem_filter, mem_product, mem_sdiff, mem_range, mem_insert,
      mem_singleton] at hg
    simp only [Donor.donorSwap, Equiv.swap_apply_def]
    split_ifs <;> omega
  · simp [visPair, hwi]

set_option maxHeartbeats 1300000 in
private lemma kfi_read (hS : S.Valid) {τ : ℕ} {l : List (State W)}
    (hl : l ∈ S.chain.runs 0 τ S.init) (i : Fin S.m) (y : W → ℕ)
    (hv : vis S.a S.b y = vis S.a S.b (S.at' l τ).1)
    (hp : ∀ e ∈ Donor.donorPairs q S.a S.b,
      visPair (S.Y i) e y = visPair (S.Y i) e (S.at' l τ).1) :
    islandF G q S.a S.b (S.Y i) (S.zA i, S.zB i) y (islFlag S l τ i) =
      (if 127 < (S.zA i).card + (S.zB i).card ∧ S.tC + i.val < τ
        then omega G (S.Y i) (S.zA i, S.zB i) else 1) *
      (if ∃ d : Fin S.m', S.don d = i ∧ S.tD < τ then cv q else 1) := by
  have e1 : S.tD = S.tC + S.m := rfl
  have e2 : S.tR = S.tD + 1 + S.hset.card := rfl
  unfold islFlag
  by_cases hd : ∃ d : Fin S.m', S.don d = i ∧ S.tD < τ
  · rw [dif_pos hd, if_pos hd]
    have hd' := hd.choose_spec
    have hi : S.tC + i.val < τ := by omega
    simp only [hi, and_true]
    by_cases hr : S.tR + hd.choose.val < τ
    · rw [if_pos hr]
      have hw := kfi_replaced S hS hl i hd.choose hd'.1 hr
      rw [← hp _ (kfi_donor S hl hd'.2 hd.choose)] at hw
      by_cases hc : 127 < (S.zA i).card + (S.zB i).card
      · rw [if_pos hc] at hw
        simp only [if_pos hc, islandF, ksz, hw, and_true]
        rw [mul_comm]
      · rw [if_neg hc] at hw
        simp only [if_neg hc, islandF, ksz, hw, Nat.le_of_not_lt hc, and_self, ↓reduceIte,
          one_mul, mul_one]
    · rw [if_neg hr]
      have hno : ∀ d : Fin S.m', S.don d = i → τ ≤ S.tR + d.val := by
        intro d he
        rw [hS.don_inj (he.trans hd'.1.symm)]
        omega
      have hw := kfi_plain S hS hl i le_rfl hno
      simp only [hi, and_true] at hw
      rw [← hv] at hw
      by_cases hc : 127 < (S.zA i).card + (S.zB i).card
      · rw [if_pos hc] at hw
        simp only [if_pos hc, islandF, ksz, hw, and_true]
        rw [mul_comm]
      · rw [if_neg hc] at hw
        simp only [if_neg hc, islandF, hw, ↓reduceIte, one_mul, mul_one]
  · rw [dif_neg hd, if_neg hd, mul_one]
    have hno : ∀ d : Fin S.m', S.don d = i → τ ≤ S.tR + d.val := by
      intro d he
      by_contra hn
      exact hd ⟨d, he, by omega⟩
    have hw := kfi_plain S hS hl i le_rfl hno
    rw [← hv] at hw
    by_cases hc : 127 < (S.zA i).card + (S.zB i).card ∧ S.tC + i.val < τ
    · rw [if_pos hc] at hw
      simp only [islandF, ksz, hc.1, hc.2, hw, and_self, ↓reduceIte]
    · rw [if_neg hc] at hw
      simp only [if_neg hc, islandF, hw, ↓reduceIte]

/-- In the first half, one factor records compression and the other records
the donor draw, even when replacement is still pending. -/
theorem islandF_run (hS : S.Valid) {τ : ℕ} {l : List (State W)}
    (hl : l ∈ S.chain.runs 0 τ S.init) (i : Fin S.m) :
    islandF G q S.a S.b (S.Y i) (S.zA i, S.zB i) (S.at' l τ).1 (islFlag S l τ i) =
      (if 127 < (S.zA i).card + (S.zB i).card ∧ S.tC + i.val < τ
        then omega G (S.Y i) (S.zA i, S.zB i) else 1) *
      (if ∃ d : Fin S.m', S.don d = i ∧ S.tD < τ then cv q else 1) :=
  kfi_read S hS hl i _ rfl (fun _ _ => rfl)

/-- The second half has the same island weight. Flipping the tracked sites
preserves the set of users of the pair and each donor colour class. -/
theorem islandF_second (hS : S.Valid) {τ : ℕ} {l : List (State W)}
    (hl : l ∈ S.chain.runs 0 τ S.init) (i : Fin S.m) :
    islandF G q S.a S.b (S.Y i) (S.zA i, S.zB i) (S.secondAt l τ) (islFlag S l τ i) =
      (if 127 < (S.zA i).card + (S.zB i).card ∧ S.tC + i.val < τ
        then omega G (S.Y i) (S.zA i, S.zB i) else 1) *
      (if ∃ d : Fin S.m', S.don d = i ∧ S.tD < τ then cv q else 1) := by
  apply kfi_read S hS hl i
  · ext w
    simp only [vis, mem_filter, mem_univ, true_and]
    unfold Setup.secondAt
    by_cases h : w ∈ S.trackedAt l τ
    · rw [pairFlip_of_mem h, Equiv.swap_apply_eq_iff, Equiv.swap_apply_eq_iff,
        Equiv.swap_apply_left, Equiv.swap_apply_right, or_comm]
    · rw [pairFlip_of_not_mem h]
  · intro e he
    simp only [Donor.donorPairs, mem_filter, mem_product, mem_sdiff, mem_range, mem_insert,
      mem_singleton] at he
    ext w
    simp only [visPair, mem_filter]
    unfold Setup.secondAt
    by_cases h : w ∈ S.trackedAt l τ
    · rw [pairFlip_of_mem h, Equiv.swap_apply_eq_iff, Equiv.swap_apply_eq_iff,
        Equiv.swap_apply_of_ne_of_ne (by omega : e.1 ≠ S.a) (by omega : e.1 ≠ S.b),
        Equiv.swap_apply_of_ne_of_ne (by omega : e.2 ≠ S.a) (by omega : e.2 ≠ S.b)]
    · rw [pairFlip_of_not_mem h]

end Endpoint.External.RouteVisits
