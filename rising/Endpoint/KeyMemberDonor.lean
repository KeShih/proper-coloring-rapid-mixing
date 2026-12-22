import Endpoint.KeyData

/-! # Reading the donor positions at a visit

Once the donor vector is chosen, each island changes at just its one replacement
step. A pending donor pair or the visible users after replacement recover the
same positions on both halves of the route.
-/

open Finset ColoringFiveQuarters Endpoint.External.Route Endpoint.External.RouteModel
  Endpoint.External.Compression Endpoint.External.Discovery Endpoint.External.Fine
  Endpoint.External.RouteChain Endpoint.External.RouteExplore

noncomputable section
namespace Endpoint.External.RouteVisits
universe u

variable {W : Type u} [Fintype W] [LinearOrder W] {G : SimpleGraph W} [DecidableRel G.Adj]
  {q : ℕ} {P : BlockPartition G q}

namespace ReadDonor

variable {S : Setup P} {τ : ℕ} {l : List (State W)}

private lemma step (hl : l ∈ S.chain.runs 0 τ S.init) {k : ℕ} (hk : k < τ) :
    S.at' l (k + 1) ∈ S.opts k (S.at' l k) := by
  have h := S.chain.step_mem hl hk
  rw [Nat.zero_add] at h
  exact h

private lemma drawn (hl : l ∈ S.chain.runs 0 τ S.init) (ht : S.tH ≤ τ) :
    (S.at' l S.tH).1 = (S.at' l S.tD).1 ∧
      ∃ v ∈ S.goodVectors (S.at' l S.tD).1, (S.at' l S.tH).2 = List.ofFn v := by
  have h := step (S := S) hl (k := S.tD) ht
  have e1 : S.tC = S.bList.length + S.sList.length := rfl
  have e2 : S.tD = S.tC + S.m := rfl
  unfold Setup.opts at h
  split_ifs at h
  all_goals first | omega | skip
  obtain ⟨v, hv, he⟩ := mem_image.mp h
  rw [Setup.tH, ← he]
  exact ⟨rfl, v, hv, rfl⟩

private lemma oneStep (hS : S.Valid) (hl : l ∈ S.chain.runs 0 τ S.init)
    {k : ℕ} (hk : k < τ) (hh : S.tH ≤ k) (i : Fin S.m') {w : W} (hw : w ∈ S.DY i) :
    (S.at' l (k + 1)).2 = (S.at' l k).2 ∧
      (S.at' l (k + 1)).1 w = if k = S.tR + i.val then
        Donor.donorSwap S.a S.b (Setup.pairOf (S.at' l k).2 i.val) ((S.at' l k).1 w)
        else (S.at' l k).1 w := by
  have h := step (S := S) hl hk
  have e1 : S.tC = S.bList.length + S.sList.length := rfl
  have e2 : S.tD = S.tC + S.m := rfl
  have e3 : S.tH = S.tD + 1 := rfl
  unfold Setup.opts at h
  split_ifs at h with h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  all_goals first | omega | skip
  · obtain ⟨c, -, he⟩ := mem_image.mp h
    rw [← he, if_neg (by omega)]
    have hw' : w ∉ S.hset := fun hv =>
      disjoint_left.mp (hS.island_off (S.don i)) hw (mem_union_right _ hv)
    refine ⟨rfl, Function.update_of_ne (fun e => hw' ?_) _ _⟩
    rw [e]
    exact (mem_filter.mp ((S.pending (S.at' l k).1 (S.at' l k).2).min'_mem ‹_›)).1
  · rw [mem_singleton.mp h, if_neg (by omega)]
    exact ⟨rfl, rfl⟩
  · rw [mem_singleton.mp h]
    refine ⟨rfl, ?_⟩
    by_cases he : k = S.tR + i.val
    · have hi : (⟨k - S.tR, h₈⟩ : Fin S.m') = i := Fin.ext (by simp only; omega)
      simp only [Setup.replace, hi, if_pos hw, if_pos he]
      rw [show k - S.tR = i.val by omega]
    · have hn : w ∉ S.DY ⟨k - S.tR, h₈⟩ := by
        intro hw'
        have hi : i ≠ (⟨k - S.tR, h₈⟩ : Fin S.m') := by
          intro hi
          have := congrArg Fin.val hi
          simp only at this
          omega
        exact disjoint_left.mp (P.disjoint _ _ (fun e => hi (hS.don_inj (hS.isl_inj e)))) hw hw'
      simp only [Setup.replace, if_neg hn, if_neg he]
  · rw [mem_singleton.mp h, if_neg (by omega)]
    exact ⟨rfl, rfl⟩

private lemma point (hS : S.Valid) (hl : l ∈ S.chain.runs 0 τ S.init)
    (ht : S.tH ≤ τ) (i : Fin S.m') {w : W} (hw : w ∈ S.DY i) :
    (S.at' l τ).2 = (S.at' l S.tH).2 ∧
      (S.at' l τ).1 w = if S.tR + i.val < τ then
        Donor.donorSwap S.a S.b (Setup.pairOf (S.at' l S.tH).2 i.val)
          ((S.at' l S.tD).1 w) else (S.at' l S.tD).1 w := by
  have base := (drawn (S := S) hl ht).1
  have hR : S.tH ≤ S.tR := Nat.le_add_right _ _
  suffices ∀ k, S.tH ≤ k → k ≤ τ →
      (S.at' l k).2 = (S.at' l S.tH).2 ∧
      (S.at' l k).1 w = if S.tR + i.val < k then
        Donor.donorSwap S.a S.b (Setup.pairOf (S.at' l S.tH).2 i.val)
          ((S.at' l S.tD).1 w) else (S.at' l S.tD).1 w from this τ ht le_rfl
  intro k hk hτ
  induction k, hk using Nat.le_induction with
  | base => rw [if_neg (by omega), base]; exact ⟨rfl, rfl⟩
  | succ k hk ih =>
    obtain ⟨e₁, e₂⟩ := ih (by omega)
    obtain ⟨h₁, h₂⟩ := oneStep hS hl hτ hk i hw
    refine ⟨h₁.trans e₁, ?_⟩
    rw [h₂, e₁, e₂]
    split_ifs <;> first | rfl | omega

private lemma vector_eq (hl : l ∈ S.chain.runs 0 τ S.init) (ht : S.tH ≤ τ) :
    (S.at' l τ).2 = (S.at' l S.tH).2 := by
  suffices ∀ k, S.tH ≤ k → k ≤ τ → (S.at' l k).2 = (S.at' l S.tH).2 from this τ ht le_rfl
  intro k hk hτ
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    refine Eq.trans ?_ (ih (by omega))
    have h := step (S := S) hl (k := k) hτ
    have e1 : S.tC = S.bList.length + S.sList.length := rfl
    have e2 : S.tD = S.tC + S.m := rfl
    have e3 : S.tH = S.tD + 1 := rfl
    unfold Setup.opts at h
    split_ifs at h
    all_goals first
      | omega
      | (rw [mem_singleton.mp h])
      | (obtain ⟨c, -, he⟩ := mem_image.mp h; rw [← he])

private lemma test (hl : l ∈ S.chain.runs 0 τ S.init) (ht : S.tH ≤ τ) (i : Fin S.m') :
    let e := Setup.pairOf (S.at' l S.tH).2 i.val
    e ∈ Donor.donorPairs q S.a S.b ∧ Donor.Test1 (S.DY i) (S.at' l S.tD).1 e := by
  classical
  dsimp only
  obtain ⟨-, v, hv, he⟩ := drawn (S := S) hl ht
  rw [he, show Setup.pairOf (List.ofFn v) i.val = v i by simp [Setup.pairOf]]
  have hi := mem_filter.mp (Fintype.mem_piFinset.mp (mem_filter.mp hv).1 i)
  exact ⟨hi.1, hi.2.1⟩

omit [Fintype W] [LinearOrder W] in
private lemma swap_iff {a b c : ℕ} {e : ℕ × ℕ} (hab : a ≠ b) (he : e ∈ Donor.donorPairs q a b) :
    Donor.donorSwap a b e c = a ∨ Donor.donorSwap a b e c = b ↔ c = e.1 ∨ c = e.2 := by
  simp only [Donor.donorPairs, mem_filter, mem_product, mem_sdiff, mem_range, mem_insert,
    mem_singleton] at he
  simp only [Donor.donorSwap, Equiv.swap_apply_def]
  split_ifs <;> omega

omit [Fintype W] in
private lemma swap_state {a b : ℕ} {e : ℕ × ℕ} (he : e ∈ Donor.donorPairs q a b)
    {x : W → ℕ} (T : Finset W) (w : W) :
    (pairFlip a b T x w = a ∨ pairFlip a b T x w = b ↔ x w = a ∨ x w = b) ∧
    (pairFlip a b T x w = e.1 ∨ pairFlip a b T x w = e.2 ↔ x w = e.1 ∨ x w = e.2) := by
  by_cases h : w ∈ T
  · rw [pairFlip_of_mem h]
    simp only [Donor.donorPairs, mem_filter, mem_product, mem_sdiff, mem_range, mem_insert,
      mem_singleton] at he
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_eq_iff, Equiv.swap_apply_eq_iff,
        Equiv.swap_apply_eq_iff, Equiv.swap_apply_left, Equiv.swap_apply_right]
    simp only [Equiv.swap_apply_def]
    split_ifs <;> omega
  · rw [pairFlip_of_not_mem h]; exact ⟨Iff.rfl, Iff.rfl⟩

private lemma readback (hS : S.Valid) (hl : l ∈ S.chain.runs 0 τ S.init)
    (ht : S.tH ≤ τ) (i : Fin S.m') {y : W → ℕ}
    (hy : (S.at' l τ).1 = y ∨ S.secondAt l τ = y) :
    let e := Setup.pairOf (S.at' l S.tH).2 i.val
    (if S.tR + i.val < τ then vis S.a S.b y ∩ S.DY i else visPair (S.DY i) e y) =
      visPair (S.DY i) e (S.at' l S.tD).1 := by
  intro e
  have he : e ∈ Donor.donorPairs q S.a S.b := (test (S := S) hl ht i).1
  ext w
  have hvis :
      (y w = S.a ∨ y w = S.b ↔ (S.at' l τ).1 w = S.a ∨ (S.at' l τ).1 w = S.b) ∧
      (y w = e.1 ∨ y w = e.2 ↔ (S.at' l τ).1 w = e.1 ∨ (S.at' l τ).1 w = e.2) := by
    rcases hy with rfl | rfl
    · exact ⟨Iff.rfl, Iff.rfl⟩
    · exact swap_state he (S.trackedAt l τ) w
  by_cases hw : w ∈ S.DY i
  · by_cases hr : S.tR + i.val < τ
    · rw [if_pos hr]
      simp only [vis, visPair, mem_inter, mem_filter, mem_univ, hw, and_true, true_and, hvis.1]
      rw [(point hS hl ht i hw).2, if_pos hr]
      exact swap_iff hS.ne he
    · rw [if_neg hr]
      simp only [visPair, mem_filter, hw, true_and, hvis.2]
      rw [(point hS hl ht i hw).2, if_neg hr]
  · split_ifs <;> simp [visPair, hw]

private def decoded (Y : Finset W) (a b : ℕ) (y : W → ℕ) : Flag → Finset W
  | .pend e | .pendComp e => visPair Y e y
  | .repl _ | .replComp _ => vis a b y ∩ Y
  | _ => ∅

private lemma island (hS : S.Valid) (hl : l ∈ S.chain.runs 0 τ S.init)
    {y : W → ℕ} (hy : (S.at' l τ).1 = y ∨ S.secondAt l τ = y) (k : Fin S.m) :
    let f := islFlag S l τ k
    let D := decoded (S.Y k) S.a S.b y f
    f ∈ flagSet q S.a S.b ∧ D.card ≤ 2 ∧
      (S.tH ≤ τ → ∀ w, w ∈ D ↔ ∃ i : Fin S.m', k = S.don i ∧ w ∈ S.DY i ∧
        ((S.at' l S.tD).1 w = (Setup.pairOf (S.at' l S.tH).2 i.val).1 ∨
          (S.at' l S.tD).1 w = (Setup.pairOf (S.at' l S.tH).2 i.val).2)) := by
  classical
  dsimp only [islFlag]
  by_cases hd : ∃ d : Fin S.m', S.don d = k ∧ S.tD < τ
  · rw [dif_pos hd]
    let d := hd.choose
    have hk : k = S.don d := hd.choose_spec.1.symm
    have ht : S.tH ≤ τ := hd.choose_spec.2
    let e := Setup.pairOf (S.at' l S.tH).2 d.val
    have he : e ∈ Donor.donorPairs q S.a S.b := (test (S := S) hl ht d).1
    have ht1 := (test (S := S) hl ht d).2
    have hdY : S.Y k = S.DY d := congrArg S.Y hk
    have hb : (visPair (S.DY d) e (S.at' l S.tD).1).card ≤ 2 := by
      unfold visPair
      rw [filter_or]
      exact (card_union_le _ _).trans (Nat.add_le_add ht1.1 ht1.2)
    have huv : ∀ w, w ∈ visPair (S.DY d) e (S.at' l S.tD).1 ↔ ∃ i : Fin S.m',
        k = S.don i ∧ w ∈ S.DY i ∧
        ((S.at' l S.tD).1 w = (Setup.pairOf (S.at' l S.tH).2 i.val).1 ∨
          (S.at' l S.tD).1 w = (Setup.pairOf (S.at' l S.tH).2 i.val).2) := by
      intro w
      constructor
      · exact fun hw => ⟨d, hk, mem_filter.mp hw⟩
      · rintro ⟨i, hi, hwi⟩
        have hi' : i = d := hS.don_inj (hi.symm.trans hk)
        subst i
        exact mem_filter.mpr hwi
    have hr := readback hS hl ht d hy
    dsimp only at hr
    rw [vector_eq (S := S) hl ht, hdY]
    constructor
    · split_ifs <;> simp [flagSet, show Setup.pairOf (S.at' l S.tH).2 hd.choose.val ∈
        Donor.donorPairs q S.a S.b from he]
    · by_cases hR : S.tR + d.val < τ
      · rw [if_pos hR] at hr
        rw [if_pos hR]
        split_ifs <;> simp only [decoded] <;> rw [hr] <;> exact ⟨hb, fun _ => huv⟩
      · rw [if_neg hR] at hr
        rw [if_neg hR]
        split_ifs <;> simp only [decoded] <;> rw [hr] <;> exact ⟨hb, fun _ => huv⟩
  · rw [dif_neg hd]
    have hnone : S.tH ≤ τ → ∀ w, w ∈ (∅ : Finset W) ↔ ∃ i : Fin S.m', k = S.don i ∧
        w ∈ S.DY i ∧
        ((S.at' l S.tD).1 w = (Setup.pairOf (S.at' l S.tH).2 i.val).1 ∨
          (S.at' l S.tD).1 w = (Setup.pairOf (S.at' l S.tH).2 i.val).2) := by
      intro ht w
      constructor
      · intro hw; exact absurd hw (notMem_empty _)
      · rintro ⟨i, hi, -⟩
        exact absurd ⟨i, hi.symm, ht⟩ hd
    split_ifs <;> refine ⟨by simp [flagSet], by simp [decoded], hnone⟩

variable {E : Explorer G q} {K : Constants} {j : W} {L : ℕ} {y : W → ℕ}

private lemma dpos_inl (E : Explorer G q) (i : Fin E.F.N) (y : W → ℕ) (f : Flag) :
    dpos E y (.inl i) f = decoded (E.F.Y i) E.a E.b y f := by cases f <;> rfl

end ReadDonor

variable {E : Explorer G q} {K : Constants} {j : W} {L : ℕ} {y : W → ℕ}

local notation "Sof" s => setupOf E K.af j (Prod.fst s) (Prod.fst (Prod.snd s)) (Prod.snd (Prod.snd s))

/-- The flag at a visit is legal and gives at most two donor positions.
After drawing the vector the reading is exact, including the second half. -/
theorem donor_flag_readback (hR : Regime E K L) {s : Source W} (hok : SrcOK E K j L s)
    {τ : ℕ} {l : List (State W)} (hl : l ∈ (Sof s).chain.runs 0 τ (Sof s).init)
    (second : Bool)
    (hy : if second then (Sof s).nB ≤ τ ∧ (Sof s).secondAt l τ = y else ((Sof s).at' l τ).1 = y)
    (β : Fin E.F.N ⊕ W) :
    nodeFlag E K.af j s l τ β ∈ flagSet q E.a E.b ∧
      (dpos E y β (nodeFlag E K.af j s l τ β)).card ≤ 2 ∧
      ((Sof s).tH ≤ τ → ∀ w, w ∈ dpos E y β (nodeFlag E K.af j s l τ β) ↔
        ∃ d : Fin (Sof s).m', β = Sum.inl (discIdx E s.1 j ((Sof s).don d)) ∧
          w ∈ (Sof s).DY d ∧
          (((Sof s).at' l (Sof s).tD).1 w =
            (Setup.pairOf ((Sof s).at' l (Sof s).tH).2 d.val).1 ∨
          ((Sof s).at' l (Sof s).tD).1 w =
            (Setup.pairOf ((Sof s).at' l (Sof s).tH).2 d.val).2)) := by
  classical
  let S := Sof s
  have hS : S.Valid := setupOf_valid s.2.2 hok.good.proper hR.aq hR.bq hok.tree
  have hy' : (S.at' l τ).1 = y ∨ S.secondAt l τ = y := by
    split at hy
    · exact Or.inr hy.2
    · exact Or.inl hy
  cases β with
  | inr v => simp [nodeFlag, flagSet, dpos]
  | inl i =>
    by_cases hi : i ∈ disc E s.1 j
    · let k : Fin S.m := ((disc E s.1 j).orderIsoOfFin rfl).symm ⟨i, hi⟩
      have hk : discIdx E s.1 j k = i :=
        congrArg Subtype.val (((disc E s.1 j).orderIsoOfFin rfl).apply_symm_apply ⟨i, hi⟩)
      have hf : nodeFlag E K.af j s l τ (.inl i) = islFlag S l τ k := by
        simp only [nodeFlag, dif_pos hi]; rfl
      have hY : E.F.Y i = S.Y k := by
        rw [← hk]
        exact (setupOf_Y E K.af j s.1 s.2.1 s.2.2 k).symm
      have he (d : Fin S.m') : i = discIdx E s.1 j (S.don d) ↔ k = S.don d := by
        rw [← hk]
        exact (discIdx E s.1 j).injective.eq_iff
      rw [hf, ReadDonor.dpos_inl, hY]
      obtain ⟨hf', hc, hm⟩ := ReadDonor.island hS hl hy' k
      refine ⟨hf', hc, ?_⟩
      intro ht w
      refine (hm ht w).trans ?_
      constructor
      · rintro ⟨d, hd, hd'⟩
        exact ⟨d, congrArg Sum.inl ((he d).mpr hd), hd'⟩
      · rintro ⟨d, hd, hd'⟩
        exact ⟨d, (he d).mp (Sum.inl.inj hd), hd'⟩
    · have he (d : Fin S.m') : i ≠ discIdx E s.1 j (S.don d) := fun e => hi (by
        rw [e]
        exact (disc E s.1 j).orderEmbOfFin_mem rfl _)
      simp [nodeFlag, hi, flagSet, dpos]
      intro _ _ x hx
      exact absurd hx (he x)

end Endpoint.External.RouteVisits
