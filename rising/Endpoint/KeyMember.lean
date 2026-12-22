import Endpoint.KeyMemberDonor

/-! # A realized visit lies in the finite box of reverse records -/

open Finset ColoringFiveQuarters Endpoint.External.Route Endpoint.External.RouteModel
  Endpoint.External.Compression Endpoint.External.Discovery Endpoint.External.Fine
  Endpoint.External.RouteChain Endpoint.External.RouteExplore

noncomputable section

namespace Endpoint.External.RouteVisits

universe u

variable {W : Type u} [Fintype W] [LinearOrder W] {G : SimpleGraph W} [DecidableRel G.Adj]
  {q : ℕ} {E : Explorer G q} {K : Constants} {j : W} {L : ℕ} {y : W → ℕ}

local notation "Sof" s => setupOf E K.af j (Prod.fst s) (Prod.fst (Prod.snd s)) (Prod.snd (Prod.snd s))

omit [Fintype W] in
private theorem km_off_recolor {z : W → ℕ} {v w : W} {a b c : ℕ}
    (hc : ¬ (c = a ∨ c = b))
    (hw : recolor z v c w = a ∨ recolor z v c w = b) : recolor z v c w = z w := by
  by_cases h : w = v
  · subst w
    exact absurd (by simpa only [recolor, Function.update_self] using hw) hc
  exact Function.update_of_ne h _ _

/-- No update can turn a singleton into a user or change its visible label. -/
private theorem km_single {P : BlockPartition G q} (S : Setup P) {k : ℕ} {st t : State W}
    (ht : t ∈ S.opts k st) {v : W} (hY : ∀ i, v ∉ S.Y i)
    (hv : t.1 v = S.a ∨ t.1 v = S.b) : t.1 v = st.1 v := by
  unfold Setup.opts at ht
  split_ifs at ht with h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  · obtain ⟨c, hc, rfl⟩ := mem_image.mp ht
    refine km_off_recolor ?_ hv
    unfold clearChoices at hc
    simp only [mem_sdiff, mem_union, mem_insert, mem_singleton] at hc
    tauto
  · obtain ⟨c, hc, rfl⟩ := mem_image.mp ht
    refine km_off_recolor ?_ hv
    simp only [mem_sdiff, mem_insert, mem_singleton] at hc
    tauto
  · obtain ⟨z, hz, rfl⟩ := mem_image.mp ht
    exact (mem_filter.mp hz).2.1 v (hY _)
  · rw [mem_singleton.mp ht]
  · obtain ⟨vec, -, rfl⟩ := mem_image.mp ht
    rfl
  · obtain ⟨c, hc, rfl⟩ := mem_image.mp ht
    refine km_off_recolor ?_ hv
    simp only [mem_sdiff, mem_union, mem_insert, mem_singleton] at hc
    tauto
  · rw [mem_singleton.mp ht]
  · rw [mem_singleton.mp ht]
    show (if v ∈ S.Y (S.don _) then _ else _) = _
    rw [if_neg (hY _)]
  · rw [mem_singleton.mp ht]

/-- At a visible site of H, the entire prefix has the same color. -/
private theorem km_color {s : Source W} (hok : SrcOK E K j L s) {τ : ℕ} {l : List (State W)}
    (hl : l ∈ (Sof s).chain.runs 0 τ (Sof s).init) (second : Bool)
    (hy : if second then (Sof s).nB ≤ τ ∧ (Sof s).secondAt l τ = y else ((Sof s).at' l τ).1 = y)
    {v : W} (hv : v ∈ E.H) (hvis : v ∈ vis E.a E.b y) :
    ∀ k ≤ τ, ((Sof s).at' l k).1 v = y v := by
  have hY : ∀ i, v ∉ (Sof s).Y i := by
    intro i
    rw [setupOf_Y E K.af j s.1 s.2.1 s.2.2 i]
    exact fun hm => disjoint_left.mp (E.F.singles _) hm (mem_sdiff.mp hv).1
  have hτ : ((Sof s).at' l τ).1 v = y v := by
    split at hy
    · rw [← hy.2, Setup.secondAt, pairFlip_of_not_mem]
      intro h
      exact (mem_sdiff.mp (hok.tree.core (mem_filter.mp h).1)).2 hv
    · rw [hy]
  intro k hk
  induction hk using Nat.decreasingInduction with
  | self => exact hτ
  | of_succ k hk ih =>
    have h := (Sof s).chain.step_mem hl hk
    rw [Nat.zero_add] at h
    have hu : ((Sof s).at' l (k+1)).1 v = E.a ∨ ((Sof s).at' l (k+1)).1 v = E.b := by
      rw [ih]
      exact (mem_filter.mp hvis).2
    exact (km_single (Sof s) h hY hu).symm.trans ih

private theorem km_label {X : W → ℕ} {A B : Finset W}
    (hab : A ⊆ B) (hv : ∀ v ∈ B ∩ vis E.a E.b y, v ∈ A ∧ X v = y v) :
    isup E A X ∈ labelledOver E y B := by
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr ((filter_subset _ _).trans hab),
    mem_powerset.mpr ((filter_subset _ _).trans hab)⟩, ?_, ?_⟩
  · exact disjoint_left.mpr fun _ ha hb => E.ne ((mem_filter.mp ha).2.symm.trans
      (mem_filter.mp hb).2)
  · intro w hw
    obtain ⟨ha, he⟩ := hv w hw
    simp [isup, ha, he]

private theorem km_zip {α γ δ : Type*} (f : α → γ) (g : α → δ) (xs : List α) :
    (xs.map f).zip (xs.map g) = xs.map (fun a => (f a, g a)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.zip_cons_cons, ih]

private theorem km_donor {X : W → ℕ} (j : W) (g : Fin E.F.N ⊕ W → Flag) :
    donorPos E y (E.fullRecord X j) ((E.found X j).map g) =
      (E.U X j).biUnion fun β => dpos E y β (g β) := by
  ext w
  simp only [donorPos, Explorer.fullRecord, km_zip, mem_biUnion, List.mem_toFinset,
    List.mem_map, Explorer.U]
  constructor
  · rintro ⟨_, ⟨β, hβ, rfl⟩, hw⟩
    exact ⟨β, hβ, hw⟩
  · rintro ⟨β, hβ, hw⟩
    exact ⟨_, ⟨β, hβ, rfl⟩, hw⟩

private theorem km_flagList {xs : List Flag} (h : ∀ f ∈ xs, f ∈ flagSet q E.a E.b) :
    xs ∈ flagLists E xs.length := by
  exact mem_image.mpr ⟨xs.get, Fintype.mem_piFinset.mpr (fun i => h _ (xs.get_mem i)),
    List.ofFn_get xs⟩

private theorem km_noDonor {s : Source W} {l : List (State W)} {τ : ℕ} (ht : τ < (Sof s).tH)
    (β : Fin E.F.N ⊕ W) :
    dpos E y β (nodeFlag E K.af j s l τ β) = ∅ := by
  cases β with
  | inr w => rfl
  | inl i =>
    have he (k : Fin (Sof s).m) : ¬ ∃ d : Fin (Sof s).m',
        (Sof s).don d = k ∧ (Sof s).tD < τ := by
      simp only [Setup.tH] at ht
      rintro ⟨_, _, hd⟩
      omega
    simp only [nodeFlag]
    split
    · unfold islFlag
      split
      next hd => exact (he _ hd).elim
      next => split <;> rfl
    · rfl

set_option maxHeartbeats 1200000 in
/-- Every realized record lies in the finite box, on either half of the path. -/
theorem keyOf_mem_verified (hR : Regime E K L) (hj : j ∈ E.core) {src : Finset (Source W)}
    {s : Source W} (hs : s ∈ src) (hok : SrcOK E K j L s) {τ : ℕ} {l : List (State W)}
    (hl : l ∈ (Sof s).chain.runs 0 τ (Sof s).init) (second : Bool)
    (hy : if second then (Sof s).nB ≤ τ ∧ (Sof s).secondAt l τ = y else ((Sof s).at' l τ).1 = y) :
    keyOf E K.af j s l τ second ∈ keyBox E y K.af (src.image Prod.fst) j := by
  have hf := donor_flag_readback hR hok hl second hy
  let S := Sof s
  let f := nodeFlag E K.af j s l τ
  let r := E.fullRecord s.1 j
  let fs := (E.found s.1 j).map f
  let D := donorPos E y r fs
  have hD : D = (E.U s.1 j).biUnion fun β => dpos E y β (f β) := km_donor j f
  have hcard : D.card ≤ 2 * r.nodes.length := by
    rw [hD]
    refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ 2 (fun β _ => (hf β).2.1)).trans ?_)
    have hlen : r.nodes.length = (E.found s.1 j).length := by simp [r, Explorer.fullRecord]
    rw [hlen, smul_eq_mul, mul_comm]
    exact Nat.mul_le_mul_left _ (List.toFinset_card_le _)
  have hfs : fs ∈ flagLists E r.nodes.length := by
    have he : r.nodes.length = fs.length := by simp [r, fs, Explorer.fullRecord]
    rw [he]
    apply km_flagList
    intro fl hfl
    obtain ⟨β, _, rfl⟩ := List.mem_map.mp hfl
    exact (hf β).1
  let k := keyOf E K.af j s l τ second
  refine mem_biUnion.mpr ⟨r, mem_image.mpr ⟨s.1, mem_image_of_mem Prod.fst hs, rfl⟩,
    mem_biUnion.mpr ⟨fs, mem_filter.mpr ⟨hfs,hcard⟩,
    mem_biUnion.mpr ⟨s.2.1, mem_powerset.mpr ?_, mem_biUnion.mpr ⟨k.h0, ?_,
      mem_biUnion.mpr ⟨k.h1, ?_, mem_image.mpr ⟨k.tracked, mem_powerset.mpr ?_, rfl⟩⟩⟩⟩⟩⟩
  · dsimp only [r]
    rw [← E.RU_eq_rec s.1 hj]
    exact hok.tree.sub_RU
  · change isup E (E.H0 s.1 j K.af) s.1 ∈ labelledOver E y (E.VHRec K.af (E.fullRecord s.1 j))
    rw [← E.VH_eq_rec _ hj]
    apply km_label (filter_subset _ _)
    intro v hv
    obtain ⟨hvA,hvis⟩ := mem_inter.mp hv
    have h0 : s.1 v = y v := km_color hok hl second hy (mem_filter.mp hvA).1 hvis 0 (Nat.zero_le _)
    refine ⟨mem_filter.mpr ⟨hvA, ?_⟩,h0⟩
    unfold Explorer.IsUser
    rw [h0]
    exact (mem_filter.mp hvis).2
  · have hset : E.H \ E.VHRec K.af r = S.hset := by
      dsimp only [r]
      rw [← E.VH_eq_rec _ hj]
      rfl
    change (if S.tH ≤ τ then isup E (S.pending (S.at' l S.tD).1 (S.at' l S.tH).2) s.1
        else (∅,∅)) ∈ labelledOver E y (V1 E y K.af r fs)
    unfold V1
    rw [hset]
    split
    next ht =>
      apply km_label
      · intro v hv
        obtain ⟨hvH, _, d, w, hw, hwv, hwc⟩ := mem_filter.mp hv
        refine mem_filter.mpr ⟨hvH,w,?_,hwv⟩
        rw [show donorPos E y r fs = _ from hD]
        let β : Fin E.F.N ⊕ W := Sum.inl (discIdx E s.1 j (S.don d))
        have hβ : β ∈ E.U s.1 j :=
          (mem_filter.mp ((disc E s.1 j).orderEmbOfFin_mem rfl (S.don d))).2
        exact mem_biUnion.mpr ⟨β,hβ, ((hf β).2.2 ht w).mpr ⟨d,rfl,hw,hwc⟩⟩
      · intro v hv
        obtain ⟨hv1, hvis⟩ := mem_inter.mp hv
        obtain ⟨hvH, w, hw, hwv⟩ := mem_filter.mp hv1
        have hcol := km_color hok hl second hy (mem_sdiff.mp hvH).1 hvis
        rw [show donorPos E y r fs = _ from hD] at hw
        obtain ⟨β,_,hwβ⟩ := mem_biUnion.mp hw
        obtain ⟨d,_,hwY,hwc⟩ := ((hf β).2.2 ht w).mp hwβ
        refine ⟨mem_filter.mpr ⟨hvH,?_,d,w,hwY,hwv,hwc⟩,hcol 0 (Nat.zero_le _)⟩
        have hle : S.tD ≤ τ := Nat.le_of_succ_le ht
        change ((Sof s).at' l S.tD).1 v = E.a ∨ ((Sof s).at' l S.tD).1 v = E.b
        rw [hcol S.tD hle]
        exact (mem_filter.mp hvis).2
    next ht =>
      have hd : donorPos E y r fs = ∅ := by
        rw [show donorPos E y r fs = _ from hD]
        ext w
        simp only [mem_biUnion, show ∀ β, dpos E y β (f β) = ∅ from
          km_noDonor (s := s) (j := j) (K := K) (l := l) (Nat.lt_of_not_ge ht),notMem_empty, and_false, exists_false]
      rw [hd]
      simp [labelledOver]
  · change (if second then S.trackedAt l τ else ∅) ⊆ s.2.1
    split
    · exact filter_subset _ _
    · exact empty_subset _

end Endpoint.External.RouteVisits
