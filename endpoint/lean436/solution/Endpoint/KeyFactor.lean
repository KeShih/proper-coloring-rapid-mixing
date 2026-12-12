import Endpoint.KeyData

/-! # Comparing label factors with the record weight

A singleton contributes one draw factor each time it becomes invisible.
The record counts the invisible original users in the discovered blocks
and in the two disjoint exterior sets. Each such user occurs at most once.
-/

open Finset ColoringFiveQuarters Endpoint.External.Route Endpoint.External.RouteModel
  Endpoint.External.Compression Endpoint.External.Discovery Endpoint.External.Fine
  Endpoint.External.RouteChain Endpoint.External.RouteExplore

noncomputable section

namespace Endpoint.External.RouteVisits.KF

universe u

variable {W : Type u} [Fintype W] [LinearOrder W] {G : SimpleGraph W} [DecidableRel G.Adj]
  {q : ℕ} {E : Explorer G q} {A : ℕ} {K : Constants} {j : W} {L : ℕ} {X y : W → ℕ}

theorem flip_vis (a b : ℕ) (T : Finset W) (x : W → ℕ) :
    vis a b (pairFlip a b T x) = vis a b x := by
  ext w
  simp only [vis, mem_filter, mem_univ, true_and]
  by_cases h : w ∈ T
  · rw [pairFlip_of_mem h, Equiv.swap_apply_eq_iff, Equiv.swap_apply_eq_iff,
      Equiv.swap_apply_left, Equiv.swap_apply_right, or_comm]
  · rw [pairFlip_of_not_mem h]

omit [Fintype W] in
private lemma rec_visible {z : W → ℕ} {v w : W} {c a b : ℕ} (hc : ¬ (c = a ∨ c = b))
    (hw : recolor z v c w = a ∨ recolor z v c w = b) : z w = a ∨ z w = b := by
  by_cases h : w = v
  · subst h
    simp only [recolor, Function.update_self] at hw
    exact absurd hw hc
  · simpa only [recolor, Function.update_of_ne h] using hw

private lemma step_visible {P : BlockPartition G q} (S : Setup P) {st t : State W} {k : ℕ}
    (ht : t ∈ S.opts k st) {w : W} (hY : ∀ i, w ∉ S.Y i)
    (hw : t.1 w = S.a ∨ t.1 w = S.b) : st.1 w = S.a ∨ st.1 w = S.b := by
  unfold Setup.opts at ht
  split_ifs at ht
  · obtain ⟨c, hc, rfl⟩ := mem_image.mp ht
    refine rec_visible ?_ hw
    unfold clearChoices at hc
    simp only [mem_sdiff, mem_union, mem_insert, mem_singleton] at hc
    tauto
  · obtain ⟨c, hc, rfl⟩ := mem_image.mp ht
    refine rec_visible ?_ hw
    simp only [mem_sdiff, mem_insert, mem_singleton] at hc
    tauto
  · obtain ⟨z, hz, rfl⟩ := mem_image.mp ht
    rw [← (mem_filter.mp hz).2.1 w (hY _)]
    exact hw
  · rwa [mem_singleton.mp ht] at hw
  · obtain ⟨v, -, rfl⟩ := mem_image.mp ht
    exact hw
  · obtain ⟨c, hc, rfl⟩ := mem_image.mp ht
    refine rec_visible ?_ hw
    simp only [mem_sdiff, mem_union, mem_insert, mem_singleton] at hc
    tauto
  · rwa [mem_singleton.mp ht] at hw
  · rw [mem_singleton.mp ht] at hw
    have hdy : ∀ i, w ∉ S.DY i := fun i => hY (S.don i)
    simp only [Setup.replace] at hw
    rw [if_neg (hdy _)] at hw
    exact hw
  · rwa [mem_singleton.mp ht] at hw

theorem singleton_visible {P : BlockPartition G q} (S : Setup P) {τ : ℕ} {l : List (State W)}
    (hl : l ∈ S.chain.runs 0 τ S.init) {w : W} (hY : ∀ i, w ∉ S.Y i) :
    w ∈ vis S.a S.b ((S.at' l τ).1) → w ∈ vis S.a S.b S.X := by
  have h : ∀ k ≤ τ, w ∈ vis S.a S.b ((S.at' l k).1) → w ∈ vis S.a S.b S.X := by
    intro k hk
    induction k with
    | zero => exact id
    | succ k ih =>
      intro hw
      have hs := S.chain.step_mem hl (show k < τ by omega)
      rw [Nat.zero_add] at hs
      exact ih (by omega) (mem_filter.mpr ⟨mem_univ _, step_visible S hs hY (mem_filter.mp hw).2⟩)
  exact h _ le_rfl

theorem supp_valid (E : Explorer G q) (hX : X ∈ Ω G (unifList q)) (Y : Finset W) :
    ValidSupp G Y (isup E Y X) := by
  have h := (mem_filter.mp hX).2
  refine ⟨filter_subset _ _, filter_subset _ _, disjoint_left.mpr ?_, ?_, ?_⟩
  · intro v ha hb
    exact E.ne ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
  · intro v hv w hw hvw
    exact h v w hvw ((mem_filter.mp hv).2.trans (mem_filter.mp hw).2.symm)
  · intro v hv w hw hvw
    exact h v w hvw ((mem_filter.mp hv).2.trans (mem_filter.mp hw).2.symm)

def lost (E : Explorer G q) (X y : W → ℕ) (β : Fin E.F.N ⊕ W) : Finset W :=
  (E.usersIn X β ∩ E.F.S) \ vis E.a E.b y

theorem sat_single (E : Explorer G q) (i : Fin E.F.N) :
    E.sat i ⊆ E.F.S := fun _ h => (mem_filter.mp (mem_filter.mp h).1).1

theorem read_sat (E : Explorer G q) (A : ℕ)
    (hv : ∀ w ∈ E.F.S, w ∈ vis E.a E.b y → w ∈ vis E.a E.b X) (i : Fin E.F.N) :
    satW A E.a E.b (E.sat i) (E.label X (.inl i)) y =
      (2 / (A : ℝ)) ^ (lost E X y (.inl i)).card := by
  have he : E.usersIn X (.inl i) ∩ E.sat i = E.usersIn X (.inl i) ∩ E.F.S := by
    ext w
    simp only [mem_inter]
    refine and_congr_right fun hw => ⟨fun h => sat_single E i h, fun h => ?_⟩
    exact (mem_union.mp (mem_filter.mp hw).1).resolve_left
      (fun hi => disjoint_left.mp (E.F.singles i) hi h)
  unfold satW
  rw [E.rows_label, if_pos, he]
  · rfl
  · intro w hw
    obtain ⟨hy, hs⟩ := mem_inter.mp hw
    exact mem_filter.mpr ⟨mem_union_right _ hs, (mem_filter.mp (hv w (sat_single E i hs) hy)).2⟩

theorem read_sgl (E : Explorer G q) (A : ℕ)
    (hv : ∀ w ∈ E.F.S, w ∈ vis E.a E.b y → w ∈ vis E.a E.b X)
    (w : W) (hw : Sum.inr w ∈ E.coreBlocks) :
    sglW A E.a E.b w (E.label X (.inr w)) y =
      (2 / (A : ℝ)) ^ (lost E X y (.inr w)).card := by
  have hs : w ∈ E.F.S := by
    have h : w ∈ E.O ∪ E.Jexc := by simpa [Explorer.coreBlocks] using hw
    rcases mem_union.mp h with ho | he
    · exact (mem_filter.mp (mem_filter.mp ho).1).1
    · exact (mem_sdiff.mp (E.Jsub he)).1
  have he : ({w} : Finset W) ∩ E.F.S = {w} := inter_eq_left.mpr (singleton_subset_iff.mpr hs)
  have hdis : ({w} : Finset W) \ vis E.a E.b y =
      if w ∈ vis E.a E.b y then ∅ else {w} := by ext v; split_ifs <;> simp_all
  have he' : E.usersIn X (.inr w) = if X w = E.a ∨ X w = E.b then {w} else ∅ := by
    ext v
    simp [Explorer.usersIn, Explorer.bset, Explorer.IsUser]
    split_ifs <;> simp_all
  unfold lost
  rw [he']
  have hab := E.ne
  by_cases ha : X w = E.a
  · have hb : X w ≠ E.b := fun hb => hab (ha.symm.trans hb)
    simp [sglW, Explorer.label, Explorer.bset, ha, hab,
      he, hdis, apply_ite Finset.card]
  by_cases hb : X w = E.b
  · simp [sglW, Explorer.label, Explorer.bset, hb,
      Ne.symm hab, he, hdis, apply_ite Finset.card]
  have hn : w ∉ vis E.a E.b y := fun h => (mem_filter.mp (hv w hs h)).2.elim ha hb
  simp [sglW, Explorer.label, Explorer.bset, ha, hb, hn]

theorem disc_weight (S : Setup E.F.routePartition) (hS : S.Valid) (τ : ℕ) :
    (∏ i : Fin S.m, if ∃ d : Fin S.m', S.don d = i ∧ S.tD < τ then cv q else 1) =
      if S.tD < τ then (cv q)^S.m' else 1 := by
  by_cases ht : S.tD < τ
  · rw [if_pos ht, ← prod_filter]
    have hf : univ.filter (fun i => ∃ d, S.don d = i ∧ S.tD < τ) = univ.image S.don := by
      ext i
      simp [ht]
    rw [hf, prod_const, card_image_of_injective _ hS.don_inj, card_univ, Fintype.card_fin]
  · simp [ht]

theorem map_cost {α β γ : Type*} (f : α → β) (g : α → γ) (h : β × γ → ℝ)
    (l : List α) :
    (((l.map f).zip (l.map g)).map h).prod = (l.map fun i => h (f i, g i)).prod := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.zip_cons_cons, List.prod_cons, ih]

theorem disc_prod (E : Explorer G q) (X : W → ℕ) (j : W)
    (f : Fin E.F.N ⊕ W → ℝ) (h : ∀ w, f (.inr w) = 1) :
    ∏ β ∈ E.U X j, f β = ∏ i : Fin (disc E X j).card, f (.inl (discIdx E X j i)) := by
  symm
  let D := (E.U X j).filter fun β => β.isLeft
  have hs : D ⊆ E.U X j := filter_subset _ _
  rw [← prod_subset hs (f := f) (by
    rintro (i | w) hβ ho
    · exact (ho (mem_filter.mpr ⟨hβ, rfl⟩)).elim
    · exact h _)]
  apply prod_bij (fun i _ => Sum.inl (discIdx E X j i))
  · intro i _
    exact mem_filter.mpr ⟨(mem_filter.mp ((disc E X j).orderEmbOfFin_mem rfl i)).2, rfl⟩
  · intro i _ k _ hik
    exact (discIdx E X j).injective (Sum.inl.inj hik)
  · rintro (i | w) hi
    · let u : ↥(disc E X j) := ⟨i, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).1⟩⟩
      let e := (disc E X j).orderIsoOfFin rfl
      exact ⟨e.symm u, mem_univ _, congrArg Sum.inl (congrArg Subtype.val (e.apply_symm_apply u))⟩
    · cases (mem_filter.mp hi).2
  · intros
    rfl

theorem lost_bound (E : Explorer G q) (X y : W → ℕ) (hj : j ∈ E.core) (af : ℝ)
    (r t : Finset W) (hr : r ⊆ E.VH X j af) (ht : t ⊆ E.H \ E.VH X j af)
    (hr' : r ⊆ vis E.a E.b X) (ht' : t ⊆ vis E.a E.b X) :
    (∑ β ∈ E.U X j, (lost E X y β).card) +
        (r \ vis E.a E.b y).card + (t \ vis E.a E.b y).card ≤
      ((vis E.a E.b X ∩ E.F.S) \ vis E.a E.b y).card := by
  have hcore : ∀ β ∈ E.U X j, β ∈ E.coreBlocks :=
    fun β h => E.found_core X hj β (List.mem_toFinset.mp h)
  have hsub : ∀ β, lost E X y β ⊆ E.bset β :=
    fun _ _ hw => (mem_filter.mp (mem_inter.mp (mem_sdiff.mp hw).1).1).1
  have hdis : (↑(E.U X j) : Set (Fin E.F.N ⊕ W)).PairwiseDisjoint (lost E X y) := by
    intro i hi k hk hik
    exact (E.bset_disjoint (hcore i hi) (hcore k hk) hik).mono (hsub i) (hsub k)
  let B := (E.U X j).biUnion (lost E X y)
  have hB : Disjoint B E.H := by
    apply disjoint_left.mpr
    intro w hw
    obtain ⟨i,hi,hw⟩ := mem_biUnion.mp hw
    exact (mem_sdiff.mp (E.bset_core (hcore i hi) (hsub _ hw))).2
  have hR : r \ vis E.a E.b y ⊆ E.H :=
    fun _ hw => (mem_filter.mp (hr (mem_sdiff.mp hw).1)).1
  have hT : t \ vis E.a E.b y ⊆ E.H :=
    fun _ hw => (mem_sdiff.mp (ht (mem_sdiff.mp hw).1)).1
  have hd : Disjoint (r \ vis E.a E.b y) (t \ vis E.a E.b y) :=
    disjoint_left.mpr fun _ h1 h2 =>
      (mem_sdiff.mp (ht (mem_sdiff.mp h2).1)).2 (hr (mem_sdiff.mp h1).1)
  rw [← card_biUnion hdis, ← card_union_of_disjoint (hB.mono_right hR),
    ← card_union_of_disjoint (disjoint_union_left.mpr ⟨hB.mono_right hT, hd⟩)]
  apply card_le_card
  intro w hw
  rcases mem_union.mp hw with hu | hu
  · rcases mem_union.mp hu with hw | hw
    · obtain ⟨i,_,hw⟩ := mem_biUnion.mp hw
      obtain ⟨hw, hv⟩ := mem_sdiff.mp hw
      obtain ⟨hw,hs⟩ := mem_inter.mp hw
      exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2⟩, hs⟩, hv⟩
    · exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨hr' (mem_sdiff.mp hw).1,
          (mem_sdiff.mp (hR hw)).1⟩, (mem_sdiff.mp hw).2⟩
  · exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨ht' (mem_sdiff.mp hu).1,
        (mem_sdiff.mp (hT hu)).1⟩, (mem_sdiff.mp hu).2⟩

end Endpoint.External.RouteVisits.KF

