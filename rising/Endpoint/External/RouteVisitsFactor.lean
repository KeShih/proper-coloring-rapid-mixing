import Endpoint.KeyFactorIsland
import Endpoint.KeyFactorStep

/-! # The label factors of a visit against the record weight

`factor_first` and `factor_second` compare the product of the label factors of a
run up to a visit with the weight of the record of the visit (route.tex,
"Recovering the original coloring"). The proof multiplies the step factors
(`factor_step`: a stage cost times `(2/A)^d`, with `d` at least the number of
original users outside the islands made invisible at that step), identifies the
product of the stage costs with the island readings of the record
(`islandF_run`, `islandF_second`), and charges the invisible satellite,
singleton, `H₀` and `H₁` users of the record weight to the invisible original
users outside the islands. The statements are those of
`Endpoint.External.RouteVisits.factor_first`/`factor_second` (RouteVisitsKey),
for the record data of `Endpoint/KeyData.lean`.
-/

open Finset ColoringFiveQuarters Endpoint.External.Route Endpoint.External.RouteModel
  Endpoint.External.Compression Endpoint.External.Discovery Endpoint.External.Fine
  Endpoint.External.RouteChain Endpoint.External.RouteExplore Endpoint.External.RouteVisits

noncomputable section

namespace Endpoint.External.RouteVisitsFactor

universe u

section Helpers

variable {W : Type u} [Fintype W] [LinearOrder W] {G : SimpleGraph W} [DecidableRel G.Adj]
  {q : ℕ}

/-! ### Accumulating the step factors (`factorProd_bound`) -/

section Prod

variable {P : BlockPartition G q}

private theorem rvf_kd_prod (S : Setup P) (τ : ℕ) :
    ∏ k ∈ range τ, stageCost S k =
      (∏ i : Fin S.m, if 127 < (S.zA i).card + (S.zB i).card ∧ S.tC + i.val < τ
        then omega G (S.Y i) (S.zA i, S.zB i) else 1) *
      (if S.tD < τ then (cv q)^S.m' else 1) := by
  let f (i : Fin S.m) := if 127 < (S.zA i).card + (S.zB i).card
    then omega G (S.Y i) (S.zA i, S.zB i) else 1
  have eq (k : ℕ) : stageCost S k =
      (∏ i : Fin S.m, if k = S.tC + i.val then f i else 1) *
        (if k = S.tD then (cv q)^S.m' else 1) := by
    unfold stageCost
    congr 1
    split
    next h =>
      let i : Fin S.m := ⟨k - S.tC, by omega⟩
      have he : k = S.tC + i.val := by dsimp [i]; omega
      rw [prod_eq_single i, if_pos he]
      · intro b _ hn
        exact if_neg (fun hb => hn (Fin.ext (by omega)))
      · simp
    next h =>
      exact (prod_eq_one fun i _ => if_neg (by omega)).symm
  simp_rw [eq]
  rw [prod_mul_distrib, prod_comm]
  have vec := prod_ite_eq' (range τ) S.tD (fun _ => (cv q)^S.m')
  rw [vec]
  simp only [mem_range]
  congr 1
  refine prod_congr rfl ?_
  intro i _
  rw [prod_ite_eq' (range τ) (S.tC + i.val) (fun _ => f i)]
  simp only [mem_range]
  unfold f
  split_ifs <;> first | rfl | tauto

private theorem rvf_kd_stage_nonneg (S : Setup P) (hq : 4 ≤ q) (n : ℕ) :
    0 ≤ ∏ k ∈ range n, stageCost S k := by
  rw [rvf_kd_prod]
  have hc : 0 ≤ cv q := by
    have h4 : (4 : ℝ) ≤ q := by exact_mod_cast hq
    have h2 : 0 < (q : ℝ) - 2 := by linarith
    have h3 : 0 < (q : ℝ) - 3 := by linarith
    unfold cv
    positivity
  have hI : ∀ Y U : Finset W, 0 ≤ islandFactor G Y releaseC.{u} U := fun _ _ =>
    prod_nonneg fun _ _ => div_nonneg releaseC_pos.le (by positivity)
  apply mul_nonneg
  · apply prod_nonneg
    intro i _
    split
    · exact mul_nonneg (hI _ _) (hI _ _)
    · exact zero_le_one
  · split <;> positivity

private theorem rvf_kd_list_eq (S : Setup P) (A : ℕ) (l : List (State W)) :
    factorProd (fun _ => factor G q A) (labelList S.label S.init l) =
      ∏ k ∈ range l.length, factor G q A (S.label k (S.at' l k) (S.at' l (k+1))) := by
  have aux (ls : List (Label W)) : factorProd (fun _ => factor G q A) ls =
      (ls.map (factor G q A)).prod := by
    unfold factorProd
    induction ls using List.reverseRecOn with
    | nil => rfl
    | append_singleton ls x ih =>
      simp only [List.mapIdx_concat, List.map_append, List.map_singleton, List.prod_append, ih]
  rw [aux, labelList, List.map_map, ← List.prod_toFinset _ List.nodup_range, List.toFinset_range]
  rfl

private theorem rvf_factorProd_bound (S : Setup P) (I : Finset W) (hI : ∀ i, Disjoint (S.Y i) I)
    (hq : 4 ≤ q) (A : ℕ) (hA : 2 ≤ A) {τ : ℕ} {l : List (State W)}
    (hl : l ∈ S.chain.runs 0 τ S.init) :
    factorProd (fun _ => factor G q A) (labelList S.label S.init l) ≤
      (∏ i : Fin S.m, if 127 < (S.zA i).card + (S.zB i).card ∧ S.tC + i.val < τ
        then omega G (S.Y i) (S.zA i, S.zB i) else 1) *
      (if S.tD < τ then (cv q)^S.m' else 1) *
      (2/(A : ℝ)) ^ ((vis S.a S.b S.X ∩ I) \ vis S.a S.b ((S.at' l τ).1)).card := by
  let N (k : ℕ) := ((vis S.a S.b S.X ∩ I) \ vis S.a S.b (S.at' l k).1).card
  let F (k : ℕ) := factor G q A (S.label k (S.at' l k) (S.at' l (k+1)))
  have aux (n : ℕ) (hn : n ≤ τ) : ∃ d : ℕ, N n ≤ d ∧
      ∏ k ∈ range n, F k = (∏ k ∈ range n, stageCost S k) * (2/(A : ℝ)) ^ d := by
    induction n with
    | zero =>
      refine ⟨0, ?_, by simp⟩
      change ((vis S.a S.b S.X ∩ I) \ vis S.a S.b S.X).card ≤ 0
      rw [sdiff_eq_empty_iff_subset.mpr inter_subset_left]
      simp
    | succ n ih =>
      obtain ⟨d, hd, he⟩ := ih (by omega)
      have ht := S.chain.step_mem hl (j := n) (by omega)
      rw [zero_add] at ht
      obtain ⟨b,hb,hN⟩ := factor_step S I hI hq A (s := S.at' l n) (t := S.at' l (n+1)) ht
      refine ⟨d+b, hN.trans (Nat.add_le_add_right hd b), ?_⟩
      rw [prod_range_succ, he, prod_range_succ, pow_add, show F n = _ from hb]
      exact mul_mul_mul_comm _ _ _ _
  obtain ⟨d, hd, he⟩ := aux τ le_rfl
  rw [rvf_kd_list_eq, S.chain.length_of_mem_runs hl, ← rvf_kd_prod]
  refine he.le.trans (mul_le_mul_of_nonneg_left ?_ (rvf_kd_stage_nonneg S hq _))
  exact pow_le_pow_of_le_one (by positivity) (div_le_one_of_le₀ (by exact_mod_cast hA)
    (by positivity)) hd

/-! ### Singletons only lose users along the route -/

omit [Fintype W] in
private lemma rvf_rec_visible {z : W → ℕ} {v w : W} {c a b : ℕ} (hc : ¬ (c = a ∨ c = b))
    (hw : recolor z v c w = a ∨ recolor z v c w = b) : z w = a ∨ z w = b := by
  by_cases h : w = v
  · subst h
    simp only [recolor, Function.update_self] at hw
    exact absurd hw hc
  · simpa only [recolor, Function.update_of_ne h] using hw

private lemma rvf_step_visible (S : Setup P) {st t : State W} {k : ℕ}
    (ht : t ∈ S.opts k st) {w : W} (hY : ∀ i, w ∉ S.Y i)
    (hw : t.1 w = S.a ∨ t.1 w = S.b) : st.1 w = S.a ∨ st.1 w = S.b := by
  unfold Setup.opts at ht
  split_ifs at ht
  · obtain ⟨c, hc, rfl⟩ := mem_image.mp ht
    refine rvf_rec_visible ?_ hw
    unfold clearChoices at hc
    simp only [mem_sdiff, mem_union, mem_insert, mem_singleton] at hc
    tauto
  · obtain ⟨c, hc, rfl⟩ := mem_image.mp ht
    refine rvf_rec_visible ?_ hw
    simp only [mem_sdiff, mem_insert, mem_singleton] at hc
    tauto
  · obtain ⟨z, hz, rfl⟩ := mem_image.mp ht
    rw [← (mem_filter.mp hz).2.1 w (hY _)]
    exact hw
  · rwa [mem_singleton.mp ht] at hw
  · obtain ⟨v, -, rfl⟩ := mem_image.mp ht
    exact hw
  · obtain ⟨c, hc, rfl⟩ := mem_image.mp ht
    refine rvf_rec_visible ?_ hw
    simp only [mem_sdiff, mem_union, mem_insert, mem_singleton] at hc
    tauto
  · rwa [mem_singleton.mp ht] at hw
  · rw [mem_singleton.mp ht] at hw
    have hdy : ∀ i, w ∉ S.DY i := fun i => hY (S.don i)
    simp only [Setup.replace] at hw
    rw [if_neg (hdy _)] at hw
    exact hw
  · rwa [mem_singleton.mp ht] at hw

private theorem rvf_singleton_visible (S : Setup P) {τ : ℕ} {l : List (State W)}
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
      exact ih (by omega)
        (mem_filter.mpr ⟨mem_univ _, rvf_step_visible S hs hY (mem_filter.mp hw).2⟩)
  exact h _ le_rfl

end Prod

/-! ### Reading the record weight (from `KeyFactor`) -/

private theorem rvf_supp_valid (E : Explorer G q) {X : W → ℕ} (hX : X ∈ Ω G (unifList q))
    (Y : Finset W) : ValidSupp G Y (isup E Y X) := by
  have h := (mem_filter.mp hX).2
  refine ⟨filter_subset _ _, filter_subset _ _, disjoint_left.mpr ?_, ?_, ?_⟩
  · intro v ha hb
    exact E.ne ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
  · intro v hv w hw hvw
    exact h v w hvw ((mem_filter.mp hv).2.trans (mem_filter.mp hw).2.symm)
  · intro v hv w hw hvw
    exact h v w hvw ((mem_filter.mp hv).2.trans (mem_filter.mp hw).2.symm)

/-- The original users of a block outside the islands that are invisible at `y`. -/
private def rvf_lost (E : Explorer G q) (X y : W → ℕ) (β : Fin E.F.N ⊕ W) : Finset W :=
  (E.usersIn X β ∩ E.F.S) \ vis E.a E.b y

private theorem rvf_sat_single (E : Explorer G q) (i : Fin E.F.N) :
    E.sat i ⊆ E.F.S := fun _ h => (mem_filter.mp (mem_filter.mp h).1).1

private theorem rvf_read_sat (E : Explorer G q) (A : ℕ) {X y : W → ℕ}
    (hv : ∀ w ∈ E.F.S, w ∈ vis E.a E.b y → w ∈ vis E.a E.b X) (i : Fin E.F.N) :
    satW A E.a E.b (E.sat i) (E.label X (.inl i)) y =
      (2 / (A : ℝ)) ^ (rvf_lost E X y (.inl i)).card := by
  have he : E.usersIn X (.inl i) ∩ E.sat i = E.usersIn X (.inl i) ∩ E.F.S := by
    ext w
    simp only [mem_inter]
    refine and_congr_right fun hw => ⟨fun h => rvf_sat_single E i h, fun h => ?_⟩
    exact (mem_union.mp (mem_filter.mp hw).1).resolve_left
      (fun hi => disjoint_left.mp (E.F.singles i) hi h)
  unfold satW
  rw [E.rows_label, if_pos, he]
  · rfl
  · intro w hw
    obtain ⟨hy, hs⟩ := mem_inter.mp hw
    exact mem_filter.mpr
      ⟨mem_union_right _ hs, (mem_filter.mp (hv w (rvf_sat_single E i hs) hy)).2⟩

private theorem rvf_read_sgl (E : Explorer G q) (A : ℕ) {X y : W → ℕ}
    (hv : ∀ w ∈ E.F.S, w ∈ vis E.a E.b y → w ∈ vis E.a E.b X)
    (w : W) (hw : Sum.inr w ∈ E.coreBlocks) :
    sglW A E.a E.b w (E.label X (.inr w)) y =
      (2 / (A : ℝ)) ^ (rvf_lost E X y (.inr w)).card := by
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
  unfold rvf_lost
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

private theorem rvf_disc_weight {E : Explorer G q} (S : Setup E.F.routePartition)
    (hS : S.Valid) (τ : ℕ) :
    (∏ i : Fin S.m, if ∃ d : Fin S.m', S.don d = i ∧ S.tD < τ then cv q else 1) =
      if S.tD < τ then (cv q)^S.m' else 1 := by
  by_cases ht : S.tD < τ
  · rw [if_pos ht, ← prod_filter]
    have hf : univ.filter (fun i => ∃ d, S.don d = i ∧ S.tD < τ) = univ.image S.don := by
      ext i
      simp [ht]
    rw [hf, prod_const, card_image_of_injective _ hS.don_inj, card_univ, Fintype.card_fin]
  · simp [ht]

private theorem rvf_map_cost {α β γ : Type*} (f : α → β) (g : α → γ) (h : β × γ → ℝ)
    (l : List α) :
    (((l.map f).zip (l.map g)).map h).prod = (l.map fun i => h (f i, g i)).prod := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.zip_cons_cons, List.prod_cons, ih]

private theorem rvf_disc_prod (E : Explorer G q) (X : W → ℕ) (j : W)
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
      exact ⟨e.symm u, mem_univ _,
        congrArg Sum.inl (congrArg Subtype.val (e.apply_symm_apply u))⟩
    · cases (mem_filter.mp hi).2
  · intros
    rfl

private theorem rvf_lost_bound (E : Explorer G q) (X y : W → ℕ) {j : W} (hj : j ∈ E.core)
    (af : ℝ) (r t : Finset W) (hr : r ⊆ E.VH X j af) (ht : t ⊆ E.H \ E.VH X j af)
    (hr' : r ⊆ vis E.a E.b X) (ht' : t ⊆ vis E.a E.b X) :
    (∑ β ∈ E.U X j, (rvf_lost E X y β).card) +
        (r \ vis E.a E.b y).card + (t \ vis E.a E.b y).card ≤
      ((vis E.a E.b X ∩ E.F.S) \ vis E.a E.b y).card := by
  have hcore : ∀ β ∈ E.U X j, β ∈ E.coreBlocks :=
    fun β h => E.found_core X hj β (List.mem_toFinset.mp h)
  have hsub : ∀ β, rvf_lost E X y β ⊆ E.bset β :=
    fun _ _ hw => (mem_filter.mp (mem_inter.mp (mem_sdiff.mp hw).1).1).1
  have hdis : (↑(E.U X j) : Set (Fin E.F.N ⊕ W)).PairwiseDisjoint (rvf_lost E X y) := by
    intro i hi k hk hik
    exact (E.bset_disjoint (hcore i hi) (hcore k hk) hik).mono (hsub i) (hsub k)
  let B := (E.U X j).biUnion (rvf_lost E X y)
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
      exact mem_sdiff.mpr
        ⟨mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2⟩, hs⟩, hv⟩
    · exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨hr' (mem_sdiff.mp hw).1,
          (mem_sdiff.mp (hR hw)).1⟩, (mem_sdiff.mp hw).2⟩
  · exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨ht' (mem_sdiff.mp hu).1,
        (mem_sdiff.mp (hT hu)).1⟩, (mem_sdiff.mp hu).2⟩

/-- The rows of a support read from `X` are users of `X` in the rows. -/
private theorem rvf_rows_isup (E : Explorer G q) (Y : Finset W) (X : W → ℕ) :
    rows (isup E Y X) ⊆ Y ∩ vis E.a E.b X := by
  intro v hv
  simp only [rows, isup, mem_union, mem_filter] at hv
  simp only [mem_inter, vis, mem_filter, mem_univ, true_and]
  tauto

end Helpers

variable {W : Type u} [Fintype W] [LinearOrder W] {G : SimpleGraph W} [DecidableRel G.Adj]
  {q : ℕ} {E : Explorer G q} {K : Constants} {j : W} {L : ℕ}

local notation "Sof" s => setupOf E K.af j (Prod.fst s) (Prod.fst (Prod.snd s)) (Prod.snd (Prod.snd s))

/-- The flag of the `k`-th discovered island in the record is its route flag. -/
private theorem rvf_nodeFlag (s : Source W) (l : List (State W)) (τ : ℕ)
    (k : Fin (Sof s).m) :
    nodeFlag E K.af j s l τ (Sum.inl (discIdx E s.1 j k)) = islFlag (Sof s) l τ k := by
  have hm : discIdx E s.1 j k ∈ disc E s.1 j := (disc E s.1 j).orderEmbOfFin_mem rfl k
  simp only [nodeFlag, dif_pos hm]
  congr 1
  apply ((disc E s.1 j).orderIsoOfFin rfl).symm_apply_eq.mpr
  exact Subtype.ext (Finset.coe_orderIsoOfFin_apply _ _ _).symm

private theorem rvf_flip_vis (a b : ℕ) (T : Finset W) (x : W → ℕ) :
    vis a b (pairFlip a b T x) = vis a b x := by
  ext w
  simp only [vis, mem_filter, mem_univ, true_and]
  by_cases h : w ∈ T
  · rw [pairFlip_of_mem h, Equiv.swap_apply_eq_iff, Equiv.swap_apply_eq_iff,
      Equiv.swap_apply_left, Equiv.swap_apply_right, or_comm]
  · rw [pairFlip_of_not_mem h]

/-- The comparison at any colouring `y` with the visible users of the run at time `τ`
whose island readings are the stage costs. -/
private theorem rvf_main (hR : Regime E K L) (hj : j ∈ E.core) {s : Source W}
    (hok : SrcOK E K j L s) {τ : ℕ} {l : List (State W)}
    (hl : l ∈ (Sof s).chain.runs 0 τ (Sof s).init) (second : Bool) (y : W → ℕ)
    (hvis : vis E.a E.b y = vis E.a E.b ((Sof s).at' l τ).1)
    (hisl : ∀ k : Fin (Sof s).m,
      islandF G q E.a E.b ((Sof s).Y k) ((Sof s).zA k, (Sof s).zB k) y
          (islFlag (Sof s) l τ k) =
        (if 127 < ((Sof s).zA k).card + ((Sof s).zB k).card ∧ (Sof s).tC + k.val < τ
          then omega G ((Sof s).Y k) ((Sof s).zA k, (Sof s).zB k) else 1) *
        (if ∃ d : Fin (Sof s).m', (Sof s).don d = k ∧ (Sof s).tD < τ then cv q else 1)) :
    factorProd (fun _ => factor G q ⌊K.af * q⌋₊) (labelList (Sof s).label (Sof s).init l) ≤
      keyWeight E ⌊K.af * q⌋₊ y (keyOf E K.af j s l τ second) := by
  have hq : 4 ≤ q := by have := hR.q10; omega
  have hA : 2 ≤ ⌊K.af * q⌋₊ := by
    have h := (setupOf_numeric hR.choice hok.good hok.tree hok.forbid
      (by have := hR.q10; omega) hR.small).bsmall
    omega
  generalize ⌊K.af * q⌋₊ = A at hA ⊢
  have hS : (Sof s).Valid := setupOf_valid _ hok.good.proper hR.aq hR.bq hok.tree
  have hI : ∀ i, Disjoint ((Sof s).Y i) E.F.S := fun i => by
    rw [show (Sof s).Y i = E.F.Y (discIdx E s.1 j i) from setupOf_Y _ _ _ _ _ _ _]
    exact E.F.singles _
  have hfp := rvf_factorProd_bound (Sof s) E.F.S hI hq A hA hl
  have hhid : ((vis (Sof s).a (Sof s).b (Sof s).X ∩ E.F.S) \
      vis (Sof s).a (Sof s).b ((Sof s).at' l τ).1) =
      (vis E.a E.b s.1 ∩ E.F.S) \ vis E.a E.b y := by
    show (vis E.a E.b s.1 ∩ E.F.S) \ vis E.a E.b ((Sof s).at' l τ).1 = _
    rw [hvis]
  rw [hhid] at hfp
  have hv : ∀ w ∈ E.F.S, w ∈ vis E.a E.b y → w ∈ vis E.a E.b s.1 := by
    intro w hw hwy
    rw [hvis] at hwy
    exact rvf_singleton_visible (Sof s) hl (fun i hi => disjoint_left.mp (hI i) hi hw) hwy
  -- the record weight as a product over the discovered blocks
  have hkw : keyWeight E A y (keyOf E K.af j s l τ second) =
      (∏ β ∈ E.U s.1 j, rawF E A y β (E.label s.1 β) (nodeFlag E K.af j s l τ β)) *
      (2 / (A : ℝ)) ^ (rows (isup E (E.H0 s.1 j K.af) s.1) \ vis E.a E.b y).card *
      (2 / (A : ℝ)) ^ (rows (keyOf E K.af j s l τ second).h1 \ vis E.a E.b y).card := by
    unfold keyWeight
    congr 2
    rw [Explorer.U, List.prod_toFinset _ (E.found_nodup _ _)]
    exact rvf_map_cost (fun β => (β, E.label s.1 β)) (nodeFlag E K.af j s l τ)
      (fun p => rawF E A y p.1.1 p.1.2 p.2) (E.found s.1 j)
  -- each block: its island reading times `(2/A)` per lost user
  let g : Fin E.F.N ⊕ W → ℝ := Sum.elim (fun i => islandF G q E.a E.b (E.F.Y i)
      ((E.label s.1 (Sum.inl i)).1 ∩ E.F.Y i, (E.label s.1 (Sum.inl i)).2 ∩ E.F.Y i) y
      (nodeFlag E K.af j s l τ (Sum.inl i))) (fun _ => 1)
  have hβ : ∀ β ∈ E.U s.1 j, rawF E A y β (E.label s.1 β) (nodeFlag E K.af j s l τ β) =
      g β * (2 / (A : ℝ)) ^ (rvf_lost E s.1 y β).card := by
    rintro (i | w) hβ
    · have hvs : ValidSupp G (E.sb i) (E.label s.1 (Sum.inl i)) :=
        rvf_supp_valid E hok.good.proper (E.sb i)
      simp only [rawF]
      rw [if_pos hvs, rvf_read_sat E A hv i]
      rfl
    · have hc := E.found_core s.1 hj _ (List.mem_toFinset.mp hβ)
      simp only [rawF, nodeFlag, ↓reduceIte]
      rw [rvf_read_sgl E A hv w hc]
      exact (one_mul _).symm
  have hU : ∏ β ∈ E.U s.1 j, rawF E A y β (E.label s.1 β) (nodeFlag E K.af j s l τ β) =
      (∏ β ∈ E.U s.1 j, g β) *
        (2 / (A : ℝ)) ^ (∑ β ∈ E.U s.1 j, (rvf_lost E s.1 y β).card) := by
    rw [prod_congr rfl hβ, prod_mul_distrib, prod_pow_eq_pow_sum]
  have hk : ∀ k : Fin (Sof s).m, g (Sum.inl (discIdx E s.1 j k)) =
      (if 127 < ((Sof s).zA k).card + ((Sof s).zB k).card ∧ (Sof s).tC + k.val < τ
        then omega G ((Sof s).Y k) ((Sof s).zA k, (Sof s).zB k) else 1) *
      (if ∃ d : Fin (Sof s).m', (Sof s).don d = k ∧ (Sof s).tD < τ then cv q else 1) := by
    intro k
    rw [← hisl k]
    have hY : (Sof s).Y k = E.F.Y (discIdx E s.1 j k) := setupOf_Y _ _ _ _ _ _ _
    have hzA : (Sof s).zA k =
        (E.label s.1 (Sum.inl (discIdx E s.1 j k))).1 ∩ E.F.Y (discIdx E s.1 j k) := by
      unfold Setup.zA
      rw [hY]
      ext v
      simp only [Explorer.label, Explorer.bset, Explorer.sb, mem_filter, mem_inter, mem_union]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨Or.inl h1, h2⟩, h1⟩
      · rintro ⟨⟨-, h2⟩, h1⟩; exact ⟨h1, h2⟩
    have hzB : (Sof s).zB k =
        (E.label s.1 (Sum.inl (discIdx E s.1 j k))).2 ∩ E.F.Y (discIdx E s.1 j k) := by
      unfold Setup.zB
      rw [hY]
      ext v
      simp only [Explorer.label, Explorer.bset, Explorer.sb, mem_filter, mem_inter, mem_union]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨Or.inl h1, h2⟩, h1⟩
      · rintro ⟨⟨-, h2⟩, h1⟩; exact ⟨h1, h2⟩
    rw [hzA, hzB, hY, ← rvf_nodeFlag]
    rfl
  have hg : ∏ β ∈ E.U s.1 j, g β =
      (∏ i : Fin (Sof s).m, if 127 < ((Sof s).zA i).card + ((Sof s).zB i).card ∧
          (Sof s).tC + i.val < τ
        then omega G ((Sof s).Y i) ((Sof s).zA i, (Sof s).zB i) else 1) *
      (if (Sof s).tD < τ then (cv q)^(Sof s).m' else 1) := by
    calc ∏ β ∈ E.U s.1 j, g β
        = ∏ k : Fin (Sof s).m, g (Sum.inl (discIdx E s.1 j k)) :=
          rvf_disc_prod E s.1 j g (fun _ => rfl)
      _ = ∏ k : Fin (Sof s).m,
          ((if 127 < ((Sof s).zA k).card + ((Sof s).zB k).card ∧ (Sof s).tC + k.val < τ
            then omega G ((Sof s).Y k) ((Sof s).zA k, (Sof s).zB k) else 1) *
          (if ∃ d : Fin (Sof s).m', (Sof s).don d = k ∧ (Sof s).tD < τ then cv q else 1)) :=
          prod_congr rfl fun k _ => hk k
      _ = _ := by rw [prod_mul_distrib, rvf_disc_weight (Sof s) hS τ]
  -- the invisible users of the record are invisible original users outside the islands
  have hr : rows (isup E (E.H0 s.1 j K.af) s.1) ⊆ E.VH s.1 j K.af := fun v hv =>
    (mem_filter.mp (mem_inter.mp (rvf_rows_isup E _ _ hv)).1).1
  have hr' : rows (isup E (E.H0 s.1 j K.af) s.1) ⊆ vis E.a E.b s.1 := fun v hv =>
    (mem_inter.mp (rvf_rows_isup E _ _ hv)).2
  have ht : rows (keyOf E K.af j s l τ second).h1 ⊆ E.H \ E.VH s.1 j K.af ∧
      rows (keyOf E K.af j s l τ second).h1 ⊆ vis E.a E.b s.1 := by
    simp only [keyOf]
    split_ifs
    · exact ⟨fun v hv => (mem_filter.mp (mem_inter.mp (rvf_rows_isup E _ _ hv)).1).1,
        fun v hv => (mem_inter.mp (rvf_rows_isup E _ _ hv)).2⟩
    · simp [rows]
  have hlb := rvf_lost_bound E s.1 y hj K.af _ _ hr ht.1 hr' ht.2
  have hc0 : (0 : ℝ) ≤ 2 / A := by positivity
  have hc1 : 2 / (A : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hA) (by positivity)
  have hΩ : 0 ≤ (∏ i : Fin (Sof s).m, if 127 < ((Sof s).zA i).card + ((Sof s).zB i).card ∧
          (Sof s).tC + i.val < τ
        then omega G ((Sof s).Y i) ((Sof s).zA i, (Sof s).zB i) else 1) *
      (if (Sof s).tD < τ then (cv q)^(Sof s).m' else 1) := by
    rw [← rvf_kd_prod]
    exact rvf_kd_stage_nonneg _ hq τ
  rw [hkw, hU, hg]
  refine hfp.trans (le_of_le_of_eq
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hc0 hc1 hlb) hΩ) ?_)
  rw [pow_add, pow_add]
  ring

/-- The label factors of a first-half visit are dominated by the record weight. -/
theorem factor_first (hR : Regime E K L) (hj : j ∈ E.core) {s : Source W}
    (hok : SrcOK E K j L s) {τ : ℕ} {l : List (State W)}
    (hl : l ∈ (Sof s).chain.runs 0 τ (Sof s).init) :
    factorProd (fun _ => factor G q ⌊K.af * q⌋₊) (labelList (Sof s).label (Sof s).init l) ≤
      keyWeight E ⌊K.af * q⌋₊ ((Sof s).at' l τ).1 (keyOf E K.af j s l τ false) := by
  have hS : (Sof s).Valid := setupOf_valid _ hok.good.proper hR.aq hR.bq hok.tree
  exact rvf_main hR hj hok hl false _ rfl (fun k => islandF_run (Sof s) hS hl k)

set_option linter.unusedVariables false in
/-- The label factors of a second-half visit are dominated by the record weight. -/
theorem factor_second (hR : Regime E K L) (hj : j ∈ E.core) {s : Source W}
    (hok : SrcOK E K j L s) {τ : ℕ} {l : List (State W)}
    (hl : l ∈ (Sof s).chain.runs 0 τ (Sof s).init) (hτ : (Sof s).nB ≤ τ) :
    factorProd (fun _ => factor G q ⌊K.af * q⌋₊) (labelList (Sof s).label (Sof s).init l) ≤
      keyWeight E ⌊K.af * q⌋₊ ((Sof s).secondAt l τ) (keyOf E K.af j s l τ true) := by
  have hS : (Sof s).Valid := setupOf_valid _ hok.good.proper hR.aq hR.bq hok.tree
  exact rvf_main hR hj hok hl true _
    (rvf_flip_vis E.a E.b ((Sof s).trackedAt l τ) ((Sof s).at' l τ).1)
    (fun k => islandF_second (Sof s) hS hl k)

end Endpoint.External.RouteVisitsFactor
