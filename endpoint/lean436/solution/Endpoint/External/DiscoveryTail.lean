import Endpoint.External.DiscoveryJoint

/-! # Lemma `explore:tail`

The `ν`-mass of the marked colourings (`X_j ∈ p`) violating any of
`W ≤ L`, `Ψ ≤ C_3 L`, `|H_0| + Σ_{i ∈ U} T_i / q ≤ C_4 L` (`eq:good`) is at most
`C_2 2^{-L} + ε`, where `ε` bounds `‖ν'_p - ν‖₁` for the subprobability `ν'_p`
of `eq:support`.

Proof: `Endpoint.Explore.tail65` with the growth `growth` of the discovery
records (`DiscoveryGrowth`), the record map `fullRecord`, the joint bound
`joint_record` (from `eq:support`), and the two exterior scores of a record
(`scoreF`): the shadow `A_β(V_β^*; ·)` of the undiscovered islands, recomputed
from the record (`VstarRec`), and `h_s 1_{X_s ∈ p}` on `H`, with
`h_s = 1_{s ∈ V_H} + d_U(s)/q` recomputed from the record. Their exponential
excesses are at most `3 D_0 B_1 W` (`explore:tested`, `eq:moment`,
`Endpoint.Explore.tested_shadow`) and `2 e² C_H (2 + 2/a) W`
(`explore:leaves`, `Endpoint.Explore.singleton_exp`).
-/

open Finset ColoringFiveQuarters

namespace Endpoint.External.Discovery

open Endpoint.External.Fine Endpoint.Explore

variable {W : Type*} [Fintype W] [DecidableEq W]

namespace Explorer

variable {G : SimpleGraph W} [DecidableRel G.Adj] {q : ℕ} (E : Explorer G q)

/-- `V_H` recomputed from a record. -/
noncomputable def VHRec (af : ℝ) (r : Record E.F.N W) : Finset W :=
  E.H.filter fun s => (∃ v ∈ E.RURec r, G.Adj v s) ∨ af * q / 2 < degIn G (E.IURec r) s

/-- `h_s` recomputed from a record. -/
noncomputable def hvalRec (af : ℝ) (r : Record E.F.N W) (s : W) : ℝ :=
  (if s ∈ E.VHRec af r then 1 else 0) + (degIn G (E.IURec r) s : ℝ) / q

/-- The two exterior scores of a record: `false` the shadow, `true` the singleton term. -/
noncomputable def scoreF (af : ℝ) (r : Record E.F.N W) :
    Bool → Fin E.F.N ⊕ W → Finset W × Finset W → ℝ
  | false, Sum.inl i, z => ∑ u ∈ rows z, shadow (nonnb G (E.F.Y i)) (E.VstarRec r (Sum.inl i)) u
  | false, Sum.inr _, _ => 0
  | true, Sum.inl _, _ => 0
  | true, Sum.inr s, z => if (rows z).Nonempty then E.hvalRec af r s else 0

variable {E}

/-- With the core records fixed, the set `V_H` is determined. -/
theorem VH_eq_rec (X : W → ℕ) {j : W} (hj : j ∈ E.core) (af : ℝ) :
    E.VH X j af = E.VHRec af (E.fullRecord X j) := by
  unfold VH VHRec dU
  rw [E.RU_eq_rec X hj, E.IU_eq_rec X j]

theorem scoreF_nonneg (af : ℝ) (r : Record E.F.N W) (b : Bool)
    (β : Fin E.F.N ⊕ W) (z : Finset W × Finset W) : 0 ≤ E.scoreF af r b β z := by
  rcases b with _ | _ <;> rcases β with i | s
  · exact sum_nonneg fun u _ => shadow_nonneg _ _ _
  · exact le_rfl
  · exact le_rfl
  · simp only [scoreF]
    split_ifs
    · unfold hvalRec
      have : (0 : ℝ) ≤ (degIn G (E.IURec r) s : ℝ) / q := by positivity
      split_ifs <;> linarith
    · exact le_rfl

private lemma nodes_fst (X : W → ℕ) (j : W) :
    ((E.fullRecord X j).nodes.map Prod.fst).toFinset = E.U X j := by
  simp [fullRecord, U, List.map_map, Function.comp_def]

private lemma Ψ_eq (X : W → ℕ) (j : W) :
    E.Ψ X j = ∑ i ∈ univ.filter (fun i => Sum.inl i ∉ E.U X j),
      E.A (Sum.inl i) (E.Vstar X j (Sum.inl i)) X := by
  unfold Ψ
  have hset : E.coreBlocks \ E.U X j =
      (univ.filter (fun i => Sum.inl i ∉ E.U X j)).disjSum
        ((E.O ∪ E.Jexc).filter (fun v => Sum.inr v ∉ E.U X j)) := by
    ext β
    rcases β with i | v <;> simp [coreBlocks]
  rw [hset, sum_disjSum]
  have h0 : ∀ v, E.A (Sum.inr v) (E.Vstar X j (Sum.inr v)) X = 0 := by
    intro v
    simp [A, isl]
  simp only [h0, sum_const_zero, add_zero]

private lemma hvalRec_eq (X : W → ℕ) {j : W} (hj : j ∈ E.core) (af : ℝ) (s : W) :
    E.hvalRec af (E.fullRecord X j) s = E.hval X j af s := by
  unfold hvalRec hval dU
  rw [E.VH_eq_rec X hj, E.IU_eq_rec X j]

/-- The first score of the record of `X` is the exterior shadow `Ψ`. -/
theorem score_shadow {j : W} (hj : j ∈ E.core) (af : ℝ) (X : W → ℕ) :
    score (E.ext (E.fullRecord X j)) E.extLabel (E.scoreF af (E.fullRecord X j) false) X =
      E.Ψ X j := by
  rw [Ψ_eq]
  unfold score ext
  rw [sum_disjSum]
  simp only [scoreF, sum_const_zero, add_zero]
  rw [nodes_fst]
  refine sum_congr rfl fun i _ => ?_
  rw [A_eq_rows, Vstar_eq_rec]
  rfl

/-- The second score of the record of `X` is `|H_0| + Σ_{i ∈ U} T_i / q`. -/
theorem score_leaves {j : W} (hj : j ∈ E.core) (af : ℝ) (X : W → ℕ) :
    score (E.ext (E.fullRecord X j)) E.extLabel (E.scoreF af (E.fullRecord X j) true) X =
      E.leafSum X j af := by
  rw [leafSum_eq, sum_filter]
  unfold score ext
  rw [sum_disjSum]
  simp only [scoreF, sum_const_zero, zero_add]
  refine sum_congr rfl fun s _ => ?_
  have hrows : (rows (E.extLabel (Sum.inr s) X)).Nonempty ↔ E.IsUser X s := by
    constructor
    · rintro ⟨x, hx⟩
      simp only [rows, extLabel, mem_union, mem_filter, mem_singleton] at hx
      rcases hx with ⟨rfl, h⟩ | ⟨rfl, h⟩
      exacts [Or.inl h, Or.inr h]
    · intro h
      refine ⟨s, ?_⟩
      simp only [rows, extLabel, mem_union, mem_filter, mem_singleton, true_and]
      exact h
  by_cases hu : E.IsUser X s
  · rw [if_pos (hrows.mpr hu), if_pos hu, hvalRec_eq X hj]
  · rw [if_neg (mt hrows.mp hu), if_neg hu]

private lemma hit_inter {C D : ℝ} (Y : Finset W) (i : W) :
    hit (fun z => D * islandWeight G q C Y z) (fun z => rows z ∩ Y) 1 i =
      D * hit (islandWeight G q C Y) rows 1 i := by
  unfold hit
  rw [mul_sum, sum_filter, sum_filter]
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : islandWeight G q C Y z = 0
  · simp [hz]
  · obtain ⟨h1, h2, -⟩ := islandWeight_support hz
    have hsub : rows z ∩ Y = rows z := inter_eq_left.mpr (union_subset h1 h2)
    simp only [hsub]
    split_ifs <;> ring

private lemma island_two (i : Fin E.F.N) : (E.F.Y i).card ≤ 2 * q := by
  have h1 := E.F.size_hi i
  have h2 := E.F.ηsmall
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have : ((E.F.Y i).card : ℝ) ≤ 2 * q := by nlinarith
  exact_mod_cast this

/-- The exterior islands: excess at most `3 D_0 B_1 W` (`explore:tested`, `eq:moment`). -/
theorem excess_shadow {K : Constants} (hK : Choice E K) {j : W} (hj : j ∈ E.core)
    {X : W → ℕ} (hX : X ∈ E.marked j) :
    ∑ β ∈ E.ext (E.fullRecord X j), ∑ z, E.extWeight K β z *
        (Real.exp (E.scoreF K.af (E.fullRecord X j) false β z) - 1) ≤
      (3 * K.D0 * momentB K.Crel 1) * (E.fullRecord X j).total := by
  have hXu : E.IsUser X j := (mem_filter.mp hX).2
  have hq : 0 < q := by have := E.F.degree j; omega
  unfold ext
  rw [sum_disjSum]
  have h0 : ∑ s ∈ E.H, ∑ z, E.extWeight K (Sum.inr s) z *
      (Real.exp (E.scoreF K.af (E.fullRecord X j) false (Sum.inr s) z) - 1) = 0 := by
    simp [scoreF]
  rw [h0, add_zero]
  have key := tested_shadow (Z := Finset W × Finset W)
    (univ.filter fun i => Sum.inl i ∉ ((E.fullRecord X j).nodes.map Prod.fst).toFinset)
    (fun i => E.F.Y i) (fun i => E.Vstar X j (Sum.inl i))
    (fun i => nonnb G (E.F.Y i)) (E.tested X j) q (E.Wc X j) (K.D0 * momentB K.Crel 1)
    (by have := hK.D0pos; have := momentB_pos hK.Crel 1; positivity) hq
    (E.tested_three X hj hXu hK.lam_le_ξ)
    (fun b _ => inter_subset_left)
    (by
      intro b _ b' _ hne
      exact Disjoint.mono inter_subset_right inter_subset_right (E.sb_disjoint hne))
    (fun b u v h => nonnb_symm.mp h)
    (fun b z => K.D0 * islandWeight G q K.Crel (E.F.Y b) z)
    (fun b z => rows z ∩ E.F.Y b)
    (fun b z => mul_nonneg hK.D0pos.le (islandWeight_nonneg hK.Crel _ _))
    (fun b z => inter_subset_right)
    (by
      intro b _ v _
      rw [hit_inter, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (moment_hit hq hK.Crel (island_two (E := E) b) 1 v) hK.D0pos.le)
  refine le_trans (le_of_eq ?_) (key.trans (le_of_eq ?_))
  · refine sum_congr rfl fun i _ => sum_congr rfl fun z _ => ?_
    simp only [extWeight, scoreF]
    by_cases hz : islandWeight G q K.Crel (E.F.Y i) z = 0
    · simp [hz]
    · obtain ⟨h1, h2, -⟩ := islandWeight_support hz
      have hsub : rows z ∩ E.F.Y i = rows z := inter_eq_left.mpr (union_subset h1 h2)
      rw [hsub, E.Vstar_eq_rec X j]
  · have htot : (E.fullRecord X j).total = E.Wc X j := rfl
    rw [htot]
    ring

/-- The singletons of `H`: excess at most `2 e² C_H (2 + 2/a) W` (`explore:leaves`). -/
theorem excess_leaves {K : Constants} (hK : Choice E K) {j : W} (hj : j ∈ E.core)
    {X : W → ℕ} (hX : X ∈ E.marked j) :
    ∑ β ∈ E.ext (E.fullRecord X j), ∑ z, E.extWeight K β z *
        (Real.exp (E.scoreF K.af (E.fullRecord X j) true β z) - 1) ≤
      K.KH * (E.fullRecord X j).total := by
  have hXu : E.IsUser X j := (mem_filter.mp hX).2
  have hq : 0 < q := by have := E.F.degree j; omega
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  unfold ext
  rw [sum_disjSum]
  have h0 : ∑ i ∈ (univ.filter fun i =>
      Sum.inl i ∉ ((E.fullRecord X j).nodes.map Prod.fst).toFinset), ∑ z,
      E.extWeight K (Sum.inl i) z *
        (Real.exp (E.scoreF K.af (E.fullRecord X j) true (Sum.inl i) z) - 1) = 0 := by
    simp [scoreF]
  rw [h0, zero_add]
  have hs : ∀ s ∈ E.H, ∑ z, E.extWeight K (Sum.inr s) z *
      (Real.exp (E.scoreF K.af (E.fullRecord X j) true (Sum.inr s) z) - 1) =
      (2 * (K.CH / q)) * (Real.exp (E.hval X j K.af s) - 1) := by
    intro s _
    have hterm : ∀ z : Finset W × Finset W, E.extWeight K (Sum.inr s) z *
        (Real.exp (E.scoreF K.af (E.fullRecord X j) true (Sum.inr s) z) - 1) =
        (if z = ({s}, ∅) then K.CH / q * (Real.exp (E.hval X j K.af s) - 1) else 0) +
          (if z = (∅, {s}) then K.CH / q * (Real.exp (E.hval X j K.af s) - 1) else 0) := by
      intro z
      simp only [extWeight, scoreF]
      by_cases h1 : z = (∅, ∅)
      · subst h1
        simp [rows]
      · by_cases h2 : z = ({s}, ∅)
        · subst h2
          simp [rows, hvalRec_eq X hj]
        · by_cases h3 : z = (∅, {s})
          · subst h3
            simp [rows, hvalRec_eq X hj]
          · simp [h1, h2, h3]
    rw [sum_congr rfl fun z _ => hterm z, sum_add_distrib]
    simp only [sum_ite_eq', mem_univ, if_true]
    ring
  rw [sum_congr rfl hs]
  have hexp := singleton_exp E.H (E.hval X j K.af) (K.CH / q)
    (by have := hK.CH; positivity)
    (fun s _ => (E.hval_mem X j K.af s).1) (fun s _ => (E.hval_mem X j K.af s).2)
  refine hexp.trans ?_
  have hsum : ∑ s ∈ E.H, E.hval X j K.af s =
      ((E.VH X j K.af).card : ℝ) + (∑ s ∈ E.H, (E.dU X j s : ℝ)) / q := by
    unfold hval
    have hsub : E.VH X j K.af ⊆ E.H := filter_subset _ _
    rw [sum_add_distrib, sum_boole, ← sum_div, filter_mem_eq_inter, inter_eq_right.mpr hsub]
  have hW : (0 : ℝ) ≤ E.Wc X j := Nat.cast_nonneg _
  have hlam1 : E.lam ≤ 1 := hK.lam_le_ξ.trans E.ξlt.le
  have h1 := E.VH_card X hj hXu hK.af
  have h2 := E.dU_sum X hj hXu
  have h2' : (∑ s ∈ E.H, (E.dU X j s : ℝ)) / q / q ≤ E.lam * E.Wc X j := by
    rw [div_div, div_le_iff₀ (by positivity)]
    calc _ ≤ E.lam * q ^ 2 * E.Wc X j := h2
      _ = _ := by ring
  have h3 : 2 * E.lam / K.af ≤ 2 / K.af := div_le_div_of_nonneg_right (by linarith) hK.af.le
  have h4 : (1 + 2 * E.lam / K.af) * E.Wc X j ≤ (1 + 2 / K.af) * E.Wc X j :=
    mul_le_mul_of_nonneg_right (by linarith) hW
  have h5 : E.lam * E.Wc X j ≤ 1 * E.Wc X j := mul_le_mul_of_nonneg_right hlam1 hW
  have hA : ((E.VH X j K.af).card : ℝ) / q + (∑ s ∈ E.H, (E.dU X j s : ℝ)) / q / q ≤
      (2 + 2 / K.af) * E.Wc X j := by
    have e : (2 + 2 / K.af) * E.Wc X j = (1 + 2 / K.af) * E.Wc X j + 1 * E.Wc X j := by ring
    rw [e]
    linarith
  have hCH := hK.CH
  calc (2 * (K.CH / q) * Real.exp 2) * ∑ s ∈ E.H, E.hval X j K.af s
      = (2 * K.CH * Real.exp 2) * (((E.VH X j K.af).card : ℝ) / q +
          (∑ s ∈ E.H, (E.dU X j s : ℝ)) / q / q) := by
        rw [hsum]; ring
    _ ≤ (2 * K.CH * Real.exp 2) * ((2 + 2 / K.af) * E.Wc X j) :=
        mul_le_mul_of_nonneg_left hA (by positivity)
    _ = K.KH * (E.fullRecord X j).total := by
        have htot : (E.fullRecord X j).total = E.Wc X j := rfl
        rw [htot, Constants.KH]
        ring

/-- **Lemma `explore:tail`.** For the fixed pair `p = {a, b}`, exceptional set `J_exc`
and mark `j ∈ 𝒞`, with the constants chosen as in `Choice`, and any `L`, the `ν`-mass
of the colourings with `X_j ∈ p` violating `eq:good` is at most `C_2 2^{-L} + ε`.
The inputs from Section 9 are `eq:support` for `ν'` (`SupportBound`) and
`‖ν' - ν‖₁ ≤ ε`. -/
theorem explore_tail {K : Constants} (hK : Choice E K) {j : W} (hj : j ∈ E.core)
    (ν ν' : (W → ℕ) → ℝ) (ε : ℝ) (hν' : ∀ x, 0 ≤ ν' x)
    (hclose : ∑ x ∈ Ω G (unifList q), |ν x - ν' x| ≤ ε)
    (hsupp : E.SupportBound ν' K.D0 K.Crel K.Clow K.CH) (L : ℕ) :
    ∑ x ∈ E.marked j with
        (L < E.Wc x j ∨ K.C3 * L < E.Ψ x j ∨ K.C4 * L < E.leafSum x j K.af), ν x ≤
      K.C2 E.F.η / 2 ^ L + ε := by
  classical
  -- the layers of the growth contain only complete records at the final index
  have hfin : ∀ r ∈ (E.growth hK j hj).layer (E.nF j), ∃ X ∈ E.marked j, r = E.fullRecord X j := by
    intro r hr
    obtain ⟨X, hX, rfl⟩ := mem_image.mp hr
    refine ⟨X, hX, E.cut_full X j ?_⟩
    exact le_sup (f := fun X => (E.pattern X j).length) hX
  have herr : ∀ S ⊆ E.marked j, ∑ x ∈ S, ν x ≤ (∑ x ∈ S, ν' x) + ε := by
    intro S hS
    have h1 : ∑ x ∈ S, (ν x - ν' x) ≤ ∑ x ∈ S, |ν x - ν' x| :=
      sum_le_sum fun x _ => le_abs_self _
    have h2 : ∑ x ∈ S, |ν x - ν' x| ≤ ∑ x ∈ Ω G (unifList q), |ν x - ν' x| :=
      sum_le_sum_of_subset_of_nonneg (hS.trans (filter_subset _ _)) fun _ _ _ => abs_nonneg _
    rw [sum_sub_distrib] at h1
    linarith
  have hT := tail65 (Ω := E.marked j) (μ := ν') (E.growth hK j hj) (E.nF j) L
    (fun x => E.fullRecord x j) (fun x hx => full_mem j hx) Record.total (E.Bnodes K)
    (Bnodes_nonneg hK)
    (fun r hr => by
      obtain ⟨X, hX, rfl⟩ := hfin r hr
      exact final_cost hK hj hX)
    ν ε (fun x _ => hν' x) herr (fun r => E.ext r) (fun _ => E.extLabel)
    (fun _ => E.extWeight K) (fun _ => extWeight_nonneg hK)
    (fun r hr => by
      obtain ⟨X, hX, rfl⟩ := hfin r hr
      exact joint_record hK hj hν' hsupp hX)
    (fun r => E.scoreF K.af r) (fun r b β z => scoreF_nonneg K.af r b β z)
    (fun b => if b then K.KH else 3 * K.D0 * momentB K.Crel 1)
    (fun b => by
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have := hK.D0pos.le
        have := momentB_pos hK.Crel 1
        positivity
      · simp only [↓reduceIte, Constants.KH]
        have := hK.CH.le
        have := hK.af
        positivity)
    (fun r hr b => by
      obtain ⟨X, hX, rfl⟩ := hfin r hr
      cases b
      · simpa using excess_shadow hK hj hX
      · simpa using excess_leaves hK hj hX)
  have h0 := layer0_sum hK hj (E := E)
  refine le_trans (le_of_eq ?_) (hT.trans ?_)
  · refine sum_congr ?_ fun _ _ => rfl
    have htot : ∀ x, (E.fullRecord x j).total = E.Wc x j := fun _ => rfl
    ext x
    simp only [mem_filter, Bool.exists_bool, ↓reduceIte, Bool.false_eq_true,
      score_shadow hj, score_leaves hj, Constants.C3, Constants.C4, htot]
    exact mem_filter
  · refine add_le_add ?_ le_rfl
    have h2L : (0 : ℝ) < 2 ^ L := by positivity
    rw [div_le_div_iff_of_pos_right h2L]
    show 2 * ∑ r ∈ E.layer j 0, E.cost K r ≤ K.C2 E.F.η
    unfold Constants.C2
    linarith

end Explorer

end Endpoint.External.Discovery
