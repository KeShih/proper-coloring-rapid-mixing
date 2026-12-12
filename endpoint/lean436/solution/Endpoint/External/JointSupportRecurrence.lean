import Endpoint.External.JointSupportClean
import Endpoint.External.JointSupportBiased

set_option maxRecDepth 8192


/-! # The support ratios: `support:recurrence`

A round is a killed singleton sweep followed by one island update
(`roundKernel`); `mRound j` is the subprobability `m_j` after `j` rounds,
`m_0 = ν`. For `E = {Z_i = z_i (i ∈ I)}` (`cyl`) put
`W(E) = ∏_{i ∈ I} D₀ w_i(z_i)` (`Wt`). `Dominated m M` states
`m(E) ≤ M W(E)` for every cylinder (including `I = ∅`, the total mass); the
paper's `M_j` is the least such `M ≥ 1`.

The recurrence is assembled from four contributions of the update at the
islands of `I`, after the sweep (`m̃ = push m sweep`):
* `sweep_cyl`: the sweep preserves island colours, `m̃(E) ≤ m(E)`;
* `held_bound`: skipped rate-one redraws, by `support:sweep`;
* `incidence_bound`: the incidence term, by the exterior degree bound and
  `eq:moment` (sources `j' ∉ I` are added to `E` before using `M`);
* `success_bound`: successful rate-one redraws, by `support:entrance`;
* `biased_bound`: biased redraws, by `support:biased` and `support:fiber`.
-/

open Finset ColoringFiveQuarters

namespace Endpoint.External.JointSupport

noncomputable section

variable {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W} [DecidableRel G.Adj]
  {q : ℕ}

/-- The cylinder `{Z_i = z_i (i ∈ I)}`. -/
def cyl (D : Data G q) (a b : ℕ) (I : Finset (Fin D.F.N)) (z : Fin D.F.N → Finset W × Finset W) :
    Finset (St G q) :=
  univ.filter fun x => ∀ i ∈ I, supp (D.F.Y i) a b x.1 = z i

/-- `W(E) = ∏_{i ∈ I} D₀ w_i(z_i)`. -/
def Wt (D : Data G q) (I : Finset (Fin D.F.N)) (z : Fin D.F.N → Finset W × Finset W) : ℝ :=
  ∏ i ∈ I, D0 D * weight G q (D.F.Y i) (z i)

/-- `m(E) ≤ M W(E)` for every cylinder `E`. -/
def Dominated (D : Data G q) (a b : ℕ) (m : St G q → ℝ) (M : ℝ) : Prop :=
  ∀ (I : Finset (Fin D.F.N)) (z : Fin D.F.N → Finset W × Finset W),
    ∑ x ∈ cyl D a b I z, m x ≤ M * Wt D I z

/-- One round: a killed singleton sweep, then one island update. -/
def roundKernel (D : Data G q) (a b : ℕ) : St G q → St G q → ℝ :=
  kcomp (sweep G q (roundFloor D) (order D)) (update D a b)

/-- `m_j`: the subprobability after `j` rounds, starting from `ν`. -/
def mRound (D : Data G q) (a b : ℕ) (f : (W → ℕ) → ℝ) (j : ℕ) : St G q → ℝ :=
  (fun m => push m (roundKernel D a b))^[j] (nu G q f)

variable (D : Data G q) {a b : ℕ}

/-! ### Helpers -/

omit [Fintype W] [DecidableEq W] in
private theorem supp_congr' {Y : Finset W} {a b : ℕ} {x y : W → ℕ} (h : ∀ v ∈ Y, x v = y v) :
    supp Y a b x = supp Y a b y := by
  unfold supp
  have h1 : Y.filter (fun v => x v = a) = Y.filter (fun v => y v = a) :=
    Finset.filter_congr fun v hv => by rw [h v hv]
  have h2 : Y.filter (fun v => x v = b) = Y.filter (fun v => y v = b) :=
    Finset.filter_congr fun v hv => by rw [h v hv]
  rw [h1, h2]

private theorem mem_cyl' {D : Data G q} {a b : ℕ} {I : Finset (Fin D.F.N)}
    {z : Fin D.F.N → Finset W × Finset W} {x : St G q} :
    x ∈ cyl D a b I z ↔ ∀ i ∈ I, supp (D.F.Y i) a b x.1 = z i := by
  unfold cyl
  simp

private theorem cyl_congr' {D : Data G q} {a b : ℕ} {I : Finset (Fin D.F.N)}
    {z : Fin D.F.N → Finset W × Finset W} {x y : St G q}
    (h : ∀ i ∈ I, ∀ v ∈ D.F.Y i, x.1 v = y.1 v) : x ∈ cyl D a b I z ↔ y ∈ cyl D a b I z := by
  rw [mem_cyl', mem_cyl']
  exact forall₂_congr fun i hi => by rw [supp_congr' (h i hi)]

private theorem sweep_islands' {x y : St G q}
    (h : sweep G q (roundFloor D) (order D) x y ≠ 0) (i : Fin D.F.N) :
    ∀ v ∈ D.F.Y i, y.1 v = x.1 v := by
  intro v hv
  apply sweep_frozen _ _ h v
  unfold order
  rw [Finset.mem_toList]
  exact Finset.disjoint_left.mp (D.F.singles i) hv

private theorem sweep_out' {I : Finset (Fin D.F.N)}
    {z : Fin D.F.N → Finset W × Finset W} {x y : St G q}
    (hx : x ∉ cyl D a b I z) (hy : y ∈ cyl D a b I z) :
    sweep G q (roundFloor D) (order D) x y = 0 := by
  by_contra h
  exact hx ((cyl_congr' fun i _ v hv => sweep_islands' D h i v hv).mp hy)

private theorem cyl_erase_of_agree' {I : Finset (Fin D.F.N)}
    {z : Fin D.F.N → Finset W × Finset W} {i : Fin D.F.N} {x y : St G q}
    (h : ∀ v, v ∉ D.F.Y i → y.1 v = x.1 v) (hy : y ∈ cyl D a b I z) :
    x ∈ cyl D a b (I.erase i) z := by
  rw [mem_cyl'] at hy ⊢
  intro k hk
  have hki : k ≠ i := Finset.ne_of_mem_erase hk
  rw [← hy k (Finset.mem_of_mem_erase hk)]
  exact supp_congr' fun v hv => (h v (Finset.disjoint_left.mp (D.F.disjoint k i hki) hv)).symm

private theorem sweep_nonneg' {m : St G q → ℝ} (hm : ∀ x, 0 ≤ m x) (y : St G q) :
    0 ≤ push m (sweep G q (roundFloor D) (order D)) y :=
  (push_nonneg_mass (sweep_subMarkov _ _) hm).1 y

private theorem dom_nonneg' {m : St G q → ℝ} (hm : ∀ x, 0 ≤ m x) {M : ℝ}
    (hM : Dominated D a b m M) : 0 ≤ M := by
  have h := hM ∅ (fun _ => (∅, ∅))
  have h0 : 0 ≤ ∑ x ∈ cyl D a b ∅ (fun _ => (∅, ∅)), m x := Finset.sum_nonneg fun x _ => hm x
  simp only [Wt, Finset.prod_empty, mul_one] at h
  linarith

private theorem Wt_nonneg' (I : Finset (Fin D.F.N)) (z : Fin D.F.N → Finset W × Finset W) :
    0 ≤ Wt D I z :=
  Finset.prod_nonneg fun _ _ => mul_nonneg (by linarith [(D0_spec D).2]) (weight_nonneg _ _)

private theorem cyl_insert_update' (I : Finset (Fin D.F.N))
    (z : Fin D.F.N → Finset W × Finset W) (j : Fin D.F.N) (u : Finset W × Finset W) :
    cyl D a b (insert j I) (Function.update z j u) =
      (cyl D a b (I.erase j) z).filter fun x => supp (D.F.Y j) a b x.1 = u := by
  ext x
  rw [Finset.mem_filter, mem_cyl', mem_cyl']
  constructor
  · intro h
    refine ⟨fun k hk => ?_, ?_⟩
    · have := h k (Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hk))
      rwa [Function.update_of_ne (Finset.ne_of_mem_erase hk)] at this
    · have := h j (Finset.mem_insert_self j I)
      rwa [Function.update_self] at this
  · rintro ⟨h1, h2⟩ k hk
    by_cases hkj : k = j
    · subst hkj; rw [Function.update_self]; exact h2
    · rw [Function.update_of_ne hkj]
      exact h1 k (Finset.mem_erase.mpr ⟨hkj, (Finset.mem_insert.mp hk).resolve_left hkj⟩)

private theorem Wt_insert_update' (I : Finset (Fin D.F.N))
    (z : Fin D.F.N → Finset W × Finset W) (j : Fin D.F.N) (u : Finset W × Finset W) :
    Wt D (insert j I) (Function.update z j u) =
      D0 D * weight G q (D.F.Y j) u * Wt D (I.erase j) z := by
  unfold Wt
  have hI : insert j I = insert j (I.erase j) := by
    ext k
    simp only [Finset.mem_insert, Finset.mem_erase]
    by_cases hkj : k = j <;> simp [hkj]
  rw [hI, Finset.prod_insert (Finset.notMem_erase j I), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun k hk => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

private theorem Wt_erase' {I : Finset (Fin D.F.N)} (z : Fin D.F.N → Finset W × Finset W)
    {i : Fin D.F.N} (hi : i ∈ I) :
    Wt D I z = D0 D * weight G q (D.F.Y i) (z i) * Wt D (I.erase i) z :=
  (Finset.mul_prod_erase I (fun k => D0 D * weight G q (D.F.Y k) (z k)) hi).symm

private theorem degIn_sum_le' {k : Fin D.F.N} {v : W} (hv : v ∈ D.F.Y k)
    {J : Finset (Fin D.F.N)} (hk : k ∉ J) :
    (∑ j ∈ J, (Fine.degIn G (D.F.Y j) v : ℝ)) ≤ D.F.η * q := by
  have h1 : ∑ j ∈ J, Fine.degIn G (D.F.Y j) v ≤ Fine.degIn G (D.F.Y k)ᶜ v := by
    unfold Fine.degIn
    rw [← Finset.card_biUnion]
    · apply Finset.card_le_card
      intro w hw
      rw [Finset.mem_biUnion] at hw
      obtain ⟨j, hj, hw⟩ := hw
      rw [Finset.mem_inter] at hw ⊢
      refine ⟨hw.1, Finset.mem_compl.mpr fun hwk => ?_⟩
      have hjk : j ≠ k := fun h => hk (h ▸ hj)
      exact Finset.disjoint_left.mp (D.F.disjoint j k hjk) hw.2 hwk
    · intro j1 _ j2 _ hne
      exact Finset.disjoint_of_subset_left Finset.inter_subset_right
        (Finset.disjoint_of_subset_right Finset.inter_subset_right (D.F.disjoint j1 j2 hne))
  have h2 := D.F.exterior k v hv
  have h3 : ((∑ j ∈ J, Fine.degIn G (D.F.Y j) v : ℕ) : ℝ) ≤ Fine.degIn G (D.F.Y k)ᶜ v := by
    exact_mod_cast h1
  push_cast at h3
  linarith

private theorem degIn_eq_sum' (Y : Finset W) (v : W) :
    Fine.degIn G Y v = ∑ y ∈ Y, if G.Adj v y then 1 else 0 := by
  unfold Fine.degIn
  rw [← Finset.card_filter]
  congr 1
  ext y
  simp [SimpleGraph.mem_neighborFinset, and_comm]

private theorem double_count' (i : Fin D.F.N) (J : Finset (Fin D.F.N)) :
    ∑ j ∈ J, ∑ v ∈ D.F.Y j, Fine.degIn G (D.F.Y i) v =
      ∑ y ∈ D.F.Y i, ∑ j ∈ J, Fine.degIn G (D.F.Y j) y := by
  simp only [degIn_eq_sum']
  calc _ = ∑ j ∈ J, ∑ y ∈ D.F.Y i, ∑ v ∈ D.F.Y j, (if G.Adj y v then 1 else 0) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun v _ => ?_
        exact if_congr (G.adj_comm v y) rfl rfl
    _ = _ := Finset.sum_comm

private theorem cross_le' (i : Fin D.F.N) {J : Finset (Fin D.F.N)} (hi : i ∉ J) :
    ∑ j ∈ J, ∑ v ∈ D.F.Y j, (Fine.degIn G (D.F.Y i) v : ℝ) ≤ 2 * D.F.η * (q : ℝ) ^ 2 := by
  have h1 : ∑ j ∈ J, ∑ v ∈ D.F.Y j, (Fine.degIn G (D.F.Y i) v : ℝ) =
      ∑ y ∈ D.F.Y i, ∑ j ∈ J, (Fine.degIn G (D.F.Y j) y : ℝ) := by
    exact_mod_cast double_count' D i J
  rw [h1]
  have h2 : ∑ y ∈ D.F.Y i, ∑ j ∈ J, (Fine.degIn G (D.F.Y j) y : ℝ) ≤
      ∑ _y ∈ D.F.Y i, D.F.η * (q : ℝ) :=
    Finset.sum_le_sum fun y hy => degIn_sum_le' D hy hi
  rw [Finset.sum_const, nsmul_eq_mul] at h2
  have h3 := D.F.size_hi i
  have hη := D.F.ηsmall
  have hηp := D.F.ηpos
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have h4 : ((D.F.Y i).card : ℝ) ≤ 2 * q := by nlinarith
  have h5 : 0 ≤ D.F.η * (q : ℝ) := by positivity
  nlinarith

private theorem condLaw_agree' {Y : Finset W} {x y : St G q} (h : condLaw G q Y x y ≠ 0) :
    ∀ v, v ∉ Y → y.1 v = x.1 v := by
  unfold condLaw at h
  split_ifs at h with hag
  · exact hag
  · exact absurd rfl h

private theorem redrawB_agree' {i : Fin D.F.N} {x y : St G q} (h : redrawB D a b i x y ≠ 0) :
    (∀ v, v ∉ D.F.Y i → y.1 v = x.1 v) ∧
      retained G (D.F.Y i) (supp (D.F.Y i) a b y.1) =
        retained G (D.F.Y i) (supp (D.F.Y i) a b x.1) := by
  unfold redrawB at h
  split_ifs at h with hag
  · exact hag
  · exact absurd rfl h

private theorem supp_valid' (Y : Finset W) (hab : a ≠ b) (x : St G q) :
    Valid G Y (supp Y a b x.1) := by
  have hprop : ∀ u v, G.Adj u v → x.1 u ≠ x.1 v := (Finset.mem_filter.mp x.2).2
  refine ⟨Finset.filter_subset _ _, Finset.filter_subset _ _, ?_, ?_, ?_⟩
  · exact Finset.disjoint_filter.mpr fun v _ h1 h2 => hab (h1.symm.trans h2)
  · intro u hu v hv hadj
    exact hprop u v hadj (by rw [(Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2])
  · intro u hu v hv hadj
    exact hprop u v hadj (by rw [(Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2])

private theorem rho_pos' (hq : 0 < q) (Y A : Finset W) : 0 < rho G q Y A := by
  unfold rho
  split_ifs
  · refine mul_pos (by positivity) (Finset.prod_pos fun v _ => ?_)
    unfold price wC; positivity
  · exact one_pos

private theorem weight_pos' (hq : 0 < q) {Y : Finset W} {z : Finset W × Finset W}
    (hz : Valid G Y z) : 0 < weight G q Y z := by
  unfold weight
  rw [if_pos hz]
  exact mul_pos (mul_pos (by positivity) (rho_pos' hq _ _)) (rho_pos' hq _ _)

private theorem indep_card_le' (hS : Scale D) (i : Fin D.F.N) {A : Finset W}
    (hA : A ⊆ D.F.Y i) (hI : IsIndep G A) : (A.card : ℝ) ≤ q := by
  rcases A.eq_empty_or_nonempty with h | ⟨v, hv⟩
  · simp [h]
  have hvY := hA hv
  have hdisj : Disjoint A (G.neighborFinset v ∩ D.F.Y i) := by
    rw [Finset.disjoint_left]
    intro u hu hu'
    exact hI v hv u hu ((G.mem_neighborFinset v u).mp (Finset.mem_inter.mp hu').1)
  have hcard : A.card + Fine.degIn G (D.F.Y i) v ≤ (D.F.Y i).card := by
    unfold Fine.degIn
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset hA Finset.inter_subset_right)
  have hcard' : (A.card : ℝ) + Fine.degIn G (D.F.Y i) v ≤ (D.F.Y i).card := by
    exact_mod_cast hcard
  have hnd := D.F.nondeg i v hvY
  have hη := D.F.ηsmall
  have hq : (1000 : ℝ) ≤ q := by exact_mod_cast hS.q_large
  nlinarith

private theorem valid_ksize_le' (hS : Scale D) {i : Fin D.F.N} {z : Finset W × Finset W}
    (hz : Valid G (D.F.Y i) z) : (ksize z : ℝ) ≤ 2 * q := by
  have h1 := indep_card_le' D hS i hz.1 hz.2.2.2.1
  have h2 := indep_card_le' D hS i hz.2.1 hz.2.2.2.2
  unfold ksize; push_cast; linarith

private theorem sum_cyl_of_frozen' {I : Finset (Fin D.F.N)}
    {z : Fin D.F.N → Finset W × Finset W} {i : Fin D.F.N} (hi : i ∉ I)
    (f : St G q → ℝ) (y : St G q) (hf : ∀ x, f x ≠ 0 → ∀ v, v ∉ D.F.Y i → x.1 v = y.1 v) :
    ∑ x ∈ cyl D a b I z, f x = if y ∈ cyl D a b I z then ∑ x, f x else 0 := by
  have h : ∀ x, (if x ∈ cyl D a b I z then f x else 0) =
      if y ∈ cyl D a b I z then f x else 0 := by
    intro x
    by_cases h0 : f x = 0
    · simp [h0]
    · have hag : ∀ k ∈ I, ∀ v ∈ D.F.Y k, x.1 v = y.1 v := by
        intro k hk v hv
        refine hf x h0 v fun hvi => ?_
        exact Finset.disjoint_left.mp (D.F.disjoint k i (fun h => hi (h ▸ hk))) hv hvi
      exact if_congr (cyl_congr' hag) rfl rfl
  calc ∑ x ∈ cyl D a b I z, f x = ∑ x, if x ∈ cyl D a b I z then f x else 0 := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
    _ = ∑ x, if y ∈ cyl D a b I z then f x else 0 := Finset.sum_congr rfl fun x _ => h x
    _ = _ := by split_ifs <;> simp

/-- The sweep preserves island colours: `m̃(E) ≤ m(E)`. -/
theorem sweep_cyl {m : St G q → ℝ} (hm : ∀ x, 0 ≤ m x) (I : Finset (Fin D.F.N))
    (z : Fin D.F.N → Finset W × Finset W) :
    ∑ x ∈ cyl D a b I z, push m (sweep G q (roundFloor D) (order D)) x ≤ ∑ x ∈ cyl D a b I z, m x := by
  have hK := sweep_subMarkov (G := G) (q := q) (roundFloor D) (order D)
  unfold push
  rw [Finset.sum_comm]
  calc ∑ y, ∑ x ∈ cyl D a b I z, m y * sweep G q (roundFloor D) (order D) y x
      ≤ ∑ y, if y ∈ cyl D a b I z then m y else 0 := by
        refine Finset.sum_le_sum fun y _ => ?_
        rw [← Finset.mul_sum]
        split_ifs with hy
        · have h1 : ∑ x ∈ cyl D a b I z, sweep G q (roundFloor D) (order D) y x ≤ 1 :=
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun x _ _ => hK.nonneg y x).trans (hK.row y)
          calc m y * ∑ x ∈ cyl D a b I z, sweep G q (roundFloor D) (order D) y x ≤ m y * 1 :=
                mul_le_mul_of_nonneg_left h1 (hm y)
            _ = m y := mul_one _
        · rw [Finset.sum_eq_zero fun x hx => sweep_out' D hy hx, mul_zero]
    _ = ∑ x ∈ cyl D a b I z, m x := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- Mass held on `E` by skipped rate-one redraws at `i`. -/
theorem held_bound (hS : Scale D) {m : St G q → ℝ} (hm : ∀ x, 0 ≤ m x) (i : Fin D.F.N)
    (I : Finset (Fin D.F.N)) (z : Fin D.F.N → Finset W × Finset W) :
    ∑ y ∈ cyl D a b I z with ¬ test D a b i y.1, push m (sweep G q (roundFloor D) (order D)) y ≤
      (1 - beta D) * ∑ x ∈ cyl D a b I z, m x +
        1 / (beta D * q) * ∑ x ∈ cyl D a b I z, m x * incidence G D.F a b i x.1 := by
  have hK := sweep_subMarkov (G := G) (q := q) (roundFloor D) (order D)
  have hb := beta_pos D
  have hb1 := beta_le D
  have hq : (0 : ℝ) < q := by have := hS.q_large; exact_mod_cast (by omega : 0 < q)
  have hbq : 0 < beta D * q := mul_pos hb hq
  set E := cyl D a b I z with hE
  have hpt : ∀ x, m x * ∑ y ∈ E with ¬ test D a b i y.1, sweep G q (roundFloor D) (order D) x y ≤
      if x ∈ E then (1 - beta D) * m x + 1 / (beta D * q) * (m x * incidence G D.F a b i x.1)
      else 0 := by
    intro x
    split_ifs with hx
    · have hinc0 : (0 : ℝ) ≤ incidence G D.F a b i x.1 := Nat.cast_nonneg _
      by_cases hT : (incidence G D.F a b i x.1 : ℝ) ≤ beta D * q
      · have h1 : ∑ y ∈ E with ¬ test D a b i y.1, sweep G q (roundFloor D) (order D) x y ≤
            ∑ y with ¬ Broad G q (beta D) (D.F.Y i) a b y.1,
              sweep G q (roundFloor D) (order D) x y := by
          rw [← Finset.sum_filter_ne_zero]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun y _ _ => hK.nonneg x y
          intro y hy
          rw [Finset.mem_filter, Finset.mem_filter] at hy
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, fun hB => hy.1.2 ⟨?_, hB⟩⟩
          rw [incidence_congr D.F a b i fun j _ v hv => sweep_islands' D hy.2 j v hv]
          exact hT
        have h2 := sweep_broad D hS a b i x hT
        have h3 : 0 ≤ 1 / (beta D * q) * (m x * incidence G D.F a b i x.1) :=
          mul_nonneg (by positivity) (mul_nonneg (hm x) hinc0)
        calc m x * ∑ y ∈ E with ¬ test D a b i y.1, sweep G q (roundFloor D) (order D) x y
            ≤ m x * (1 - beta D) := mul_le_mul_of_nonneg_left (h1.trans h2) (hm x)
          _ ≤ _ := by linarith
      · replace hT := lt_of_not_ge hT
        have h1 : ∑ y ∈ E with ¬ test D a b i y.1, sweep G q (roundFloor D) (order D) x y ≤ 1 :=
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun y _ _ => hK.nonneg x y).trans (hK.row x)
        have h2 : 1 ≤ 1 / (beta D * q) * (incidence G D.F a b i x.1 : ℝ) := by
          rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hbq]; linarith
        have h3 : 0 ≤ (1 - beta D) * m x := mul_nonneg (by linarith) (hm x)
        calc m x * ∑ y ∈ E with ¬ test D a b i y.1, sweep G q (roundFloor D) (order D) x y
            ≤ m x * 1 := mul_le_mul_of_nonneg_left h1 (hm x)
          _ ≤ m x * (1 / (beta D * q) * (incidence G D.F a b i x.1 : ℝ)) :=
              mul_le_mul_of_nonneg_left h2 (hm x)
          _ ≤ _ := by nlinarith
    · rw [Finset.sum_eq_zero fun y hy => sweep_out' D hx (Finset.mem_filter.mp hy).1, mul_zero]
  unfold push
  rw [Finset.sum_comm]
  calc ∑ x, ∑ y ∈ E with ¬ test D a b i y.1, m x * sweep G q (roundFloor D) (order D) x y
      ≤ ∑ x, if x ∈ E then (1 - beta D) * m x + 1 / (beta D * q) * (m x * incidence G D.F a b i x.1)
        else 0 := Finset.sum_le_sum fun x _ => by rw [← Finset.mul_sum]; exact hpt x
    _ = _ := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum]

/-- The incidence term, summed over the receivers `i ∈ I`. -/
theorem incidence_bound (hS : Scale D) {m : St G q → ℝ} (hm : ∀ x, 0 ≤ m x) {M : ℝ}
    (hM : Dominated D a b m M) (I : Finset (Fin D.F.N)) (z : Fin D.F.N → Finset W × Finset W) :
    ∑ i ∈ I, ∑ x ∈ cyl D a b I z, m x * incidence G D.F a b i x.1 ≤
      M * Wt D I z * (D.F.η * q * ∑ i ∈ I, (ksize (z i) : ℝ) +
        2 * momentB 0 * D0 D * D.F.η * q * I.card) := by
  have hq : 0 < q := by have := hS.q_large; omega
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hM0 := dom_nonneg' D hm hM
  have hW0 := Wt_nonneg' D I z
  have hD0 := (D0_spec D).2
  have hB0 := momentB_nonneg 0
  have hη := D.F.ηpos
  set E := cyl D a b I z with hE
  set MW := M * Wt D I z with hMW
  have hMW0 : 0 ≤ MW := mul_nonneg hM0 hW0
  have hmE : ∑ x ∈ E, m x ≤ MW := hM I z
  have hmE0 : 0 ≤ ∑ x ∈ E, m x := Finset.sum_nonneg fun x _ => hm x
  -- expansion of the incidence
  have hexp : ∀ i, ∑ x ∈ E, m x * incidence G D.F a b i x.1 =
      ∑ j ∈ univ.erase i, ∑ v ∈ D.F.Y j,
        (Fine.degIn G (D.F.Y i) v : ℝ) * ∑ x ∈ E with (x.1 v = a ∨ x.1 v = b), m x := by
    intro i
    simp only [incidence]
    push_cast
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> ring
  -- sources inside `I`
  have hPin : ∀ j ∈ I, ∀ v ∈ D.F.Y j, ∑ x ∈ E with (x.1 v = a ∨ x.1 v = b), m x =
      if v ∈ (z j).1 ∪ (z j).2 then ∑ x ∈ E, m x else 0 := by
    intro j hj v hv
    have key : ∀ x ∈ E, ((x.1 v = a ∨ x.1 v = b) ↔ v ∈ (z j).1 ∪ (z j).2) := by
      intro x hx
      have hs := mem_cyl'.mp hx j hj
      rw [← hs]
      simp [supp, Finset.mem_union, Finset.mem_filter, hv]
    rw [Finset.filter_congr key]
    by_cases h : v ∈ (z j).1 ∪ (z j).2
    · rw [if_pos h, Finset.filter_true_of_mem fun _ _ => h]
    · rw [if_neg h, Finset.filter_false_of_mem fun _ _ => h, Finset.sum_empty]
  -- sources outside `I`
  have hPout : ∀ j, j ∉ I → ∀ v ∈ D.F.Y j, ∑ x ∈ E with (x.1 v = a ∨ x.1 v = b), m x ≤
      MW * (D0 D * (momentB 0 / q)) := by
    intro j hj v hv
    have hYj : ((D.F.Y j).card : ℝ) ≤ 2 * q := by
      have h3 := D.F.size_hi j
      have hη' := D.F.ηsmall
      nlinarith
    have hmom := moment_hit (G := G) (D.F.Y j) hq hYj 0 v
    simp only [zero_mul, Real.exp_zero, one_mul] at hmom
    rw [Finset.sum_filter, ← Finset.sum_fiberwise E (fun x => supp (D.F.Y j) a b x.1)]
    have h1 : ∀ u : Finset W × Finset W,
        ∑ x ∈ E with supp (D.F.Y j) a b x.1 = u, (if (x.1 v = a ∨ x.1 v = b) then m x else 0) ≤
          if v ∈ u.1 ∪ u.2 then MW * (D0 D * weight G q (D.F.Y j) u) else 0 := by
      intro u
      have key : ∀ x ∈ E.filter (fun x => supp (D.F.Y j) a b x.1 = u),
          ((x.1 v = a ∨ x.1 v = b) ↔ v ∈ u.1 ∪ u.2) := by
        intro x hx
        rw [← (Finset.mem_filter.mp hx).2]
        simp [supp, hv]
      rw [Finset.sum_congr rfl fun x hx => if_congr (key x hx) rfl rfl]
      by_cases h : v ∈ u.1 ∪ u.2
      · simp only [h, if_true]
        have hc : E.filter (fun x => supp (D.F.Y j) a b x.1 = u) =
            cyl D a b (insert j I) (Function.update z j u) := by
          rw [cyl_insert_update', Finset.erase_eq_of_notMem hj]
        rw [hc]
        calc _ ≤ M * Wt D (insert j I) (Function.update z j u) := hM _ _
          _ = _ := by rw [Wt_insert_update', Finset.erase_eq_of_notMem hj, hMW]; ring
      · simp [h]
    calc _ ≤ ∑ u : Finset W × Finset W,
          (if v ∈ u.1 ∪ u.2 then MW * (D0 D * weight G q (D.F.Y j) u) else 0) :=
          Finset.sum_le_sum fun u _ => h1 u
      _ = MW * D0 D * ∑ u with v ∈ u.1 ∪ u.2, weight G q (D.F.Y j) u := by
          rw [Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          split_ifs <;> ring
      _ ≤ MW * D0 D * (momentB 0 / q) :=
          mul_le_mul_of_nonneg_left hmom (mul_nonneg hMW0 (by linarith))
      _ = _ := by ring
  -- per receiver
  set C := MW * (D0 D * (momentB 0 / q)) with hC
  have hC0 : 0 ≤ C := mul_nonneg hMW0 (mul_nonneg (by linarith) (div_nonneg hB0 hqr.le))
  have hstep1 : ∀ i ∈ I, ∑ x ∈ E, m x * incidence G D.F a b i x.1 ≤
      (∑ j ∈ I.erase i, ∑ v ∈ D.F.Y j,
        (if v ∈ (z j).1 ∪ (z j).2 then (Fine.degIn G (D.F.Y i) v : ℝ) else 0)) * ∑ x ∈ E, m x +
      C * (2 * D.F.η * (q : ℝ) ^ 2) := by
    intro i hi
    rw [hexp i, ← Finset.sum_filter_add_sum_filter_not (univ.erase i) (· ∈ I)]
    have hf : (univ.erase i).filter (· ∈ I) = I.erase i := by
      ext k; simp [and_comm]
    rw [hf]
    refine add_le_add (le_of_eq ?_) ?_
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [hPin j (Finset.mem_of_mem_erase hj) v hv]
      split_ifs <;> ring
    · have hiJ : i ∉ (univ.erase i).filter (· ∉ I) := by simp
      calc _ ≤ ∑ j ∈ (univ.erase i).filter (· ∉ I), ∑ v ∈ D.F.Y j,
            (Fine.degIn G (D.F.Y i) v : ℝ) * C := by
            refine Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun v hv => ?_
            exact mul_le_mul_of_nonneg_left (hPout j (Finset.mem_filter.mp hj).2 v hv)
              (Nat.cast_nonneg _)
        _ = C * ∑ j ∈ (univ.erase i).filter (· ∉ I), ∑ v ∈ D.F.Y j,
            (Fine.degIn G (D.F.Y i) v : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun v _ => mul_comm _ _
        _ ≤ C * (2 * D.F.η * (q : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left (cross_le' D i hiJ) hC0
  -- internal incidence
  have hint : ∑ i ∈ I, ∑ j ∈ I.erase i, ∑ v ∈ D.F.Y j,
      (if v ∈ (z j).1 ∪ (z j).2 then (Fine.degIn G (D.F.Y i) v : ℝ) else 0) ≤
      D.F.η * q * ∑ i ∈ I, (ksize (z i) : ℝ) := by
    rw [Finset.sum_comm' (t' := I) (s' := fun j => I.erase j) (fun i j => by
      simp only [Finset.mem_erase]; tauto)]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [Finset.sum_comm]
    calc ∑ v ∈ D.F.Y j, ∑ i ∈ I.erase j,
          (if v ∈ (z j).1 ∪ (z j).2 then (Fine.degIn G (D.F.Y i) v : ℝ) else 0)
        ≤ ∑ v ∈ D.F.Y j, (if v ∈ (z j).1 ∪ (z j).2 then D.F.η * q else 0) := by
          refine Finset.sum_le_sum fun v hv => ?_
          rw [Finset.sum_ite_irrel, Finset.sum_const_zero]
          split_ifs
          · exact degIn_sum_le' D hv (Finset.notMem_erase j I)
          · exact le_rfl
      _ = D.F.η * q * (((D.F.Y j).filter (· ∈ (z j).1 ∪ (z j).2)).card : ℝ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ D.F.η * q * (ksize (z j) : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have : ((D.F.Y j).filter (· ∈ (z j).1 ∪ (z j).2)).card ≤ ksize (z j) := by
            rw [Finset.filter_mem_eq_inter]
            exact (Finset.card_le_card Finset.inter_subset_right).trans (Finset.card_union_le _ _)
          exact_mod_cast this
  have hk0 : 0 ≤ ∑ i ∈ I, (ksize (z i) : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  calc ∑ i ∈ I, ∑ x ∈ E, m x * incidence G D.F a b i x.1
      ≤ ∑ i ∈ I, ((∑ j ∈ I.erase i, ∑ v ∈ D.F.Y j,
        (if v ∈ (z j).1 ∪ (z j).2 then (Fine.degIn G (D.F.Y i) v : ℝ) else 0)) * ∑ x ∈ E, m x +
          C * (2 * D.F.η * (q : ℝ) ^ 2)) := Finset.sum_le_sum hstep1
    _ = (∑ i ∈ I, ∑ j ∈ I.erase i, ∑ v ∈ D.F.Y j,
        (if v ∈ (z j).1 ∪ (z j).2 then (Fine.degIn G (D.F.Y i) v : ℝ) else 0)) * ∑ x ∈ E, m x +
          I.card * (C * (2 * D.F.η * (q : ℝ) ^ 2)) := by
        rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (D.F.η * q * ∑ i ∈ I, (ksize (z i) : ℝ)) * MW +
          I.card * (C * (2 * D.F.η * (q : ℝ) ^ 2)) := by
        refine add_le_add ?_ le_rfl
        exact mul_le_mul hint hmE hmE0 (by positivity)
    _ = MW * (D.F.η * q * ∑ i ∈ I, (ksize (z i) : ℝ) +
          2 * momentB 0 * D0 D * D.F.η * q * I.card) := by
        rw [hC]; field_simp

/-- Successful rate-one redraws at `i ∈ I` bring at most `β⁻²/D₀ · M W(E)` into `E`. -/
theorem success_bound (hS : Scale D) (hab : a ≠ b) (ha : a < q) (hb : b < q)
    {m : St G q → ℝ} (hm : ∀ x, 0 ≤ m x) {M : ℝ} (hM : Dominated D a b m M)
    (I : Finset (Fin D.F.N)) (z : Fin D.F.N → Finset W × Finset W) {i : Fin D.F.N} (hi : i ∈ I) :
    ∑ y, push m (sweep G q (roundFloor D) (order D)) y *
        (if test D a b i y.1 then ∑ y' ∈ cyl D a b I z, condLaw G q (D.F.Y i) y y' else 0) ≤
      M * Wt D I z * ((beta D ^ 2)⁻¹ / D0 D) := by
  set mt := push m (sweep G q (roundFloor D) (order D)) with hmt
  have hmt0 : ∀ y, 0 ≤ mt y := sweep_nonneg' D hm
  have hD0 := (D0_spec D).2
  set E' := cyl D a b (I.erase i) z with hE'
  set c := (beta D ^ 2)⁻¹ * weight G q (D.F.Y i) (z i) with hc
  have hc0 : 0 ≤ c := mul_nonneg (by positivity) (weight_nonneg _ _)
  have hpt : ∀ y, mt y * (if test D a b i y.1 then
      ∑ y' ∈ cyl D a b I z, condLaw G q (D.F.Y i) y y' else 0) ≤
      if y ∈ E' then mt y * c else 0 := by
    intro y
    by_cases hyE : y ∈ E'
    · rw [if_pos hyE]
      split_ifs with ht
      · apply mul_le_mul_of_nonneg_left _ (hmt0 y)
        calc ∑ y' ∈ cyl D a b I z, condLaw G q (D.F.Y i) y y'
            ≤ ∑ y' with supp (D.F.Y i) a b y'.1 = z i, condLaw G q (D.F.Y i) y y' := by
              apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro y' hy'
                rw [Finset.mem_filter]
                exact ⟨Finset.mem_univ _, mem_cyl'.mp hy' i hi⟩
              · intro y' _ _; exact condLaw_nonneg _ _ _
          _ ≤ c := entrance D hS hab ha hb i y ht.2 (z i)
      · rw [mul_zero]; exact mul_nonneg (hmt0 y) hc0
    · rw [if_neg hyE]
      have h0 : ∑ y' ∈ cyl D a b I z, condLaw G q (D.F.Y i) y y' = 0 := by
        apply Finset.sum_eq_zero
        intro y' hy'
        by_contra hne
        exact hyE (cyl_erase_of_agree' D (condLaw_agree' hne) hy')
      rw [h0]; simp
  calc _ ≤ ∑ y, (if y ∈ E' then mt y * c else 0) := Finset.sum_le_sum fun y _ => hpt y
    _ = (∑ y ∈ E', mt y) * c := by rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_mul]
    _ ≤ (∑ y ∈ E', m y) * c := mul_le_mul_of_nonneg_right (sweep_cyl D hm _ _) hc0
    _ ≤ (M * Wt D (I.erase i) z) * c := mul_le_mul_of_nonneg_right (hM _ _) hc0
    _ = M * Wt D I z * ((beta D ^ 2)⁻¹ / D0 D) := by
        rw [Wt_erase' D z hi, hc]
        have : D0 D ≠ 0 := by linarith
        field_simp

/-- Biased redraws at `i ∈ I` bring at most `σ (1 + k_i) B_* 2^{-(k_i-127)_+} M W(E)`
into `E`. -/
theorem biased_bound (hS : Scale D) (hab : a ≠ b) {m : St G q → ℝ} (hm : ∀ x, 0 ≤ m x) {M : ℝ}
    (hM : Dominated D a b m M) (I : Finset (Fin D.F.N)) (z : Fin D.F.N → Finset W × Finset W)
    {i : Fin D.F.N} (hi : i ∈ I) :
    ∑ y, push m (sweep G q (roundFloor D) (order D)) y *
        (sigma D * (1 + (ksize (supp (D.F.Y i) a b y.1) : ℝ)) *
          ∑ y' ∈ cyl D a b I z, redrawB D a b i y y') ≤
      M * Wt D I z * (sigma D * (1 + ksize (z i)) * Bstar * ((2 : ℝ) ^ (ksize (z i) - 127))⁻¹) := by
  have hq : 0 < q := by have := hS.q_large; omega
  have hM0 := dom_nonneg' D hm hM
  have hD0 := (D0_spec D).2
  have hσ := (sigma_spec D).1
  have hBs : 0 ≤ Bstar := by linarith [Bstar_ge]
  set mt := push m (sweep G q (roundFloor D) (order D)) with hmt
  have hmt0 : ∀ y, 0 ≤ mt y := sweep_nonneg' D hm
  set E' := cyl D a b (I.erase i) z with hE'
  set ρ := weight G q (D.F.Y i) (retained G (D.F.Y i) (z i)) with hρdef
  set κ := (1 + (ksize (z i) : ℝ)) * ((2 : ℝ) ^ (ksize (z i) - 127))⁻¹ *
    weight G q (D.F.Y i) (z i) with hκ
  have hzero : ∀ y, ¬ (y ∈ E' ∧ retained G (D.F.Y i) (supp (D.F.Y i) a b y.1) =
      retained G (D.F.Y i) (z i)) → ∑ y' ∈ cyl D a b I z, redrawB D a b i y y' = 0 := by
    intro y hy
    apply Finset.sum_eq_zero
    intro y' hy'
    by_contra hne
    obtain ⟨hag, hR⟩ := redrawB_agree' D hne
    apply hy
    refine ⟨cyl_erase_of_agree' D hag hy', ?_⟩
    rw [← mem_cyl'.mp hy' i hi]
    exact hR.symm
  have hkey : ∀ y, retained G (D.F.Y i) (supp (D.F.Y i) a b y.1) = retained G (D.F.Y i) (z i) →
      (∑ y' ∈ cyl D a b I z, redrawB D a b i y y') * ρ ≤ κ := by
    intro y hR
    have h := biased D hS hab i y (z i) hR.symm
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (weight_nonneg _ _)) h
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro y' hy'
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, mem_cyl'.mp hy' i hi⟩
    · intro y' _ _; exact redrawB_nonneg D a b i y y'
  have hRHS : 0 ≤ M * Wt D I z * (sigma D * (1 + ksize (z i)) * Bstar *
      ((2 : ℝ) ^ (ksize (z i) - 127))⁻¹) :=
    mul_nonneg (mul_nonneg hM0 (Wt_nonneg' D I z)) (by positivity)
  by_cases hρ : ρ = 0
  · have h0 : ∀ y, ∑ y' ∈ cyl D a b I z, redrawB D a b i y y' = 0 := by
      intro y
      apply hzero
      rintro ⟨_, hR⟩
      have hp := weight_pos' hq (retained_valid (supp_valid' (D.F.Y i) hab y))
      rw [hR] at hp
      exact absurd hρ hp.ne'
    simp only [h0, mul_zero, Finset.sum_const_zero]
    exact hRHS
  have hρpos : 0 < ρ := lt_of_le_of_ne (weight_nonneg _ _) (Ne.symm hρ)
  set c := sigma D * (κ / ρ) with hc
  have hc0 : 0 ≤ c := by
    have : 0 ≤ κ := mul_nonneg (by positivity) (weight_nonneg _ _)
    positivity
  have hpt : ∀ y, mt y * (sigma D * (1 + (ksize (supp (D.F.Y i) a b y.1) : ℝ)) *
      ∑ y' ∈ cyl D a b I z, redrawB D a b i y y') ≤
      if y ∈ E' then (if retained G (D.F.Y i) (supp (D.F.Y i) a b y.1) =
        retained G (D.F.Y i) (z i) then
          c * ((1 + (ksize (supp (D.F.Y i) a b y.1) : ℝ)) * mt y) else 0) else 0 := by
    intro y
    by_cases h : y ∈ E' ∧ retained G (D.F.Y i) (supp (D.F.Y i) a b y.1) =
        retained G (D.F.Y i) (z i)
    · rw [if_pos h.1, if_pos h.2]
      have h1 : ∑ y' ∈ cyl D a b I z, redrawB D a b i y y' ≤ κ / ρ := by
        rw [le_div_iff₀ hρpos]; exact hkey y h.2
      calc _ ≤ mt y * (sigma D * (1 + (ksize (supp (D.F.Y i) a b y.1) : ℝ)) * (κ / ρ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) (hmt0 y)
        _ = _ := by rw [hc]; ring
    · rw [hzero y h, mul_zero, mul_zero]
      split_ifs with h1 h2
      · exact absurd ⟨h1, h2⟩ h
      · exact le_rfl
      · exact le_rfl
  have hF : ∀ u : Finset W × Finset W,
      ∑ y ∈ E' with supp (D.F.Y i) a b y.1 = u, mt y ≤
        M * (D0 D * weight G q (D.F.Y i) u * Wt D (I.erase i) z) := by
    intro u
    rw [← cyl_insert_update']
    refine (sweep_cyl D hm _ _).trans ((hM _ _).trans (le_of_eq ?_))
    rw [Wt_insert_update']
  have hfib := fiber (G := G) (q := q) (D.F.Y i) (retained G (D.F.Y i) (z i))
  calc _ ≤ ∑ y, (if y ∈ E' then (if retained G (D.F.Y i) (supp (D.F.Y i) a b y.1) =
        retained G (D.F.Y i) (z i) then
          c * ((1 + (ksize (supp (D.F.Y i) a b y.1) : ℝ)) * mt y) else 0) else 0) :=
        Finset.sum_le_sum fun y _ => hpt y
    _ = ∑ y ∈ E', (if retained G (D.F.Y i) (supp (D.F.Y i) a b y.1) =
        retained G (D.F.Y i) (z i) then
          c * ((1 + (ksize (supp (D.F.Y i) a b y.1) : ℝ)) * mt y) else 0) := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
    _ = ∑ u : Finset W × Finset W, ∑ y ∈ E' with supp (D.F.Y i) a b y.1 = u,
        (if retained G (D.F.Y i) (supp (D.F.Y i) a b y.1) = retained G (D.F.Y i) (z i) then
          c * ((1 + (ksize (supp (D.F.Y i) a b y.1) : ℝ)) * mt y) else 0) :=
        (Finset.sum_fiberwise _ _ _).symm
    _ = ∑ u : Finset W × Finset W,
        (if retained G (D.F.Y i) u = retained G (D.F.Y i) (z i) then
          c * ((1 + (ksize u : ℝ)) * ∑ y ∈ E' with supp (D.F.Y i) a b y.1 = u, mt y) else 0) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        have hcg : ∀ y ∈ E'.filter (fun y => supp (D.F.Y i) a b y.1 = u),
            (if retained G (D.F.Y i) (supp (D.F.Y i) a b y.1) = retained G (D.F.Y i) (z i) then
              c * ((1 + (ksize (supp (D.F.Y i) a b y.1) : ℝ)) * mt y) else 0) =
            (if retained G (D.F.Y i) u = retained G (D.F.Y i) (z i) then
              c * ((1 + (ksize u : ℝ)) * mt y) else 0) := by
          intro y hy; rw [(Finset.mem_filter.mp hy).2]
        rw [Finset.sum_congr rfl hcg]
        by_cases hu : retained G (D.F.Y i) u = retained G (D.F.Y i) (z i)
        · simp only [hu, if_true]
          rw [← Finset.mul_sum, ← Finset.mul_sum]
        · simp [hu]
    _ ≤ ∑ u : Finset W × Finset W,
        (if retained G (D.F.Y i) u = retained G (D.F.Y i) (z i) then
          c * ((1 + (ksize u : ℝ)) *
            (M * (D0 D * weight G q (D.F.Y i) u * Wt D (I.erase i) z))) else 0) := by
        refine Finset.sum_le_sum fun u _ => ?_
        split_ifs
        · exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hF u) (by positivity)) hc0
        · exact le_rfl
    _ = c * (M * D0 D * Wt D (I.erase i) z) *
        ∑ u : Finset W × Finset W with retained G (D.F.Y i) u = retained G (D.F.Y i) (z i),
          (1 + (ksize u : ℝ)) * weight G q (D.F.Y i) u := by
        rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        split_ifs <;> ring
    _ ≤ c * (M * D0 D * Wt D (I.erase i) z) * (Bstar * ρ) :=
        mul_le_mul_of_nonneg_left hfib
          (mul_nonneg hc0 (mul_nonneg (mul_nonneg hM0 (by linarith)) (Wt_nonneg' D _ _)))
    _ = _ := by
        rw [Wt_erase' D z hi, hc, hκ]
        field_simp

/-- `support:recurrence`, with `b' = |I|` and `k_i = k(z_i)`. -/
theorem recurrence (hS : Scale D) (hab : a ≠ b) (ha : a < q) (hb : b < q)
    {m : St G q → ℝ} (hm : ∀ x, 0 ≤ m x) {M : ℝ} (hM : Dominated D a b m M)
    (I : Finset (Fin D.F.N)) (z : Fin D.F.N → Finset W × Finset W) :
    Z0 D * ∑ x ∈ cyl D a b I z, push (push m (sweep G q (roundFloor D) (order D))) (update D a b) x ≤
      M * Wt D I z *
        (Z0 D - beta D * I.card + (beta D ^ 2)⁻¹ * I.card / D0 D +
          D.F.η / beta D * ∑ i ∈ I, (ksize (z i) : ℝ) +
          2 * momentB 0 * D0 D * D.F.η * I.card / beta D -
          sigma D * ∑ i ∈ I, (1 + (ksize (z i) : ℝ)) *
            (1 - Bstar * ((2 : ℝ) ^ (ksize (z i) - 127))⁻¹)) := by
  rcases Nat.eq_zero_or_pos D.F.N with hN | hN
  · have hI : I = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro i; exact absurd i.2 (by omega)
    have hZ : Z0 D = 0 := by unfold Z0; rw [hN]; simp
    subst hI
    simp [hZ]
  have hq : 0 < q := by have := hS.q_large; omega
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hβ := beta_pos D
  have hβ1 := beta_le D
  have hσ := (sigma_spec D).1
  have hD0 := (D0_spec D).2
  have hM0 := dom_nonneg' D hm hM
  have hW0 := Wt_nonneg' D I z
  have hZpos : 0 < Z0 D := by
    unfold Z0
    have h1 : (1 : ℝ) ≤ D.F.N := by exact_mod_cast hN
    have h2 : 0 ≤ sigma D * (1 + 2 * (q : ℝ)) := by positivity
    nlinarith
  set E := cyl D a b I z with hE
  by_cases hW : Wt D I z = 0
  · have hEe : E = ∅ := by
      obtain ⟨i, hi, h0⟩ := Finset.prod_eq_zero_iff.mp hW
      have hw : weight G q (D.F.Y i) (z i) = 0 := by
        rcases mul_eq_zero.mp h0 with h | h
        · linarith
        · exact h
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      have hv := supp_valid' (D.F.Y i) hab x
      rw [mem_cyl'.mp hx i hi] at hv
      exact absurd hw (weight_pos' hq hv).ne'
    rw [hEe, hW]; simp
  have hval : ∀ i ∈ I, Valid G (D.F.Y i) (z i) := by
    intro i hi
    by_contra hv
    apply hW
    apply Finset.prod_eq_zero hi
    simp [weight, hv]
  have hk : ∀ i ∈ I, (ksize (z i) : ℝ) ≤ 2 * q := fun i hi => valid_ksize_le' D hS (hval i hi)
  set mt := push m (sweep G q (roundFloor D) (order D)) with hmt
  have hmt0 : ∀ y, 0 ≤ mt y := sweep_nonneg' D hm
  set rate : Fin D.F.N → St G q → ℝ := fun i y => (if test D a b i y.1 then (1 : ℝ) else 0) +
    sigma D * (1 + (ksize (supp (D.F.Y i) a b y.1) : ℝ)) with hrate
  set A : Fin D.F.N → St G q → ℝ := fun i y =>
    if test D a b i y.1 then ∑ x ∈ E, condLaw G q (D.F.Y i) y x else 0 with hA
  set B : Fin D.F.N → St G q → ℝ := fun i y =>
    sigma D * (1 + (ksize (supp (D.F.Y i) a b y.1) : ℝ)) * ∑ x ∈ E, redrawB D a b i y x with hB
  -- the update from `y`, restricted to `E`
  have hR1 : ∀ y, Z0 D * ∑ x ∈ E, update D a b y x =
      ∑ i ∈ I, (A i y + B i y) + if y ∈ E then Z0 D - ∑ i ∈ I, rate i y else 0 := by
    intro y
    have hin : ∀ i ∈ I, Z0 D * ∑ x ∈ E, islandPart D a b i y x = A i y + B i y := by
      intro i _
      unfold islandPart
      rw [← Finset.sum_div, mul_div_cancel₀ _ hZpos.ne', Finset.sum_add_distrib,
        ← Finset.mul_sum]
      simp only [hA, hB]
      congr 1
      split_ifs <;> simp
    have hout : ∀ i ∈ Iᶜ, ∑ x ∈ E, islandPart D a b i y x =
        if y ∈ E then rate i y / Z0 D else 0 := by
      intro i hi
      rw [sum_cyl_of_frozen' D (Finset.mem_compl.mp hi) _ y
        (fun x hx => islandPart_frozen D a b i hx), (islandPart_row D a b i y).1]
    have hhold : holdRate D a b y = 1 - (∑ i, rate i y) / Z0 D := rfl
    have hsplit : ∑ i, rate i y = ∑ i ∈ I, rate i y + ∑ i ∈ Iᶜ, rate i y :=
      (Finset.sum_add_sum_compl I _).symm
    unfold update
    rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_ite_eq,
      ← Finset.sum_add_sum_compl I, Finset.sum_congr rfl hout, mul_add, mul_add, Finset.mul_sum,
      Finset.sum_congr rfl hin]
    split_ifs with hy
    · rw [hhold, hsplit, ← Finset.sum_div]
      field_simp
      ring
    · simp
  -- the decomposition
  have hR2 : Z0 D * ∑ x ∈ E, push mt (update D a b) x =
      ∑ y, mt y * (Z0 D * ∑ x ∈ E, update D a b y x) := by
    unfold push
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.mul_sum]; ring
  have hR3 : Z0 D * ∑ x ∈ E, push mt (update D a b) x =
      ∑ i ∈ I, ∑ y, mt y * A i y + ∑ i ∈ I, ∑ y, mt y * B i y +
        ∑ y ∈ E, mt y * (Z0 D - ∑ i ∈ I, rate i y) := by
    have hy : ∀ y, mt y * (Z0 D * ∑ x ∈ E, update D a b y x) =
        ∑ i ∈ I, mt y * A i y + ∑ i ∈ I, mt y * B i y +
          (if y ∈ E then mt y * (Z0 D - ∑ i ∈ I, rate i y) else 0) := by
      intro y
      rw [hR1 y, mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => mul_add _ _ _
      · split_ifs <;> simp
    rw [hR2, Finset.sum_congr rfl fun y _ => hy y, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_mem, Finset.univ_inter]
    congr 1
    congr 1 <;> exact Finset.sum_comm
  have hR4 : ∑ y ∈ E, mt y * (Z0 D - ∑ i ∈ I, rate i y) =
      (Z0 D - ∑ i ∈ I, (1 + sigma D * (1 + (ksize (z i) : ℝ)))) * ∑ y ∈ E, mt y +
        ∑ i ∈ I, ∑ y ∈ E with ¬ test D a b i y.1, mt y := by
    have hpt : ∀ y ∈ E, mt y * (Z0 D - ∑ i ∈ I, rate i y) =
        (Z0 D - ∑ i ∈ I, (1 + sigma D * (1 + (ksize (z i) : ℝ)))) * mt y +
          ∑ i ∈ I, (if ¬ test D a b i y.1 then mt y else 0) := by
      intro y hy
      have hs : ∀ i ∈ I, rate i y = (if test D a b i y.1 then 1 else 0) +
          sigma D * (1 + (ksize (z i) : ℝ)) := by
        intro i hi; simp only [hrate, mem_cyl'.mp hy i hi]
      have h1 : ∑ i ∈ I, rate i y + ∑ i ∈ I, (if test D a b i y.1 then (0 : ℝ) else 1) =
          ∑ i ∈ I, (1 + sigma D * (1 + (ksize (z i) : ℝ))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [hs i hi]; split_ifs <;> ring
      have h2 : ∑ i ∈ I, (if ¬ test D a b i y.1 then mt y else 0) =
          mt y * ∑ i ∈ I, (if test D a b i y.1 then (0 : ℝ) else 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> simp
      rw [h2]
      linear_combination (-mt y) * h1
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_filter]
  -- the bounds
  set MW := M * Wt D I z with hMW
  have hMW0 : 0 ≤ MW := mul_nonneg hM0 hW0
  have hmE : ∑ x ∈ E, m x ≤ MW := hM I z
  have hmtE : ∑ x ∈ E, mt x ≤ ∑ x ∈ E, m x := sweep_cyl D hm I z
  have hc0 : 0 ≤ Z0 D - ∑ i ∈ I, (1 + sigma D * (1 + (ksize (z i) : ℝ))) := by
    have h1 : ∑ i ∈ I, (1 + sigma D * (1 + (ksize (z i) : ℝ))) ≤
        ∑ _i ∈ I, (1 + sigma D * (1 + 2 * (q : ℝ))) :=
      Finset.sum_le_sum fun i hi => by nlinarith [hk i hi]
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have h2 : (I.card : ℝ) ≤ D.F.N := by
      exact_mod_cast (Finset.card_le_univ I).trans_eq (Fintype.card_fin _)
    have h3 : 0 ≤ 1 + sigma D * (1 + 2 * (q : ℝ)) := by positivity
    unfold Z0
    nlinarith
  have hAb : ∑ i ∈ I, ∑ y, mt y * A i y ≤ I.card * (MW * ((beta D ^ 2)⁻¹ / D0 D)) := by
    have := Finset.sum_le_sum fun i hi =>
      success_bound D hS hab ha hb hm hM I z (i := i) hi
    rw [Finset.sum_const, nsmul_eq_mul] at this
    exact this
  have hBb : ∑ i ∈ I, ∑ y, mt y * B i y ≤ ∑ i ∈ I, MW * (sigma D * (1 + ksize (z i)) * Bstar *
      ((2 : ℝ) ^ (ksize (z i) - 127))⁻¹) :=
    Finset.sum_le_sum fun i hi => biased_bound D hS hab hm hM I z hi
  have hHb : ∑ i ∈ I, ∑ y ∈ E with ¬ test D a b i y.1, mt y ≤
      I.card * ((1 - beta D) * ∑ x ∈ E, m x) +
        1 / (beta D * q) * ∑ i ∈ I, ∑ x ∈ E, m x * incidence G D.F a b i x.1 := by
    have := Finset.sum_le_sum fun i (_ : i ∈ I) => held_bound D (a := a) (b := b) hS hm i I z
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at this
    exact this
  have hIb := incidence_bound D hS hm hM I z
  have hinc : 1 / (beta D * q) * ∑ i ∈ I, ∑ x ∈ E, m x * incidence G D.F a b i x.1 ≤
      MW * (D.F.η / beta D * ∑ i ∈ I, (ksize (z i) : ℝ) +
        2 * momentB 0 * D0 D * D.F.η * I.card / beta D) := by
    calc _ ≤ 1 / (beta D * q) * (MW * (D.F.η * q * ∑ i ∈ I, (ksize (z i) : ℝ) +
          2 * momentB 0 * D0 D * D.F.η * q * I.card)) :=
          mul_le_mul_of_nonneg_left hIb (by positivity)
      _ = _ := by field_simp
  -- algebra
  set U := ∑ i ∈ I, (1 + (ksize (z i) : ℝ)) * (Bstar * ((2 : ℝ) ^ (ksize (z i) - 127))⁻¹)
    with hU
  set T1 := ∑ i ∈ I, (1 + (ksize (z i) : ℝ)) with hT1
  have e1 : ∑ i ∈ I, (1 + (ksize (z i) : ℝ)) * (1 - Bstar * ((2 : ℝ) ^ (ksize (z i) - 127))⁻¹) =
      T1 - U := by
    rw [hT1, hU, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ i ∈ I, MW * (sigma D * (1 + ksize (z i)) * Bstar *
      ((2 : ℝ) ^ (ksize (z i) - 127))⁻¹) = MW * sigma D * U := by
    rw [hU, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e3 : ∑ i ∈ I, (1 + sigma D * (1 + (ksize (z i) : ℝ))) = I.card + sigma D * T1 := by
    rw [hT1, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.mul_sum]
  rw [e1, hR3, hR4]
  rw [e2] at hBb
  rw [e3] at hc0 ⊢
  have hcm : (Z0 D - (I.card + sigma D * T1)) * ∑ y ∈ E, mt y ≤
      (Z0 D - (I.card + sigma D * T1)) * MW :=
    mul_le_mul_of_nonneg_left (hmtE.trans hmE) hc0
  have hIc : (I.card : ℝ) * ((1 - beta D) * ∑ x ∈ E, m x) ≤ I.card * ((1 - beta D) * MW) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmE (by linarith)) (Nat.cast_nonneg _)
  have hfin : (Z0 D - (I.card + sigma D * T1)) * MW + I.card * ((1 - beta D) * MW) +
      MW * (D.F.η / beta D * ∑ i ∈ I, (ksize (z i) : ℝ) +
        2 * momentB 0 * D0 D * D.F.η * I.card / beta D) +
      I.card * (MW * ((beta D ^ 2)⁻¹ / D0 D)) + MW * sigma D * U =
      MW * (Z0 D - beta D * I.card + (beta D ^ 2)⁻¹ * I.card / D0 D +
          D.F.η / beta D * ∑ i ∈ I, (ksize (z i) : ℝ) +
          2 * momentB 0 * D0 D * D.F.η * I.card / beta D - sigma D * (T1 - U)) := by
    ring
  linarith

end

end Endpoint.External.JointSupport
