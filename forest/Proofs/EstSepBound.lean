import Proofs.EstSeparate

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Est
open Forest Forest.Estimator

/-!
# Est: the room bound and the separation sandwich (§11, `eq:room`, `eq:separate`)

* `room` is (eq:room): splitting the effective degree of `i` over its hard
  neighbours, each of which contributes more than `1 - θ`, leaves at most
  `ℓ_i - d_F(i) + θ d_F(i)` for the neighbours outside `F`.
* `modified_penalty_le`: setting `β_e = 1` on the edges outside `F` incident to a
  tight vertex removes penalties `1 - β_e` summing to at most `2mθ`.  Each modified
  edge is charged to a tight endpoint `i`, where (eq:room) with `ℓ_i = d_F(i)`
  bounds the total charge by `θ d_F(i)`, and `∑_i d_F(i) ≤ 2m`.
* `separate_upper` / `separate_lower` are (eq:separate) on the whole graph:
  raising factors can only increase `Z`, while `∏ (1 - a_e) ≥ 1 - ∑ a_e` bounds
  the loss on the modified edges.
-/

/-! ## Elementary facts -/

theorem sb_beta_bounds (s : Estimator.Setup) (hvalid : s.g.valid) {i j : Fin s.g.n}
    (h : s.g.graph.Adj i j) : 0 ≤ s.g.β i j ∧ s.g.β i j ≤ 1 :=
  ⟨(hvalid.1 i j h).2.1, (hvalid.1 i j h).2.2⟩

/-- The target factor is either `1` or the original factor. -/
theorem sb_target_cases (s : Estimator.Setup) (a b : Fin s.g.n) :
    s.target a b = 1 ∨ s.target a b = s.g.β a b := by
  unfold Estimator.Setup.target
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- A modified edge (target `1`, original factor not `1`) lies outside `F` and has
a tight endpoint. -/
theorem sb_mod_cond (s : Estimator.Setup) {a b : Fin s.g.n}
    (ht : s.target a b = 1) (hβ : s.g.β a b ≠ 1) :
    ¬ adjacent s.hardEdges a b ∧ (s.tight a ∨ s.tight b) := by
  by_contra hc
  unfold Estimator.Setup.target at ht
  rw [if_neg hc] at ht
  exact hβ ht

/-- On an unmodified edge the target factor is the original factor. -/
theorem sb_target_eq_of_not_mod (s : Estimator.Setup) {a b : Fin s.g.n}
    (h : ¬ (s.target a b = 1 ∧ s.g.β a b ≠ 1)) : s.target a b = s.g.β a b := by
  rcases sb_target_cases s a b with ht | ht
  · have hβ : s.g.β a b = 1 := by
      by_contra hβ
      exact h ⟨ht, hβ⟩
    rw [ht, hβ]
  · exact ht

/-- Tightness in the spelling of `hardDeg`. -/
theorem sb_card_of_tight (s : Estimator.Setup) {i : Fin s.g.n} (h : s.tight i) :
    (s.g.L i).card = hardDeg s i := by
  unfold Estimator.Setup.tight at h
  rw [h, hardDeg_eq]
  congr 1

/-! ## (eq:room) -/

/-- **(eq:room).**  The penalties on the edges at `i` outside `F` are at most
`ℓ_i - d_F(i) + θ d_F(i)`. -/
theorem room (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η) (hη1 : s.η < 1)
    (i : Fin s.g.n) :
    ∑ j ∈ (nbr s.g.graph i).filter (fun j => ¬ adjacent s.hardEdges i j), (1 - s.g.β i j)
      ≤ ((s.g.L i).card : ℚ) - (hardDeg s i : ℚ) + s.θ * (hardDeg s i : ℚ) := by
  have hset : (nbr s.g.graph i).filter (fun j => ¬ adjacent s.hardEdges i j)
      = nbr s.g.graph i \ hardNbr s i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_sdiff, mem_hardNbr]
  rw [hset]
  have hsd := Finset.sum_sdiff (f := fun k => (1 : ℚ) - s.g.β i k)
    (hardNbr_subset_nbr s i)
  have hlow : (hardDeg s i : ℚ) * (1 - s.θ)
      ≤ ∑ k ∈ hardNbr s i, ((1 : ℚ) - s.g.β i k) := by
    have hstep : (∑ _k ∈ hardNbr s i, ((1 : ℚ) - s.θ))
        ≤ ∑ k ∈ hardNbr s i, ((1 : ℚ) - s.g.β i k) := by
      refine Finset.sum_le_sum ?_
      intro k hk
      have := beta_lt_theta_of_hard_adj s hvalid.1 (mem_hardNbr.mp hk)
      linarith
    rw [Finset.sum_const, nsmul_eq_mul] at hstep
    rw [hardDeg_eq]
    exact hstep
  have hle := hvalid.2 i
  rw [effective_eq] at hle
  have hexp : (hardDeg s i : ℚ) * (1 - s.θ)
      = (hardDeg s i : ℚ) - s.θ * (hardDeg s i : ℚ) := by ring
  linarith

/-- At a tight vertex (eq:room) leaves only `θ d_F(i)`. -/
theorem sb_tight_room (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η)
    (hη1 : s.η < 1) {i : Fin s.g.n} (h : s.tight i) :
    ∑ j ∈ (nbr s.g.graph i).filter (fun j => ¬ adjacent s.hardEdges i j), (1 - s.g.β i j)
      ≤ s.θ * (hardDeg s i : ℚ) := by
  have hr := room s hvalid hη0 hη1 i
  rw [sb_card_of_tight s h] at hr
  linarith

/-! ## The handshake bound -/

/-- `∑_i d_F(i) ≤ 2|F| ≤ 2m`. -/
theorem sb_hardDeg_sum_le (s : Estimator.Setup) :
    ∑ i, hardDeg s i ≤ 2 * s.g.activeEdges.card := by
  have hF : s.hardEdges.card ≤ s.g.activeEdges.card := Finset.card_filter_le _ _
  have hsplit : ∀ i, hardDeg s i ≤ (Finset.univ.filter (fun j => (i, j) ∈ s.hardEdges)).card
      + (Finset.univ.filter (fun j => (j, i) ∈ s.hardEdges)).card := by
    intro i
    rw [hardDeg_eq]
    refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
    intro j hj
    rcases mem_hardNbr.mp hj with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have h1 : ∑ i, (Finset.univ.filter (fun j => (i, j) ∈ s.hardEdges)).card
      = s.hardEdges.card := by
    rw [Finset.card_eq_sum_ones s.hardEdges,
      Finset.sum_finset_product s.hardEdges Finset.univ
        (fun i => Finset.univ.filter (fun j => (i, j) ∈ s.hardEdges))]
    · refine Finset.sum_congr rfl ?_
      intro i _
      rw [Finset.card_eq_sum_ones]
    · intro p
      simp only [Finset.mem_univ, Finset.mem_filter, true_and]
  have h2 : ∑ i, (Finset.univ.filter (fun j => (j, i) ∈ s.hardEdges)).card
      = s.hardEdges.card := by
    rw [Finset.card_eq_sum_ones s.hardEdges,
      Finset.sum_finset_product_right s.hardEdges Finset.univ
        (fun i => Finset.univ.filter (fun j => (j, i) ∈ s.hardEdges))]
    · refine Finset.sum_congr rfl ?_
      intro i _
      rw [Finset.card_eq_sum_ones]
    · intro p
      simp only [Finset.mem_univ, Finset.mem_filter, true_and]
  calc ∑ i, hardDeg s i
      ≤ ∑ i, ((Finset.univ.filter (fun j => (i, j) ∈ s.hardEdges)).card
          + (Finset.univ.filter (fun j => (j, i) ∈ s.hardEdges)).card) :=
        Finset.sum_le_sum fun i _ => hsplit i
    _ = s.hardEdges.card + s.hardEdges.card := by rw [Finset.sum_add_distrib, h1, h2]
    _ ≤ 2 * s.g.activeEdges.card := by omega

/-! ## The removed penalties -/

/-- Orient an edge so that its first endpoint is tight (when the first endpoint
of `e` is not tight, swap). -/
def sb_orient (s : Estimator.Setup) (e : Fin s.g.n × Fin s.g.n) : Fin s.g.n × Fin s.g.n :=
  if s.tight e.1 then e else e.swap

/-- **The removed penalties.**  Setting `β_e = 1` on the edges outside `F` incident
to a tight vertex removes penalties summing to at most `2mθ`. -/
theorem modified_penalty_le (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η)
    (hη1 : s.η < 1) :
    ∑ e ∈ s.g.activeEdges.filter (fun e => s.target e.1 e.2 = 1 ∧ s.g.β e.1 e.2 ≠ 1),
        (1 - s.g.β e.1 e.2)
      ≤ 2 * (s.g.activeEdges.card : ℚ) * s.θ := by
  have hθ0 : 0 ≤ s.θ := (theta_pos s hη0).le
  -- membership in the modified set
  have hmem : ∀ e ∈ s.g.activeEdges.filter
      (fun e => s.target e.1 e.2 = 1 ∧ s.g.β e.1 e.2 ≠ 1),
      e ∈ s.g.activeEdges ∧ ¬ adjacent s.hardEdges e.1 e.2 ∧ (s.tight e.1 ∨ s.tight e.2) := by
    intro e he
    obtain ⟨heA, ht, hβ⟩ := Finset.mem_filter.mp he
    exact ⟨heA, sb_mod_cond s ht hβ⟩
  -- the charging set: ordered pairs `(i, j)` with `i` tight and `j` a neighbour outside `F`
  have hR : ∀ p : Fin s.g.n × Fin s.g.n,
      p ∈ Finset.univ.filter (fun p : Fin s.g.n × Fin s.g.n =>
          p.1 ∈ Finset.univ.filter (fun i => s.tight i) ∧
          p.2 ∈ (nbr s.g.graph p.1).filter (fun j => ¬ adjacent s.hardEdges p.1 j))
        ↔ p.1 ∈ Finset.univ.filter (fun i => s.tight i) ∧
          p.2 ∈ (nbr s.g.graph p.1).filter (fun j => ¬ adjacent s.hardEdges p.1 j) := by
    intro p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  -- orientation preserves the penalty
  have hpen : ∀ e ∈ s.g.activeEdges.filter
      (fun e => s.target e.1 e.2 = 1 ∧ s.g.β e.1 e.2 ≠ 1),
      (1 - s.g.β e.1 e.2) = (1 - s.g.β (sb_orient s e).1 (sb_orient s e).2) := by
    intro e he
    obtain ⟨heA, -, -⟩ := hmem e he
    unfold sb_orient
    by_cases h1 : s.tight e.1
    · rw [if_pos h1]
    · rw [if_neg h1]
      simp only [Prod.fst_swap, Prod.snd_swap]
      rw [(hvalid.1 e.1 e.2 (adj_of_mem_activeEdges heA)).1]
  -- orientation is injective on active edges
  have hinj : Set.InjOn (sb_orient s) ↑(s.g.activeEdges.filter
      (fun e => s.target e.1 e.2 = 1 ∧ s.g.β e.1 e.2 ≠ 1)) := by
    intro x hx y hy hxy
    have hxA := (hmem x (Finset.mem_coe.mp hx)).1
    have hyA := (hmem y (Finset.mem_coe.mp hy)).1
    have hxlt : x.1 < x.2 := (Finset.mem_filter.mp hxA).2.1
    have hylt : y.1 < y.2 := (Finset.mem_filter.mp hyA).2.1
    unfold sb_orient at hxy
    by_cases h1 : s.tight x.1 <;> by_cases h2 : s.tight y.1
    · rw [if_pos h1, if_pos h2] at hxy
      exact hxy
    · rw [if_pos h1, if_neg h2] at hxy
      have ha : x.1 = y.2 := by rw [hxy]; rfl
      have hb : x.2 = y.1 := by rw [hxy]; rfl
      rw [ha, hb] at hxlt
      exact absurd hylt (lt_asymm hxlt)
    · rw [if_neg h1, if_pos h2] at hxy
      have ha : x.2 = y.1 := by rw [← hxy]; rfl
      have hb : x.1 = y.2 := by rw [← hxy]; rfl
      rw [ha, hb] at hxlt
      exact absurd hylt (lt_asymm hxlt)
    · rw [if_neg h1, if_neg h2] at hxy
      exact Prod.swap_injective hxy
  -- the oriented modified edges lie in the charging set
  have hsub : (s.g.activeEdges.filter
      (fun e => s.target e.1 e.2 = 1 ∧ s.g.β e.1 e.2 ≠ 1)).image (sb_orient s)
      ⊆ Finset.univ.filter (fun p : Fin s.g.n × Fin s.g.n =>
          p.1 ∈ Finset.univ.filter (fun i => s.tight i) ∧
          p.2 ∈ (nbr s.g.graph p.1).filter (fun j => ¬ adjacent s.hardEdges p.1 j)) := by
    intro p hp
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨heA, hnadj, htight⟩ := hmem e he
    have hadj := adj_of_mem_activeEdges heA
    refine (hR _).mpr ?_
    unfold sb_orient
    by_cases h1 : s.tight e.1
    · rw [if_pos h1]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, ?_⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, hnadj⟩
    · rw [if_neg h1]
      have h2 : s.tight e.2 := htight.resolve_left h1
      simp only [Prod.fst_swap, Prod.snd_swap]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, ?_⟩
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.symm⟩, ?_⟩
      intro hc
      exact hnadj (hard_adj_symm s hc)
  calc ∑ e ∈ s.g.activeEdges.filter (fun e => s.target e.1 e.2 = 1 ∧ s.g.β e.1 e.2 ≠ 1),
        (1 - s.g.β e.1 e.2)
      = ∑ e ∈ s.g.activeEdges.filter (fun e => s.target e.1 e.2 = 1 ∧ s.g.β e.1 e.2 ≠ 1),
          (1 - s.g.β (sb_orient s e).1 (sb_orient s e).2) := Finset.sum_congr rfl hpen
    _ = ∑ p ∈ (s.g.activeEdges.filter
          (fun e => s.target e.1 e.2 = 1 ∧ s.g.β e.1 e.2 ≠ 1)).image (sb_orient s),
          (1 - s.g.β p.1 p.2) :=
        (Finset.sum_image (f := fun p => 1 - s.g.β p.1 p.2) hinj).symm
    _ ≤ ∑ p ∈ Finset.univ.filter (fun p : Fin s.g.n × Fin s.g.n =>
          p.1 ∈ Finset.univ.filter (fun i => s.tight i) ∧
          p.2 ∈ (nbr s.g.graph p.1).filter (fun j => ¬ adjacent s.hardEdges p.1 j)),
          (1 - s.g.β p.1 p.2) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
        intro p hp _
        obtain ⟨-, hp2⟩ := (hR p).mp hp
        have hadj : s.g.graph.Adj p.1 p.2 :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hp2).1).2
        have := (sb_beta_bounds s hvalid hadj).2
        linarith
    _ = ∑ i ∈ Finset.univ.filter (fun i => s.tight i),
          ∑ j ∈ (nbr s.g.graph i).filter (fun j => ¬ adjacent s.hardEdges i j),
            (1 - s.g.β i j) :=
        Finset.sum_finset_product _ _ (fun i =>
          (nbr s.g.graph i).filter (fun j => ¬ adjacent s.hardEdges i j)) hR
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i => s.tight i), s.θ * (hardDeg s i : ℚ) := by
        refine Finset.sum_le_sum ?_
        intro i hi
        exact sb_tight_room s hvalid hη0 hη1 (Finset.mem_filter.mp hi).2
    _ ≤ ∑ i, s.θ * (hardDeg s i : ℚ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) ?_
        intro i _ _
        positivity
    _ = s.θ * ((∑ i, hardDeg s i : ℕ) : ℚ) := by
        rw [Nat.cast_sum, Finset.mul_sum]
    _ ≤ s.θ * ((2 * s.g.activeEdges.card : ℕ) : ℚ) := by
        refine mul_le_mul_of_nonneg_left ?_ hθ0
        exact_mod_cast sb_hardDeg_sum_le s
    _ = 2 * (s.g.activeEdges.card : ℚ) * s.θ := by
        push_cast
        ring

/-! ## (eq:separate) -/

/-- **(eq:separate), upper half.**  Raising the factors on the modified edges to
`1` can only increase the partition function. -/
theorem separate_upper (s : Estimator.Setup) (hvalid : s.g.valid) :
    s.g.Z ≤ pfOn s.g.L s.g.activeEdges (sep_w s) Finset.univ := by
  rw [Z_eq_pfOn]
  refine pfOn_le _ _ _ _ _ ?_ ?_
  · intro e he a b
    have heA := ((pf_mem_onSet _ _ e).mp he).1
    have hb := sb_beta_bounds s hvalid (adj_of_mem_activeEdges heA)
    split_ifs
    · exact hb.1
    · exact zero_le_one
  · intro e he a b
    have heA := ((pf_mem_onSet _ _ e).mp he).1
    have hb := sb_beta_bounds s hvalid (adj_of_mem_activeEdges heA)
    simp only [sep_w]
    split_ifs
    · rcases sb_target_cases s e.1 e.2 with h | h
      · rw [h]; exact hb.2
      · rw [h]
    · exact le_refl _

/-- The modified factors are nonnegative. -/
theorem sb_sep_w_nonneg (s : Estimator.Setup) (hvalid : s.g.valid)
    {e : Fin s.g.n × Fin s.g.n} (he : e ∈ s.g.activeEdges) (a b : ℕ) :
    0 ≤ sep_w s e a b := by
  have hb := sb_beta_bounds s hvalid (adj_of_mem_activeEdges he)
  simp only [sep_w]
  split_ifs
  · rcases sb_target_cases s e.1 e.2 with h | h
    · rw [h]; exact zero_le_one
    · rw [h]; exact hb.1
  · exact zero_le_one

/-- Pointwise lower bound: on a single configuration the product of the original
factors is at least `1 - ∑ (1 - β_e)` (over the modified edges) times the product
of the modified factors. -/
theorem sb_prod_lower (s : Estimator.Setup) (hvalid : s.g.valid) (x : Fin s.g.n → ℕ) :
    (1 - ∑ e ∈ s.g.activeEdges.filter (fun e => s.target e.1 e.2 = 1 ∧ s.g.β e.1 e.2 ≠ 1),
        (1 - s.g.β e.1 e.2)) * ∏ e ∈ s.g.activeEdges, sep_w s e (x e.1) (x e.2)
      ≤ ∏ e ∈ s.g.activeEdges, (if x e.1 = x e.2 then s.g.β e.1 e.2 else 1) := by
  have hA := Finset.prod_filter_mul_prod_filter_not s.g.activeEdges
    (fun e => s.target e.1 e.2 = 1 ∧ s.g.β e.1 e.2 ≠ 1)
    (fun e => sep_w s e (x e.1) (x e.2))
  have hB := Finset.prod_filter_mul_prod_filter_not s.g.activeEdges
    (fun e => s.target e.1 e.2 = 1 ∧ s.g.β e.1 e.2 ≠ 1)
    (fun e => if x e.1 = x e.2 then s.g.β e.1 e.2 else 1)
  rw [← hA, ← hB]
  have h1 : ∏ e ∈ s.g.activeEdges.filter (fun e => s.target e.1 e.2 = 1 ∧ s.g.β e.1 e.2 ≠ 1),
      sep_w s e (x e.1) (x e.2) = 1 := by
    refine Finset.prod_eq_one ?_
    intro e he
    have ht := (Finset.mem_filter.mp he).2.1
    simp only [sep_w]
    split_ifs
    · exact ht
    · rfl
  have h2 : ∏ e ∈ s.g.activeEdges.filter
        (fun e => ¬ (s.target e.1 e.2 = 1 ∧ s.g.β e.1 e.2 ≠ 1)),
        sep_w s e (x e.1) (x e.2)
      = ∏ e ∈ s.g.activeEdges.filter
        (fun e => ¬ (s.target e.1 e.2 = 1 ∧ s.g.β e.1 e.2 ≠ 1)),
        (if x e.1 = x e.2 then s.g.β e.1 e.2 else 1) := by
    refine Finset.prod_congr rfl ?_
    intro e he
    have h := sb_target_eq_of_not_mod s (Finset.mem_filter.mp he).2
    simp only [sep_w, h]
  have h3 : 1 - ∑ e ∈ s.g.activeEdges.filter
        (fun e => s.target e.1 e.2 = 1 ∧ s.g.β e.1 e.2 ≠ 1), (1 - s.g.β e.1 e.2)
      ≤ ∏ e ∈ s.g.activeEdges.filter (fun e => s.target e.1 e.2 = 1 ∧ s.g.β e.1 e.2 ≠ 1),
        (if x e.1 = x e.2 then s.g.β e.1 e.2 else 1) := by
    have hos := one_sub_sum_le_prod
      (s.g.activeEdges.filter (fun e => s.target e.1 e.2 = 1 ∧ s.g.β e.1 e.2 ≠ 1))
      (fun e => 1 - s.g.β e.1 e.2)
      (by
        intro e he
        have hb := sb_beta_bounds s hvalid
          (adj_of_mem_activeEdges (Finset.mem_filter.mp he).1)
        linarith [hb.2])
      (by
        intro e he
        have hb := sb_beta_bounds s hvalid
          (adj_of_mem_activeEdges (Finset.mem_filter.mp he).1)
        linarith [hb.1])
    refine le_trans hos ?_
    · refine Finset.prod_le_prod ?_ ?_
      · intro e he
        have hb := sb_beta_bounds s hvalid
          (adj_of_mem_activeEdges (Finset.mem_filter.mp he).1)
        linarith [hb.1]
      · intro e he
        have hb := sb_beta_bounds s hvalid
          (adj_of_mem_activeEdges (Finset.mem_filter.mp he).1)
        split_ifs
        · linarith
        · linarith [hb.2]
  have h4 : 0 ≤ ∏ e ∈ s.g.activeEdges.filter
        (fun e => ¬ (s.target e.1 e.2 = 1 ∧ s.g.β e.1 e.2 ≠ 1)),
        (if x e.1 = x e.2 then s.g.β e.1 e.2 else 1) := by
    refine Finset.prod_nonneg ?_
    intro e he
    have hb := sb_beta_bounds s hvalid
      (adj_of_mem_activeEdges (Finset.mem_filter.mp he).1)
    split_ifs
    · exact hb.1
    · exact zero_le_one
  rw [h1, h2, one_mul]
  exact mul_le_mul_of_nonneg_right h3 h4

/-- **(eq:separate), lower half.**  Setting the modified factors back to their
original values loses at most the factor `1 - 2mθ`. -/
theorem separate_lower (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η)
    (hη1 : s.η < 1) :
    (1 - 2 * (s.g.activeEdges.card : ℚ) * s.θ)
        * pfOn s.g.L s.g.activeEdges (sep_w s) Finset.univ ≤ s.g.Z := by
  have hpen := modified_penalty_le s hvalid hη0 hη1
  have hnn : 0 ≤ pfOn s.g.L s.g.activeEdges (sep_w s) Finset.univ := by
    unfold pfOn
    refine Finset.sum_nonneg ?_
    intro x _
    refine Finset.prod_nonneg ?_
    intro e he
    exact sb_sep_w_nonneg s hvalid ((pf_mem_onSet _ _ e).mp he).1 _ _
  have hmain : (1 - ∑ e ∈ s.g.activeEdges.filter
        (fun e => s.target e.1 e.2 = 1 ∧ s.g.β e.1 e.2 ≠ 1), (1 - s.g.β e.1 e.2))
        * pfOn s.g.L s.g.activeEdges (sep_w s) Finset.univ ≤ s.g.Z := by
    rw [Z_eq_pfOn]
    unfold pfOn
    rw [pf_onSet_univ, Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro x _
    exact sb_prod_lower s hvalid x
  calc (1 - 2 * (s.g.activeEdges.card : ℚ) * s.θ)
        * pfOn s.g.L s.g.activeEdges (sep_w s) Finset.univ
      ≤ (1 - ∑ e ∈ s.g.activeEdges.filter
          (fun e => s.target e.1 e.2 = 1 ∧ s.g.β e.1 e.2 ≠ 1), (1 - s.g.β e.1 e.2))
          * pfOn s.g.L s.g.activeEdges (sep_w s) Finset.univ :=
        mul_le_mul_of_nonneg_right (by linarith) hnn
    _ ≤ s.g.Z := hmain

end Forest.Est
