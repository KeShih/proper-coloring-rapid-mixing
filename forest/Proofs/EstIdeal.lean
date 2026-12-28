import Proofs.EstDom

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Est
open Forest Forest.Estimator Forest.Bit

/-!
# Est: ideal mirrors of the estimator's draws

Each `Draw` program of `Targets/Estimator.lean` (`Setup.refresh`, `Setup.step`, `Setup.sample`,
`Setup.meanRatio`, `Setup.oneBatch`) is mirrored, line by line, in the `FDist` monad of
`Proofs/EstDom.lean`, with `toss ↦ FDist.coin`, `bits k ↦ FDist.unif k`,
`flag p ↦ FDist.bern (p : ℝ)`, `pure ↦ FDist.dirac`, `select ↦ FDist.select`,
`List.mapM ↦ FDist.mapM`, `List.foldlM ↦ FDist.foldlM` (same lists, same `flipSet`).

* `seq_*`: each program is sequential (`Seq`);
* `dom_*`: each program is dominated by its mirror (`Dom`): on a uniform tape of any length, the
  probability of a successful run with outcome in `S` is at most the mirror's mass of `S`;
* `total_*D`: each mirror is a probability distribution (total mass `1`).
-/

/-! ### The mirrors. -/

/-- Ideal mirror of `Setup.refresh`. -/
def refreshD (s : Estimator.Setup) (γ : Fin s.g.n → Fin s.g.n → ℚ) (x : Fin s.g.n → ℕ)
    (a b : ℕ) : FDist (Fin s.g.n → ℕ) :=
  if a = b then FDist.dirac x else
  let Y := s.eligible x a b
  let A := Y.sort (· ≤ ·)
  let E := (onSet s.g.activeEdges Y).filter fun e => x e.1 ≠ x e.2
  (FDist.select A (fun i => if x i = s.blank i then FDist.dirac true
      else FDist.bern ((s.blankWeight : ℚ) : ℝ))).bind fun enabled =>
  (FDist.select (E.sort (fun i j => Prod.Lex (· < ·) (· ≤ ·) i j))
      (fun e => FDist.bern ((1 - γ e.1 e.2 : ℚ) : ℝ))).bind fun imposed =>
  (FDist.select A (fun _ => FDist.coin)).bind fun orient =>
  let flip := s.flipSet x a b enabled orient imposed
  FDist.dirac fun i => if i ∈ flip then exchange a b (x i) else x i

/-- Ideal mirror of `Setup.step`. -/
def stepD (s : Estimator.Setup) (γ : Fin s.g.n → Fin s.g.n → ℚ) (x : Fin s.g.n → ℕ) :
    FDist (Fin s.g.n → ℕ) :=
  FDist.coin.bind fun move =>
    if !move then FDist.dirac x else
    (FDist.unif s.r).bind fun a => (FDist.unif s.r).bind fun b =>
      match s.labels[a]?, s.labels[b]? with
      | some c, some d => refreshD s γ x c d
      | _, _ => FDist.dirac x

/-- Ideal mirror of `Setup.sample`. -/
def sampleD (s : Estimator.Setup) (v : Fin s.g.n) (j : ℕ) : FDist (Fin s.g.n → ℕ) :=
  FDist.foldlM (List.range s.stepsPerSample) (fun x _ => stepD s (s.schedule v j) x) s.blank

/-- Ideal mirror of `Setup.meanRatio`. -/
def meanRatioD (s : Estimator.Setup) (v : Fin s.g.n) (j : ℕ) : FDist ℚ :=
  (FDist.mapM (List.range s.J) fun _ =>
      (sampleD s v j).bind fun x => FDist.dirac (s.siteSum v (j+1) x / s.siteSum v j x)).bind
    fun ys => FDist.dirac (ys.sum / s.J)

/-- Ideal mirror of `Setup.oneBatch`. -/
def oneBatchD (s : Estimator.Setup) : FDist ℚ :=
  let z₀ := ∏ i ∈ s.remainder, ((s.g.L i).card + s.blankWeight : ℚ)
  (FDist.mapM (s.remainder.sort (· ≤ ·)) fun v =>
      (FDist.mapM (List.range s.k) (meanRatioD s v)).bind fun byStage =>
        FDist.dirac byStage.prod).bind
    fun bySite => FDist.dirac (z₀ * bySite.prod)

/-! ### Shapes of the tape-level programs. -/

theorem id_refresh_eq (s : Estimator.Setup) (γ : Fin s.g.n → Fin s.g.n → ℚ)
    (x : Fin s.g.n → ℕ) (a b : ℕ) :
    s.refresh γ x a b = if a = b then pure x else
      (select ((s.eligible x a b).sort (· ≤ ·))
          (fun i => if x i = s.blank i then pure true else flag s.blankWeight) >>= fun enabled =>
        select (((onSet s.g.activeEdges (s.eligible x a b)).filter fun e => x e.1 ≠ x e.2).sort
            (fun i j => Prod.Lex (· < ·) (· ≤ ·) i j)) (fun e => flag (1 - γ e.1 e.2))
          >>= fun imposed =>
        select ((s.eligible x a b).sort (· ≤ ·)) (fun _ => toss) >>= fun orient =>
        pure (fun i => if i ∈ s.flipSet x a b enabled orient imposed
          then exchange a b (x i) else x i)) := rfl

theorem id_refreshD_eq (s : Estimator.Setup) (γ : Fin s.g.n → Fin s.g.n → ℚ)
    (x : Fin s.g.n → ℕ) (a b : ℕ) :
    refreshD s γ x a b = if a = b then FDist.dirac x else
      (FDist.select ((s.eligible x a b).sort (· ≤ ·))
          (fun i => if x i = s.blank i then FDist.dirac true
            else FDist.bern ((s.blankWeight : ℚ) : ℝ))).bind fun enabled =>
        (FDist.select (((onSet s.g.activeEdges (s.eligible x a b)).filter
            fun e => x e.1 ≠ x e.2).sort (fun i j => Prod.Lex (· < ·) (· ≤ ·) i j))
          (fun e => FDist.bern ((1 - γ e.1 e.2 : ℚ) : ℝ))).bind fun imposed =>
        (FDist.select ((s.eligible x a b).sort (· ≤ ·)) (fun _ => FDist.coin)).bind fun orient =>
        FDist.dirac (fun i => if i ∈ s.flipSet x a b enabled orient imposed
          then exchange a b (x i) else x i) := rfl

theorem id_step_eq (s : Estimator.Setup) (γ : Fin s.g.n → Fin s.g.n → ℚ) (x : Fin s.g.n → ℕ) :
    s.step γ x = (toss >>= fun move => if !move then pure x else
      (bits s.r >>= fun a => bits s.r >>= fun b =>
        match s.labels[a]?, s.labels[b]? with
        | some c, some d => s.refresh γ x c d
        | _, _ => pure x)) := rfl

theorem id_sample_eq (s : Estimator.Setup) (v : Fin s.g.n) (j : ℕ) :
    s.sample v j = (List.range s.stepsPerSample).foldlM
      (fun x _ => s.step (s.schedule v j) x) s.blank := rfl

theorem id_meanRatio_eq (s : Estimator.Setup) (v : Fin s.g.n) (j : ℕ) :
    s.meanRatio v j = ((List.range s.J).mapM (fun _ =>
        s.sample v j >>= fun x => pure (s.siteSum v (j+1) x / s.siteSum v j x))
      >>= fun ys => pure (ys.sum / s.J)) := rfl

theorem id_oneBatch_eq (s : Estimator.Setup) :
    s.oneBatch = ((s.remainder.sort (· ≤ ·)).mapM (fun v =>
        (List.range s.k).mapM (s.meanRatio v) >>= fun byStage => pure byStage.prod)
      >>= fun bySite =>
        pure ((∏ i ∈ s.remainder, ((s.g.L i).card + s.blankWeight : ℚ)) * bySite.prod)) := rfl

/-! ### Sequentiality. -/

theorem seq_refresh (s : Estimator.Setup) (γ : Fin s.g.n → Fin s.g.n → ℚ) (x : Fin s.g.n → ℕ)
    (a b : ℕ) : Seq (s.refresh γ x a b) := by
  rw [id_refresh_eq]
  refine do_seq_ite _ (seq_pure x) ?_
  exact seq_bind (seq_select _ _ fun _ => do_seq_ite _ (seq_pure true) (seq_flag _))
    fun _ => seq_bind (seq_select _ _ fun _ => seq_flag _)
    fun _ => seq_bind (seq_select _ _ fun _ => seq_toss) fun _ => seq_pure _

theorem id_seq_match (s : Estimator.Setup) (γ : Fin s.g.n → Fin s.g.n → ℚ) (x : Fin s.g.n → ℕ)
    (a b : ℕ) :
    Seq (match s.labels[a]?, s.labels[b]? with
        | some c, some d => s.refresh γ x c d
        | _, _ => pure x) := by
  rcases s.labels[a]? with _ | c <;> rcases s.labels[b]? with _ | d
  · exact seq_pure x
  · exact seq_pure x
  · exact seq_pure x
  · exact seq_refresh s γ x c d

theorem seq_step (s : Estimator.Setup) (γ : Fin s.g.n → Fin s.g.n → ℚ) (x : Fin s.g.n → ℕ) :
    Seq (s.step γ x) := by
  rw [id_step_eq]
  exact seq_bind seq_toss fun _ => do_seq_ite _ (seq_pure x)
    (seq_bind (seq_bits _) fun a => seq_bind (seq_bits _) fun b => id_seq_match s γ x a b)

theorem seq_sample (s : Estimator.Setup) (v : Fin s.g.n) (j : ℕ) : Seq (s.sample v j) := by
  rw [id_sample_eq]
  exact seq_foldlM _ _ (fun y _ => seq_step s _ y) _

theorem seq_meanRatio (s : Estimator.Setup) (v : Fin s.g.n) (j : ℕ) : Seq (s.meanRatio v j) := by
  rw [id_meanRatio_eq]
  exact seq_bind (seq_mapM _ _ fun _ => seq_bind (seq_sample s v j) fun _ => seq_pure _)
    fun _ => seq_pure _

theorem seq_oneBatch (s : Estimator.Setup) : Seq s.oneBatch := by
  rw [id_oneBatch_eq]
  exact seq_bind (seq_mapM _ _ fun v =>
      seq_bind (seq_mapM _ _ fun j => seq_meanRatio s v j) fun _ => seq_pure _)
    fun _ => seq_pure _

/-! ### Domination. -/

theorem dom_refresh (s : Estimator.Setup) (γ : Fin s.g.n → Fin s.g.n → ℚ) (x : Fin s.g.n → ℕ)
    (a b : ℕ) : Dom (s.refresh γ x a b) (refreshD s γ x a b) := by
  rw [id_refresh_eq, id_refreshD_eq]
  refine do_dom_ite _ (dom_pure x) ?_
  refine do_dom_bind (seq_select _ _ fun _ => do_seq_ite _ (seq_pure true) (seq_flag _))
    (do_dom_select _ _ _ (fun _ => do_seq_ite _ (seq_pure true) (seq_flag _))
      fun _ _ => do_dom_ite _ (dom_pure true) (dom_flag _)) fun enabled _ => ?_
  refine do_dom_bind (seq_select _ _ fun _ => seq_flag _)
    (do_dom_select _ _ _ (fun _ => seq_flag _) fun _ _ => dom_flag _) fun imposed _ => ?_
  exact do_dom_bind (seq_select _ _ fun _ => seq_toss)
    (do_dom_select _ _ _ (fun _ => seq_toss) fun _ _ => dom_toss) fun orient _ => dom_pure _

theorem id_dom_match (s : Estimator.Setup) (γ : Fin s.g.n → Fin s.g.n → ℚ) (x : Fin s.g.n → ℕ)
    (a b : ℕ) :
    Dom (match s.labels[a]?, s.labels[b]? with
        | some c, some d => s.refresh γ x c d
        | _, _ => pure x)
      (match s.labels[a]?, s.labels[b]? with
        | some c, some d => refreshD s γ x c d
        | _, _ => FDist.dirac x) := by
  rcases s.labels[a]? with _ | c <;> rcases s.labels[b]? with _ | d
  · exact dom_pure x
  · exact dom_pure x
  · exact dom_pure x
  · exact dom_refresh s γ x c d

theorem dom_step (s : Estimator.Setup) (γ : Fin s.g.n → Fin s.g.n → ℚ) (x : Fin s.g.n → ℕ) :
    Dom (s.step γ x) (stepD s γ x) := by
  rw [id_step_eq]
  unfold stepD
  exact do_dom_bind seq_toss dom_toss fun _ _ => do_dom_ite _ (dom_pure x)
    (do_dom_bind (seq_bits _) (dom_bits _) fun a _ =>
      do_dom_bind (seq_bits _) (dom_bits _) fun b _ => id_dom_match s γ x a b)

theorem dom_sample (s : Estimator.Setup) (v : Fin s.g.n) (j : ℕ) :
    Dom (s.sample v j) (sampleD s v j) := by
  rw [id_sample_eq]
  exact dom_foldlM _ _ _ (fun y _ => seq_step s _ y) (fun y _ _ => dom_step s _ y) _

theorem dom_meanRatio (s : Estimator.Setup) (v : Fin s.g.n) (j : ℕ) :
    Dom (s.meanRatio v j) (meanRatioD s v j) := by
  rw [id_meanRatio_eq]
  exact do_dom_bind (seq_mapM _ _ fun _ => seq_bind (seq_sample s v j) fun _ => seq_pure _)
    (dom_mapM _ _ _ (fun _ => seq_bind (seq_sample s v j) fun _ => seq_pure _)
      fun _ _ => dom_map _ (seq_sample s v j) (dom_sample s v j)) fun _ _ => dom_pure _

theorem dom_oneBatch (s : Estimator.Setup) : Dom s.oneBatch (oneBatchD s) := by
  rw [id_oneBatch_eq]
  exact do_dom_bind (seq_mapM _ _ fun v =>
      seq_bind (seq_mapM _ _ fun j => seq_meanRatio s v j) fun _ => seq_pure _)
    (dom_mapM _ _ _ (fun v =>
        seq_bind (seq_mapM _ _ fun j => seq_meanRatio s v j) fun _ => seq_pure _)
      fun v _ => dom_map _ (seq_mapM _ _ fun j => seq_meanRatio s v j)
        (dom_mapM _ _ _ (fun j => seq_meanRatio s v j) fun j _ => dom_meanRatio s v j))
    fun _ _ => dom_pure _

/-- The success probability of one batch with an outcome in `S`, on a uniform tape of any length,
is at most the ideal mass of `S`. -/
theorem dom_oneBatch_window (s : Estimator.Setup) (N : ℕ) (S : ℚ → Prop) :
    prN N s.oneBatch S ≤ (oneBatchD s).mass S :=
  dom_oneBatch s N S

/-! ### Total mass. -/

/-- The total mass of a finitely supported distribution. -/
def FDist.total {α : Type} (D : FDist α) : ℝ := D.mass (fun _ => True)

theorem FDist.total_dirac {α : Type} (a : α) : (FDist.dirac a).total = 1 := by
  unfold FDist.total
  rw [FDist.mass_dirac, if_pos trivial]

theorem FDist.total_coin : FDist.coin.total = 1 := by
  unfold FDist.total
  rw [FDist.mass_coin, if_pos trivial]
  norm_num

theorem FDist.total_bern (q : ℝ) : (FDist.bern q).total = 1 := by
  unfold FDist.total
  rw [FDist.mass_bern, if_pos trivial, if_pos trivial]
  ring

theorem FDist.total_unif (k : ℕ) : (FDist.unif k).total = 1 := by
  unfold FDist.total
  rw [FDist.mass_true]
  have h : ∀ j ∈ (FDist.unif k).supp, (FDist.unif k).w j = 1 / 2 ^ k := by
    intro j hj
    change j ∈ Finset.range (2 ^ k) at hj
    rw [Finset.mem_range] at hj
    change (if j < 2 ^ k then (1:ℝ) / 2 ^ k else 0) = _
    rw [if_pos hj]
  rw [Finset.sum_congr rfl h, Finset.sum_const]
  change (Finset.range (2 ^ k)).card • ((1:ℝ) / 2 ^ k) = 1
  rw [Finset.card_range, nsmul_eq_mul]
  push_cast
  field_simp

theorem FDist.total_bind {α β : Type} (D : FDist α) (f : α → FDist β)
    (hf : ∀ a ∈ D.supp, (f a).total = 1) : (D.bind f).total = D.total := by
  unfold FDist.total
  rw [FDist.mass_bind, FDist.mass_true]
  refine Finset.sum_congr rfl fun a ha => ?_
  have h := hf a ha
  unfold FDist.total at h
  rw [h, mul_one]

theorem id_total_bind_one {α β : Type} {D : FDist α} {f : α → FDist β} (hD : D.total = 1)
    (hf : ∀ a ∈ D.supp, (f a).total = 1) : (D.bind f).total = 1 := by
  rw [FDist.total_bind D f hf, hD]

theorem id_total_filterM {α : Type} (xs : List α) (P : α → FDist Bool)
    (hP : ∀ x, (P x).total = 1) : (FDist.filterM xs P).total = 1 := by
  induction xs with
  | nil => exact FDist.total_dirac _
  | cons x xs ih =>
    exact id_total_bind_one (hP x) fun _ _ => id_total_bind_one ih fun _ _ => FDist.total_dirac _

theorem id_total_select {α : Type} (xs : List α) (P : α → FDist Bool)
    (hP : ∀ x, (P x).total = 1) : (FDist.select xs P).total = 1 :=
  id_total_bind_one (id_total_filterM xs P hP) fun _ _ => FDist.total_dirac _

theorem id_total_mapM {α β : Type} (xs : List α) (F : α → FDist β)
    (hF : ∀ x, (F x).total = 1) : (FDist.mapM xs F).total = 1 := by
  induction xs with
  | nil => exact FDist.total_dirac _
  | cons x xs ih =>
    exact id_total_bind_one (hF x) fun _ _ => id_total_bind_one ih fun _ _ => FDist.total_dirac _

theorem id_total_foldlM {α β : Type} (xs : List α) (G : β → α → FDist β)
    (hG : ∀ b x, (G b x).total = 1) (b₀ : β) : (FDist.foldlM xs G b₀).total = 1 := by
  induction xs generalizing b₀ with
  | nil => exact FDist.total_dirac _
  | cons x xs ih => exact id_total_bind_one (hG b₀ x) fun b _ => ih b

theorem total_refreshD (s : Estimator.Setup) (γ : Fin s.g.n → Fin s.g.n → ℚ)
    (x : Fin s.g.n → ℕ) (a b : ℕ) : (refreshD s γ x a b).total = 1 := by
  rw [id_refreshD_eq]
  by_cases h : a = b
  · rw [if_pos h]
    exact FDist.total_dirac x
  · rw [if_neg h]
    refine id_total_bind_one (id_total_select _ _ fun i => ?_) fun _ _ =>
      id_total_bind_one (id_total_select _ _ fun _ => FDist.total_bern _) fun _ _ =>
        id_total_bind_one (id_total_select _ _ fun _ => FDist.total_coin) fun _ _ =>
          FDist.total_dirac _
    by_cases hi : x i = s.blank i
    · rw [if_pos hi]
      exact FDist.total_dirac _
    · rw [if_neg hi]
      exact FDist.total_bern _

theorem total_stepD (s : Estimator.Setup) (γ : Fin s.g.n → Fin s.g.n → ℚ) (x : Fin s.g.n → ℕ) :
    (stepD s γ x).total = 1 := by
  unfold stepD
  refine id_total_bind_one FDist.total_coin fun move _ => ?_
  cases move
  · exact FDist.total_dirac x
  · refine id_total_bind_one (FDist.total_unif _) fun a _ =>
      id_total_bind_one (FDist.total_unif _) fun b _ => ?_
    rcases s.labels[a]? with _ | c <;> rcases s.labels[b]? with _ | d
    · exact FDist.total_dirac x
    · exact FDist.total_dirac x
    · exact FDist.total_dirac x
    · exact total_refreshD s γ x c d

theorem total_sampleD (s : Estimator.Setup) (v : Fin s.g.n) (j : ℕ) :
    (sampleD s v j).total = 1 :=
  id_total_foldlM _ _ (fun y _ => total_stepD s _ y) _

theorem total_meanRatioD (s : Estimator.Setup) (v : Fin s.g.n) (j : ℕ) :
    (meanRatioD s v j).total = 1 :=
  id_total_bind_one (id_total_mapM _ _ fun _ =>
      id_total_bind_one (total_sampleD s v j) fun _ _ => FDist.total_dirac _)
    fun _ _ => FDist.total_dirac _

theorem total_oneBatchD (s : Estimator.Setup) : (oneBatchD s).total = 1 :=
  id_total_bind_one (id_total_mapM _ _ fun v =>
      id_total_bind_one (id_total_mapM _ _ fun j => total_meanRatioD s v j) fun _ _ =>
        FDist.total_dirac _)
    fun _ _ => FDist.total_dirac _

end Forest.Est
