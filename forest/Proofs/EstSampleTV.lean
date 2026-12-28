import Proofs.EstTransport
import Proofs.EstHBatch
import Proofs.EstProp113

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Est
open Forest Forest.Estimator Forest.Bit
open Potts Potts.Sampling ColoringFiveQuarters Finset

/-!
# Est: the sampler's accuracy, and Proposition 11.3

* `sampleD_w_eq`: the ideal law `sampleD s v j` of one sample (`stepsPerSample` steps of `stepD`
  from the all-blank state) is, read through the dictionary `toArc`, the `stepsPerSample`-step law
  `markovPow` of the archive's full-refresh chain `kfull` from the archive's all-blank state
  (`toArc_blank`), on the archive's support; `sampleD_supp`: it lives on the sampler states.
* `sampleD_l1_le`: the `ℓ¹` distance between `sampleD s v j` and the stage law `piD s v j` is at
  most `ψ`: `piD` is the archive's normalized weight read through `toArc`, and `kfull_l1` with
  `l₀ = a = λ = blankWeight`, `Q = s.g.Q`, `η = ψ/2`, `t = stepsPerSample`; the spare condition
  holds because the schedule dominates the target factor (`sv_spare_nonneg`), and the step count
  dominates the real mixing bound because `log x ≤ cLog x` for `x ≥ 1`. The hypotheses
  `v ∈ remainder`, `j < k` give `h ≥ 1`, `k ≥ 1`, hence `ψ > 0` (`sv_psi_pos`); without them `ψ`
  may be `1/0 = 0`.
* `estimator_correct`: Proposition 11.3, from `estimator_relative` and `hbatch_of_tv`.
-/

/-! ## Side conditions of the archive chain -/

theorem sv_hβ (s : Estimator.Setup) (hvalid : s.g.valid) (v : Fin s.g.n) (j : ℕ) :
    ∀ e ∈ (arcG s).edgeFinset,
      0 ≤ arcBeta s (s.schedule v j) e ∧ arcBeta s (s.schedule v j) e ≤ 1 := by
  intro e he
  induction e using Sym2.ind with
  | h u w =>
    rw [tr_mem_edgeFinset] at he
    have hadj : s.g.graph.Adj (min u.1 w.1) (max u.1 w.1) := by
      rcases le_total u.1 w.1 with h | h
      · rw [min_eq_left h, max_eq_right h]
        exact he
      · rw [min_eq_right h, max_eq_left h]
        exact he.symm
    have h := st_sched_nonneg s hvalid v j hadj
    change (0 : ℝ) ≤ ((s.schedule v j (min u.1 w.1) (max u.1 w.1) : ℚ) : ℝ) ∧
      ((s.schedule v j (min u.1 w.1) (max u.1 w.1) : ℚ) : ℝ) ≤ 1
    exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

theorem sv_hlam (s : Estimator.Setup) (hη0 : 0 < s.η) (hη1 : s.η < 1) :
    ∀ i, 0 < arcLam s i ∧ arcLam s i ≤ 1 := fun _ =>
  ⟨show (0 : ℝ) < ((s.blankWeight : ℚ) : ℝ) by exact_mod_cast blankWeight_pos s hη0,
    show ((s.blankWeight : ℚ) : ℝ) ≤ 1 by exact_mod_cast tr_blankWeight_le_one s hη0 hη1⟩

theorem sv_hlam' (s : Estimator.Setup) (hη0 : 0 < s.η) (hη1 : s.η < 1) :
    ∀ i, 0 ≤ arcLam s i ∧ arcLam s i ≤ 1 := fun i =>
  ⟨(sv_hlam s hη0 hη1 i).1.le, (sv_hlam s hη0 hη1 i).2⟩

/-! ## Reindexing sampler states by archive states -/

theorem sv_image_toArc (s : Estimator.Setup) :
    (chainStates s).image (toArc s) = states (arcA s) (arcP s) := by
  ext z
  constructor
  · intro hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    exact toArc_mem_states hx
  · intro hz
    obtain ⟨x, hx, rfl⟩ := toArc_surj s z hz
    exact Finset.mem_image_of_mem _ hx

theorem sv_sum_chain (s : Estimator.Setup) (H : (RV s → ℕ) → ℝ) :
    ∑ x ∈ chainStates s, H (toArc s x) = ∑ z ∈ states (arcA s) (arcP s), H z := by
  rw [← sv_image_toArc, Finset.sum_image]
  intro x hx y hy h
  exact toArc_injOn s hx hy h

/-- The archive's all-blank state is the image of the sampler's. -/
theorem toArc_blank (s : Estimator.Setup) : toArc s s.blank = Potts.blank (arcP s) := by
  funext i
  exact tr_relabel_blank' s i

theorem sv_blank_supp (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η)
    (hη1 : s.η < 1) (v : Fin s.g.n) (j : ℕ) :
    toArc s s.blank ∈ supp (arcG s) (arcBeta s (s.schedule v j)) (arcLam s) (arcA s) (arcP s) := by
  rw [toArc_blank]
  exact blank_mem_supp (arcA_subset s) (sv_hβ s hvalid v j) (sv_hlam s hη0 hη1)

/-- Archive states outside the support have weight `0`. -/
theorem sv_weight_zero (s : Estimator.Setup) (hvalid : s.g.valid) (v : Fin s.g.n) (j : ℕ)
    {z : RV s → ℕ} (hz : z ∈ states (arcA s) (arcP s))
    (hz' : z ∉ supp (arcG s) (arcBeta s (s.schedule v j)) (arcLam s) (arcA s) (arcP s)) :
    weight (arcG s) (arcBeta s (s.schedule v j)) (arcLam s) (arcA s) (arcP s) z = 0 := by
  obtain ⟨x, hx, rfl⟩ := toArc_surj s z hz
  have h0 : 0 ≤ weight (arcG s) (arcBeta s (s.schedule v j)) (arcLam s) (arcA s) (arcP s)
      (toArc s x) := by
    rw [← stageW_eq_weight s v j hx]
    exact_mod_cast stageW_nonneg s hvalid v j x
  have h1 : ¬ 0 < weight (arcG s) (arcBeta s (s.schedule v j)) (arcLam s) (arcA s) (arcP s)
      (toArc s x) := fun h => hz' (Finset.mem_filter.mpr ⟨hz, h⟩)
  exact le_antisymm (not_lt.mp h1) h0

/-! ## Powers of a kernel -/

theorem sv_markovPow_zero_eq {α : Type*} [DecidableEq α] (Ω : Finset α) (M : α → α → ℝ)
    (x y : α) : markovPow Ω M 0 x y = if x = y then 1 else 0 := rfl

theorem sv_markovPow_succ {α : Type*} [DecidableEq α] (Ω : Finset α) (M : α → α → ℝ) (t : ℕ)
    (x y : α) : markovPow Ω M (t + 1) x y = ∑ z ∈ Ω, M x z * markovPow Ω M t z y := rfl

/-- From inside `Ω`, the powers never reach a point outside `Ω`. -/
theorem sv_markovPow_zero {α : Type*} [DecidableEq α] (Ω : Finset α) (M : α → α → ℝ) (t : ℕ)
    {x z : α} (hx : x ∈ Ω) (hz : z ∉ Ω) : markovPow Ω M t x z = 0 := by
  induction t generalizing x with
  | zero =>
    rw [sv_markovPow_zero_eq, if_neg]
    intro h
    exact hz (h ▸ hx)
  | succ t ih =>
    rw [sv_markovPow_succ]
    exact Finset.sum_eq_zero fun w hw => by rw [ih hw, mul_zero]

/-! ## The law of one sample -/

theorem sv_foldlM_supp (s : Estimator.Setup) (γ : Fin s.g.n → Fin s.g.n → ℚ) (l : List ℕ)
    {x : Fin s.g.n → ℕ} (hx : x ∈ chainStates s) :
    (FDist.foldlM l (fun x _ => stepD s γ x) x).supp ⊆ chainStates s := by
  induction l generalizing x with
  | nil =>
    intro y hy
    have hy' : y ∈ (FDist.dirac x).supp := hy
    rw [tr_mem_dirac_supp hy']
    exact hx
  | cons a l ih =>
    intro y hy
    have hy' : y ∈ ((stepD s γ x).bind fun b =>
        FDist.foldlM l (fun x _ => stepD s γ x) b).supp := hy
    obtain ⟨b, hb, hy''⟩ := tr_mem_bind_supp _ _ hy'
    exact ih (stepD_supp s γ hx b hb) hy''

/-- The sampler's law is supported on the sampler states. -/
theorem sampleD_supp (s : Estimator.Setup) (v : Fin s.g.n) (j : ℕ) :
    (sampleD s v j).supp ⊆ chainStates s :=
  sv_foldlM_supp s (s.schedule v j) _ (st_blank_mem s)

theorem sv_foldlM_w (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η) (hη1 : s.η < 1)
    (v : Fin s.g.n) (j : ℕ) (l : List ℕ) {x y : Fin s.g.n → ℕ} (hx : x ∈ chainStates s)
    (hxs : toArc s x ∈ supp (arcG s) (arcBeta s (s.schedule v j)) (arcLam s) (arcA s) (arcP s))
    (hy : y ∈ chainStates s) :
    (FDist.foldlM l (fun x _ => stepD s (s.schedule v j) x) x).w y =
      markovPow (supp (arcG s) (arcBeta s (s.schedule v j)) (arcLam s) (arcA s) (arcP s))
        (kfull (arcG s) (arcBeta s (s.schedule v j)) (arcLam s) (arcA s) (arcP s) s.r)
        l.length (toArc s x) (toArc s y) := by
  induction l generalizing x with
  | nil =>
    change (FDist.dirac x).w y = _
    rw [tr_w_dirac, List.length_nil, sv_markovPow_zero_eq]
    by_cases h : y = x
    · rw [if_pos h, if_pos (by rw [h])]
    · rw [if_neg h, if_neg (fun h' => h (toArc_injOn s hy hx h'.symm))]
  | cons a l ih =>
    change ((stepD s (s.schedule v j) x).bind fun b =>
        FDist.foldlM l (fun x _ => stepD s (s.schedule v j) x) b).w y = _
    rw [tr_w_bind, tr_E_sub _ _ (fun b hb => stepD_supp s (s.schedule v j) hx b hb),
      List.length_cons, sv_markovPow_succ]
    have key : ∀ b ∈ chainStates s,
        (stepD s (s.schedule v j) x).w b *
            (FDist.foldlM l (fun x _ => stepD s (s.schedule v j) x) b).w y =
          kfull (arcG s) (arcBeta s (s.schedule v j)) (arcLam s) (arcA s) (arcP s) s.r
              (toArc s x) (toArc s b) *
            markovPow (supp (arcG s) (arcBeta s (s.schedule v j)) (arcLam s) (arcA s) (arcP s))
              (kfull (arcG s) (arcBeta s (s.schedule v j)) (arcLam s) (arcA s) (arcP s) s.r)
              l.length (toArc s b) (toArc s y) := by
      intro b hb
      rw [stepD_schedule_eq_kfull s hvalid hη0 hη1 v j hx hb]
      by_cases hbs : toArc s b ∈
          supp (arcG s) (arcBeta s (s.schedule v j)) (arcLam s) (arcA s) (arcP s)
      · rw [ih hb hbs]
      · rw [kf_kfull_eq_zero (arcA_subset s) (sv_hβ s hvalid v j) (sv_hlam' s hη0 hη1) hxs hbs,
          zero_mul, zero_mul]
    rw [Finset.sum_congr rfl key,
      sv_sum_chain s (fun z =>
        kfull (arcG s) (arcBeta s (s.schedule v j)) (arcLam s) (arcA s) (arcP s) s.r
            (toArc s x) z *
          markovPow (supp (arcG s) (arcBeta s (s.schedule v j)) (arcLam s) (arcA s) (arcP s))
            (kfull (arcG s) (arcBeta s (s.schedule v j)) (arcLam s) (arcA s) (arcP s) s.r)
            l.length z (toArc s y))]
    refine (Finset.sum_subset supp_subset fun z _ hz' => ?_).symm
    rw [kf_kfull_eq_zero (arcA_subset s) (sv_hβ s hvalid v j) (sv_hlam' s hη0 hη1) hxs hz',
      zero_mul]

/-- **The law of one sample is the `stepsPerSample`-step law of the archive's chain.** -/
theorem sampleD_w_eq (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η) (hη1 : s.η < 1)
    (v : Fin s.g.n) (j : ℕ) {y : Fin s.g.n → ℕ} (hy : y ∈ chainStates s) :
    (sampleD s v j).w y = markovPow (supp (arcG s) (arcBeta s (s.schedule v j)) (arcLam s) (arcA s) (arcP s))
      (kfull (arcG s) (arcBeta s (s.schedule v j)) (arcLam s) (arcA s) (arcP s) s.r)
      s.stepsPerSample (toArc s s.blank) (toArc s y) := by
  have h := sv_foldlM_w s hvalid hη0 hη1 v j (List.range s.stepsPerSample) (st_blank_mem s)
    (sv_blank_supp s hvalid hη0 hη1 v j) hy
  rw [List.length_range] at h
  exact h

/-! ## The spare condition -/

theorem sv_target_le_sched (s : Estimator.Setup) (hvalid : s.g.valid) (v : Fin s.g.n) (j : ℕ)
    {a b : Fin s.g.n} (hadj : s.g.graph.Adj a b) : s.target a b ≤ s.schedule v j a b := by
  obtain ⟨_, h1, -⟩ := target_mem_unit s hvalid hadj
  obtain ⟨hu0, -⟩ := u_mem s j
  unfold Estimator.Setup.schedule
  dsimp only
  split_ifs
  · exact le_rfl
  · exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h1) hu0)
  · exact h1

theorem sv_target_le_arcBeta (s : Estimator.Setup) (hvalid : s.g.valid) (v : Fin s.g.n) (j : ℕ)
    {i w : RV s} (hadj : s.g.graph.Adj i.1 w.1) :
    ((s.target i.1 w.1 : ℚ) : ℝ) ≤ arcBeta s (s.schedule v j) s(i, w) := by
  change ((s.target i.1 w.1 : ℚ) : ℝ) ≤ ((s.schedule v j (min i.1 w.1) (max i.1 w.1) : ℚ) : ℝ)
  have h : s.target i.1 w.1 ≤ s.schedule v j (min i.1 w.1) (max i.1 w.1) := by
    rcases le_total i.1 w.1 with h | h
    · rw [min_eq_left h, max_eq_right h]
      exact sv_target_le_sched s hvalid v j hadj
    · rw [min_eq_right h, max_eq_left h, target_symm s hvalid hadj]
      exact sv_target_le_sched s hvalid v j hadj.symm
  exact_mod_cast h

theorem sv_effSpare_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (β : Sym2 V → ℝ) (A : V → Finset ℕ) (i : V) :
    effSpare G β A i = ((A i).card : ℝ) - ∑ w ∈ G.neighborFinset i, (1 - β s(i, w)) := by
  have himg : G.incidenceFinset i = (G.neighborFinset i).image (fun w => s(i, w)) := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [SimpleGraph.mem_incidenceFinset, Finset.mem_image,
        SimpleGraph.mem_neighborFinset]
      constructor
      · intro he
        rcases (SimpleGraph.mk'_mem_incidenceSet_iff G).1 he with ⟨hab, hi⟩
        rcases hi with rfl | rfl
        · exact ⟨b, hab, rfl⟩
        · exact ⟨a, hab.symm, Sym2.eq_swap⟩
      · rintro ⟨w, hw, hwe⟩
        rw [← hwe]
        exact (SimpleGraph.mk'_mem_incidenceSet_left_iff G).2 hw
  unfold effSpare
  rw [himg, Finset.sum_image]
  intro a _ b _ h
  exact Sym2.congr_right.1 h

/-- Membership in a neighbour finset, in the generic context of `sv_effSpare_eq` (so that the
`Fintype` instance of the neighbour set is the one `effSpare` produces). -/
theorem sv_adj_of_mem_nbrF {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {i w : V} (hw : w ∈ G.neighborFinset i) : G.Adj i w :=
  (G.mem_neighborFinset i w).mp hw

theorem sv_card_arcA (s : Estimator.Setup) (i : RV s) : (arcA s i).card = (s.g.L i.1).card := by
  unfold arcA
  refine Finset.card_image_of_injOn ?_
  intro c hc c' _ h
  exact tr_rank_inj (tr_mem_names.mpr ⟨i.1, hc⟩) h

theorem sv_sum_target_le (s : Estimator.Setup) (hvalid : s.g.valid) (i : RV s) :
    ∑ w' ∈ nbr s.g.graph i.1 ∩ s.remainder, (1 - ((s.target i.1 w' : ℚ) : ℝ)) ≤
      ((s.g.L i.1).card : ℝ) := by
  exact_mod_cast st_sum_one_sub_target_le s hvalid i.1

theorem sv_sum_sched_le (s : Estimator.Setup) (hvalid : s.g.valid) (v : Fin s.g.n) (j : ℕ)
    (i : RV s) :
    ∑ w ∈ (arcG s).neighborFinset i, (1 - arcBeta s (s.schedule v j) s(i, w)) ≤
      ∑ w ∈ (arcG s).neighborFinset i, (1 - ((s.target i.1 w.1 : ℚ) : ℝ)) := by
  refine Finset.sum_le_sum fun w hw => ?_
  have hadj : s.g.graph.Adj i.1 w.1 := sv_adj_of_mem_nbrF (arcG s) hw
  have := sv_target_le_arcBeta s hvalid v j hadj
  linarith

theorem sv_sum_map_eq (s : Estimator.Setup) (i : RV s) :
    ∑ w ∈ (arcG s).neighborFinset i, (1 - ((s.target i.1 w.1 : ℚ) : ℝ)) =
      ∑ w' ∈ ((arcG s).neighborFinset i).map (Function.Embedding.subtype _),
        (1 - ((s.target i.1 w' : ℚ) : ℝ)) := by
  rw [Finset.sum_map]
  rfl

theorem sv_map_subset (s : Estimator.Setup) (i : RV s) :
    ((arcG s).neighborFinset i).map (Function.Embedding.subtype _) ⊆
      nbr s.g.graph i.1 ∩ s.remainder := by
  intro w' hw'
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hw'
  refine Finset.mem_inter.mpr ⟨?_, w.2⟩
  have hadj : s.g.graph.Adj i.1 w.1 := sv_adj_of_mem_nbrF (arcG s) hw
  unfold nbr
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩

theorem sv_one_sub_target_nonneg (s : Estimator.Setup) (hvalid : s.g.valid) (i : RV s) :
    ∀ w' ∈ nbr s.g.graph i.1 ∩ s.remainder, 0 ≤ 1 - ((s.target i.1 w' : ℚ) : ℝ) := by
  intro w' hw'
  have h1 := (target_mem_unit s hvalid (st_adj_of_mem hw')).2.1
  have h1' : ((s.target i.1 w' : ℚ) : ℝ) ≤ 1 := by exact_mod_cast h1
  linarith

/-- The effective spare of every remainder site is nonnegative at every stage. -/
theorem sv_spare_nonneg (s : Estimator.Setup) (hvalid : s.g.valid) (v : Fin s.g.n) (j : ℕ)
    (i : RV s) : 0 ≤ effSpare (arcG s) (arcBeta s (s.schedule v j)) (arcA s) i := by
  rw [sv_effSpare_eq, sv_card_arcA, sub_nonneg]
  refine le_trans (sv_sum_sched_le s hvalid v j i) ?_
  rw [sv_sum_map_eq]
  exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (sv_map_subset s i)
    fun w hw _ => sv_one_sub_target_nonneg s hvalid i w hw) (sv_sum_target_le s hvalid i)

theorem sv_hQ (s : Estimator.Setup) : ∀ i, (arcA s i).card ≤ s.g.Q := by
  intro i
  unfold arcA
  refine Finset.card_image_le.trans ?_
  unfold CountInput.Q
  exact Finset.card_le_card (Finset.subset_biUnion_of_mem s.g.L (Finset.mem_univ i.1))

/-! ## The step count -/

theorem sv_psi_pos (s : Estimator.Setup) (hη0 : 0 < s.η) {v : Fin s.g.n}
    (hv : v ∈ s.remainder) {j : ℕ} (hj : j < s.k) : 0 < s.ψ ∧ s.ψ ≤ 1 := by
  have hh : 0 < s.h := Finset.card_pos.mpr ⟨v, hv⟩
  have hk : 0 < s.k := lt_of_le_of_lt (Nat.zero_le j) hj
  have hL : 1 ≤ s.L := Nat.mul_pos hh hk
  have hJ : 1 ≤ s.J := by
    unfold Estimator.Setup.J
    refine Nat.ceil_pos.mpr ?_
    have hh' : (0 : ℚ) < s.h := by exact_mod_cast hh
    have hacc : 0 < s.accuracy := by
      unfold Estimator.Setup.accuracy
      positivity
    exact div_pos (mul_pos (by norm_num) hh') (pow_pos hacc 2)
  have hL' : (1 : ℚ) ≤ s.L := by exact_mod_cast hL
  have hJ' : (1 : ℚ) ≤ s.J := by exact_mod_cast hJ
  have hD : (1 : ℚ) ≤ 24 * s.L * s.J := by nlinarith
  unfold Estimator.Setup.ψ
  exact ⟨by positivity, by rw [div_le_one (by linarith)]; exact hD⟩

theorem sv_log_le_cLog (x : ℚ) (hx : (1 : ℝ) ≤ (x : ℝ)) :
    Real.log (x : ℝ) ≤ (Estimator.cLog x : ℝ) := by
  have h0 : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg hx
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2' : Real.log 2 < 1 := by
    have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
    linarith
  have h3 : Real.log (x : ℝ) ≤ Real.log (x : ℝ) / Real.log 2 := by
    rw [le_div_iff₀ h2]
    nlinarith
  unfold Estimator.cLog
  exact h3.trans (Nat.le_ceil _)

/-- The step count dominates the mixing bound of `kfull_l1` with `η = ψ/2`. -/
theorem sv_steps_ge (s : Estimator.Setup) (hη0 : 0 < s.η) (hη1 : s.η < 1) (hψ : 0 < s.ψ)
    (hψ1 : s.ψ ≤ 1) :
    2 * 4 ^ s.r / ((s.blankWeight : ℚ) : ℝ) *
        ((Fintype.card (RV s) : ℝ) * Real.log ((((s.g.Q : ℕ) : ℝ) + 1) / ((s.blankWeight : ℚ) : ℝ)) +
          2 * Real.log (1 / ((s.ψ : ℝ) / 2))) ≤ (s.stepsPerSample : ℝ) := by
  have hbw : (0 : ℝ) < ((s.blankWeight : ℚ) : ℝ) := by exact_mod_cast blankWeight_pos s hη0
  have hbw1 : ((s.blankWeight : ℚ) : ℝ) ≤ 1 := by
    exact_mod_cast tr_blankWeight_le_one s hη0 hη1
  have hψr : (0 : ℝ) < (s.ψ : ℝ) := by exact_mod_cast hψ
  have hψr1 : (s.ψ : ℝ) ≤ 1 := by exact_mod_cast hψ1
  have hcard : (Fintype.card (RV s) : ℝ) = (s.h : ℝ) := by
    have h : Fintype.card (RV s) = s.h := by
      rw [Fintype.card_coe]
      rfl
    rw [h]
  have hceil : ((2 * (4 : ℚ) ^ s.r / s.blankWeight) *
      ((s.h : ℚ) * Estimator.cLog (((s.g.Q : ℚ) + 1) / s.blankWeight) +
        2 * Estimator.cLog (2 / s.ψ)) : ℚ) ≤ (s.stepsPerSample : ℚ) := by
    unfold Estimator.Setup.stepsPerSample
    exact Nat.le_ceil _
  have hceilR : (((2 * (4 : ℚ) ^ s.r / s.blankWeight) *
      ((s.h : ℚ) * Estimator.cLog (((s.g.Q : ℚ) + 1) / s.blankWeight) +
        2 * Estimator.cLog (2 / s.ψ)) : ℚ) : ℝ) ≤ (s.stepsPerSample : ℝ) := by
    exact_mod_cast hceil
  have hcast : (((2 * (4 : ℚ) ^ s.r / s.blankWeight) *
      ((s.h : ℚ) * Estimator.cLog (((s.g.Q : ℚ) + 1) / s.blankWeight) +
        2 * Estimator.cLog (2 / s.ψ)) : ℚ) : ℝ) =
      2 * 4 ^ s.r / ((s.blankWeight : ℚ) : ℝ) *
        ((s.h : ℝ) * (Estimator.cLog (((s.g.Q : ℚ) + 1) / s.blankWeight) : ℝ) +
          2 * (Estimator.cLog (2 / s.ψ) : ℝ)) := by
    push_cast
    ring
  rw [hcast] at hceilR
  have hl1 : Real.log ((((s.g.Q : ℕ) : ℝ) + 1) / ((s.blankWeight : ℚ) : ℝ)) ≤
      (Estimator.cLog (((s.g.Q : ℚ) + 1) / s.blankWeight) : ℝ) := by
    have hq : (((((s.g.Q : ℚ) + 1) / s.blankWeight : ℚ)) : ℝ) =
        (((s.g.Q : ℕ) : ℝ) + 1) / ((s.blankWeight : ℚ) : ℝ) := by
      push_cast
      ring
    have hQ0 : (0 : ℝ) ≤ ((s.g.Q : ℕ) : ℝ) := Nat.cast_nonneg _
    have h1 : (1 : ℝ) ≤ (((((s.g.Q : ℚ) + 1) / s.blankWeight : ℚ)) : ℝ) := by
      rw [hq, le_div_iff₀ hbw]
      linarith
    have h := sv_log_le_cLog (((s.g.Q : ℚ) + 1) / s.blankWeight) h1
    rw [hq] at h
    exact h
  have hl2 : Real.log (1 / ((s.ψ : ℝ) / 2)) ≤ (Estimator.cLog (2 / s.ψ) : ℝ) := by
    have hq : (((2 / s.ψ : ℚ)) : ℝ) = 1 / ((s.ψ : ℝ) / 2) := by
      push_cast
      field_simp
    have h1 : (1 : ℝ) ≤ (((2 / s.ψ : ℚ)) : ℝ) := by
      rw [hq, one_div_div, le_div_iff₀ hψr]
      linarith
    have h := sv_log_le_cLog (2 / s.ψ) h1
    rw [hq] at h
    exact h
  rw [hcard]
  refine le_trans ?_ hceilR
  have hc : (0 : ℝ) ≤ 2 * 4 ^ s.r / ((s.blankWeight : ℚ) : ℝ) := by positivity
  have hh : (0 : ℝ) ≤ (s.h : ℝ) := Nat.cast_nonneg _
  refine mul_le_mul_of_nonneg_left ?_ hc
  have := mul_le_mul_of_nonneg_left hl1 hh
  linarith

/-! ## The sampler's accuracy -/

/-- `bl_l1_eq` with the two support conditions separately (the union is taken in the generic
context of `FDist.l1`). -/
theorem sv_l1_eq_of {α : Type} (D D' : FDist α) {T : Finset α} (h1 : D.supp ⊆ T)
    (h2 : D'.supp ⊆ T) : D.l1 D' = ∑ a ∈ T, |D.w a - D'.w a| :=
  bl_l1_eq D D' (Finset.union_subset h1 h2)

theorem sv_Z_eq (s : Estimator.Setup) (hvalid : s.g.valid) (v : Fin s.g.n) (j : ℕ) :
    ((stageZ s v j : ℚ) : ℝ) =
      ∑ z ∈ supp (arcG s) (arcBeta s (s.schedule v j)) (arcLam s) (arcA s) (arcP s),
        weight (arcG s) (arcBeta s (s.schedule v j)) (arcLam s) (arcA s) (arcP s) z := by
  unfold stageZ
  rw [Rat.cast_sum, Finset.sum_congr rfl fun x hx => stageW_eq_weight s v j hx,
    sv_sum_chain s
      (fun z => weight (arcG s) (arcBeta s (s.schedule v j)) (arcLam s) (arcA s) (arcP s) z)]
  exact (Finset.sum_subset supp_subset fun z hz hz' => sv_weight_zero s hvalid v j hz hz').symm

theorem sv_piD_w (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η) (v : Fin s.g.n)
    (j : ℕ) {y : Fin s.g.n → ℕ} (hy : y ∈ chainStates s) :
    (piD s hvalid hη0 v j).w y = ((stageW s v j y / stageZ s v j : ℚ) : ℝ) :=
  if_pos hy

theorem sv_pt_eq (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η) (hη1 : s.η < 1)
    (v : Fin s.g.n) (j : ℕ) {y : Fin s.g.n → ℕ} (hy : y ∈ chainStates s) :
    |(sampleD s v j).w y - (piD s hvalid hη0 v j).w y| =
        |markovPow (supp (arcG s) (arcBeta s (s.schedule v j)) (arcLam s) (arcA s) (arcP s))
            (kfull (arcG s) (arcBeta s (s.schedule v j)) (arcLam s) (arcA s) (arcP s) s.r)
            s.stepsPerSample (Potts.blank (arcP s)) (toArc s y) -
          weight (arcG s) (arcBeta s (s.schedule v j)) (arcLam s) (arcA s) (arcP s) (toArc s y) /
            ∑ z' ∈ supp (arcG s) (arcBeta s (s.schedule v j)) (arcLam s) (arcA s) (arcP s),
              weight (arcG s) (arcBeta s (s.schedule v j)) (arcLam s) (arcA s) (arcP s) z'| := by
  rw [sv_piD_w s hvalid hη0 v j hy, Rat.cast_div, stageW_eq_weight s v j hy, sv_Z_eq s hvalid v j,
    sampleD_w_eq s hvalid hη0 hη1 v j hy, toArc_blank]

theorem sv_off_eq (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η) (hη1 : s.η < 1)
    (v : Fin s.g.n) (j : ℕ) {z : RV s → ℕ} (hz : z ∈ states (arcA s) (arcP s))
    (hz' : z ∉ supp (arcG s) (arcBeta s (s.schedule v j)) (arcLam s) (arcA s) (arcP s)) :
    |markovPow (supp (arcG s) (arcBeta s (s.schedule v j)) (arcLam s) (arcA s) (arcP s))
          (kfull (arcG s) (arcBeta s (s.schedule v j)) (arcLam s) (arcA s) (arcP s) s.r)
          s.stepsPerSample (Potts.blank (arcP s)) z -
        weight (arcG s) (arcBeta s (s.schedule v j)) (arcLam s) (arcA s) (arcP s) z /
          ∑ z' ∈ supp (arcG s) (arcBeta s (s.schedule v j)) (arcLam s) (arcA s) (arcP s),
            weight (arcG s) (arcBeta s (s.schedule v j)) (arcLam s) (arcA s) (arcP s) z'| = 0 := by
  have hb : (Potts.blank (arcP s) : RV s → ℕ) ∈
      supp (arcG s) (arcBeta s (s.schedule v j)) (arcLam s) (arcA s) (arcP s) := by
    rw [← toArc_blank]
    exact sv_blank_supp s hvalid hη0 hη1 v j
  rw [sv_markovPow_zero _ _ _ hb hz', sv_weight_zero s hvalid v j hz hz', zero_div, sub_zero,
    abs_zero]

/-- The `ℓ¹` distance of the sample law from the stage law, on the archive's side. -/
theorem sv_l1_eq (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η) (hη1 : s.η < 1)
    (v : Fin s.g.n) (j : ℕ) :
    (sampleD s v j).l1 (piD s hvalid hη0 v j) =
      ∑ z ∈ supp (arcG s) (arcBeta s (s.schedule v j)) (arcLam s) (arcA s) (arcP s),
        |markovPow (supp (arcG s) (arcBeta s (s.schedule v j)) (arcLam s) (arcA s) (arcP s))
            (kfull (arcG s) (arcBeta s (s.schedule v j)) (arcLam s) (arcA s) (arcP s) s.r)
            s.stepsPerSample (Potts.blank (arcP s)) z -
          weight (arcG s) (arcBeta s (s.schedule v j)) (arcLam s) (arcA s) (arcP s) z /
            ∑ z' ∈ supp (arcG s) (arcBeta s (s.schedule v j)) (arcLam s) (arcA s) (arcP s),
              weight (arcG s) (arcBeta s (s.schedule v j)) (arcLam s) (arcA s) (arcP s) z'| := by
  rw [sv_l1_eq_of _ _ (sampleD_supp s v j) (fun _ h => h),
    Finset.sum_congr rfl fun y hy => sv_pt_eq s hvalid hη0 hη1 v j hy,
    sv_sum_chain s (fun z =>
      |markovPow (supp (arcG s) (arcBeta s (s.schedule v j)) (arcLam s) (arcA s) (arcP s))
          (kfull (arcG s) (arcBeta s (s.schedule v j)) (arcLam s) (arcA s) (arcP s) s.r)
          s.stepsPerSample (Potts.blank (arcP s)) z -
        weight (arcG s) (arcBeta s (s.schedule v j)) (arcLam s) (arcA s) (arcP s) z /
          ∑ z' ∈ supp (arcG s) (arcBeta s (s.schedule v j)) (arcLam s) (arcA s) (arcP s),
            weight (arcG s) (arcBeta s (s.schedule v j)) (arcLam s) (arcA s) (arcP s) z'|)]
  exact (Finset.sum_subset supp_subset fun z hz hz' =>
    sv_off_eq s hvalid hη0 hη1 v j hz hz').symm

/-- **The sampler's accuracy**: each sample law is within `ℓ¹` distance `ψ` of its stage law. -/
theorem sampleD_l1_le (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η) (hη1 : s.η < 1)
    {v : Fin s.g.n} (hv : v ∈ s.remainder) {j : ℕ} (hj : j < s.k) :
    (sampleD s v j).l1 (piD s hvalid hη0 v j) ≤ (s.ψ : ℝ) := by
  obtain ⟨hψ, hψ1⟩ := sv_psi_pos s hη0 hv hj
  have hbw : (0 : ℝ) < ((s.blankWeight : ℚ) : ℝ) := by exact_mod_cast blankWeight_pos s hη0
  have hbw1 : ((s.blankWeight : ℚ) : ℝ) ≤ 1 := by
    exact_mod_cast tr_blankWeight_le_one s hη0 hη1
  have hψr : (0 : ℝ) < (s.ψ : ℝ) / 2 := by
    have : (0 : ℝ) < (s.ψ : ℝ) := by exact_mod_cast hψ
    positivity
  have hs : ∀ i, Movable (arcA s) (arcLam s) i →
      ((s.blankWeight : ℚ) : ℝ) ≤
        effSpare (arcG s) (arcBeta s (s.schedule v j)) (arcA s) i + arcLam s i := by
    intro i _
    have h := sv_spare_nonneg s hvalid v j i
    change ((s.blankWeight : ℚ) : ℝ) ≤
      effSpare (arcG s) (arcBeta s (s.schedule v j)) (arcA s) i + ((s.blankWeight : ℚ) : ℝ)
    linarith
  have hL := kfull_l1 (G := arcG s) (β := arcBeta s (s.schedule v j)) (lam := arcLam s)
    (A := arcA s) (p := arcP s) (r := s.r) (arcA_subset s) (sv_hβ s hvalid v j)
    (sv_hlam s hη0 hη1) (arcP_add_card_le s) (l₀ := ((s.blankWeight : ℚ) : ℝ)) hbw
    (fun _ => le_rfl) (Q := s.g.Q) (sv_hQ s) (a := ((s.blankWeight : ℚ) : ℝ)) hbw hbw1 hs
    (η := (s.ψ : ℝ) / 2) hψr (t := s.stepsPerSample) (sv_steps_ge s hη0 hη1 hψ hψ1)
  rw [sv_l1_eq s hvalid hη0 hη1 v j]
  linarith

/-! ## Proposition 11.3 -/

/-- **Proposition 11.3.** For a valid instance and `0 < η, δ < 1`, the estimator's output has
relative error at most `η` with probability at least `1 - δ`. -/
theorem estimator_correct (s : Estimator.Setup) (hvalid : s.g.valid)
    (hη0 : 0 < s.η) (hη1 : s.η < 1) (hδ0 : 0 < s.δ) (hδ1 : s.δ < 1) :
    1 - (s.δ : ℝ) ≤ Bit.chance (fun u : Bit.Tape s.tapeLength =>
      |s.output (List.ofFn u) - s.g.Z| ≤ s.η * s.g.Z) :=
  estimator_relative s hvalid hη0 hη1 hδ0 hδ1 fun hnd _ =>
    hbatch_of_tv s hvalid hη0 hη1 hnd fun _ hv _ hj => sampleD_l1_le s hvalid hη0 hη1 hv hj

end Forest.Est
