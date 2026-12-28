import Proofs.EstBlankSum
import Proofs.EstSepBound

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Est
open Forest Forest.Estimator

/-!
# Est: the stages of one batch (Lemma 11.5, `count:partial`)

The batch multiplies `z₀ = ∏_{i∈R}(ℓ_i + λ)` by sample means of ratios, one per site
`v ∈ R` (in increasing order) and stage `j < k`.  This file proves the deterministic
facts behind the lemma:

* `stageY_mem`: each ratio `Y = A_{j+1}/A_j` lies in `[1/2, 1]`;
* `sum_stageW_mul_stageY`: averaging `Y` under the stage-`j` law gives
  `Z_{j+1}/Z_j` (unbiasedness);
* `sum_var_budget`: the variance budget `∑_j (1-μ_j)(μ_j-1/2) ≤ 1/2` per site;
* `batch_mean_product`: the telescoping product of all the stage ratios is `Z_{R,λ}`.
-/

/-! ## The stage systems -/

/-- States of the sampler: remainder sites carry a listed color or their private blank,
other sites stay at their blank. -/
def chainStates (s : Estimator.Setup) : Finset (Fin s.g.n → ℕ) :=
  Fintype.piFinset (fun i => if i ∈ s.remainder then insert (s.blank i) (s.g.L i)
    else ({s.blank i} : Finset ℕ))

/-- Weight at stage `(v, j)`: activity `λ` per blank, `γ_e = schedule v j` per
monochromatic edge inside the remainder. -/
def stageW (s : Estimator.Setup) (v : Fin s.g.n) (j : ℕ) (x : Fin s.g.n → ℕ) : ℚ :=
  s.blankWeight ^ (s.remainder.filter (fun i => x i = s.blank i)).card *
    ∏ e ∈ onSet s.g.activeEdges s.remainder,
      (if x e.1 = x e.2 then s.schedule v j e.1 e.2 else 1)

def stageZ (s : Estimator.Setup) (v : Fin s.g.n) (j : ℕ) : ℚ :=
  ∑ x ∈ chainStates s, stageW s v j x

/-- The ratio averaged by `meanRatio v j`. -/
def stageY (s : Estimator.Setup) (v : Fin s.g.n) (j : ℕ) (x : Fin s.g.n → ℕ) : ℚ :=
  s.siteSum v (j + 1) x / s.siteSum v j x

/-! ## Basic facts -/

/-- The target factor is symmetric on graph edges. -/
theorem target_symm (s : Estimator.Setup) (hvalid : s.g.valid) {i j : Fin s.g.n}
    (hadj : s.g.graph.Adj i j) : s.target i j = s.target j i := by
  have hiff : (¬ adjacent s.hardEdges i j ∧ (s.tight i ∨ s.tight j)) ↔
      (¬ adjacent s.hardEdges j i ∧ (s.tight j ∨ s.tight i)) := by
    unfold adjacent
    tauto
  have hβ : s.g.β i j = s.g.β j i := (hvalid.1 i j hadj).1
  unfold Estimator.Setup.target
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · exact hβ

/-- On graph edges the target factor lies in `[β, 1] ⊆ [0, 1]`. -/
theorem target_mem_unit (s : Estimator.Setup) (hvalid : s.g.valid) {i j : Fin s.g.n}
    (hadj : s.g.graph.Adj i j) :
    0 ≤ s.target i j ∧ s.target i j ≤ 1 ∧ s.g.β i j ≤ s.target i j := by
  refine ⟨target_nonneg s hvalid.1 hadj, target_le_one s hvalid.1 hadj, ?_⟩
  rcases sb_target_cases s i j with h | h
  · rw [h]
    exact (hvalid.1 i j hadj).2.2
  · rw [h]

theorem st_two_pow_k_ge_one (s : Estimator.Setup) : (1 : ℚ) ≤ (2 : ℚ) ^ s.k :=
  one_le_pow₀ (by norm_num)

theorem st_two_pow_k_gt_one (s : Estimator.Setup) (hk : 0 < s.k) : (1 : ℚ) < (2 : ℚ) ^ s.k :=
  one_lt_pow₀ (by norm_num) hk.ne'

/-- `u₀ = 1` as soon as there is at least one stage. -/
theorem u_zero (s : Estimator.Setup) (hk : 0 < s.k) : s.u 0 = 1 := by
  unfold Estimator.Setup.u
  have h := st_two_pow_k_gt_one s hk
  rw [Nat.sub_zero, div_self (by linarith)]

/-- `u_k = 0`. -/
theorem u_k (s : Estimator.Setup) : s.u s.k = 0 := by
  unfold Estimator.Setup.u
  rw [Nat.sub_self, pow_zero, sub_self, zero_div]

/-- `0 ≤ u_j ≤ 1` (for every `j`; beyond `k` the schedule is `0`). -/
theorem u_mem (s : Estimator.Setup) (j : ℕ) : 0 ≤ s.u j ∧ s.u j ≤ 1 := by
  refine ⟨u_nonneg s j, ?_⟩
  unfold Estimator.Setup.u
  have h1 : (2 : ℚ) ^ (s.k - j) ≤ (2 : ℚ) ^ s.k :=
    pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  have h2 : (1 : ℚ) ≤ (2 : ℚ) ^ (s.k - j) := one_le_pow₀ (by norm_num)
  rcases eq_or_lt_of_le (st_two_pow_k_ge_one s) with h3 | h3
  · rw [← h3, sub_self, div_zero]
    norm_num
  · rw [div_le_one (by linarith)]
    linarith

theorem st_two_pow_split (s : Estimator.Setup) {j : ℕ} (hj : j < s.k) :
    (2 : ℚ) ^ (s.k - j) = 2 * (2 : ℚ) ^ (s.k - (j + 1)) := by
  have h : s.k - j = (s.k - (j + 1)) + 1 := by omega
  rw [h, pow_succ]
  ring

/-- `u_j - 2 u_{j+1} = 1/(2^k - 1)`. -/
theorem u_gap (s : Estimator.Setup) {j : ℕ} (hj : j < s.k) :
    s.u j - 2 * s.u (j + 1) = 1 / ((2 : ℚ) ^ s.k - 1) := by
  have hk : 0 < s.k := by omega
  have h := st_two_pow_k_gt_one s hk
  unfold Estimator.Setup.u
  rw [st_two_pow_split s hj]
  field_simp
  ring

/-- `u_{j+1} ≤ u_j / 2`. -/
theorem u_succ_le_half (s : Estimator.Setup) {j : ℕ} (hj : j < s.k) :
    s.u (j + 1) ≤ s.u j / 2 := by
  have hg := u_gap s hj
  have hk : 0 < s.k := by omega
  have h := st_two_pow_k_gt_one s hk
  have hpos : 0 < 1 / ((2 : ℚ) ^ s.k - 1) := by
    apply div_pos one_pos
    linarith
  linarith

/-! ## Schedules -/

theorem st_sched_nonneg (s : Estimator.Setup) (hvalid : s.g.valid) (v : Fin s.g.n) (j : ℕ)
    {a b : Fin s.g.n} (hadj : s.g.graph.Adj a b) :
    0 ≤ s.schedule v j a b ∧ s.schedule v j a b ≤ 1 := by
  obtain ⟨h0, h1, -⟩ := target_mem_unit s hvalid hadj
  obtain ⟨hu0, hu1⟩ := u_mem s j
  unfold Estimator.Setup.schedule
  dsimp only
  split_ifs
  · exact ⟨h0, h1⟩
  · constructor
    · nlinarith
    · nlinarith
  · exact ⟨zero_le_one, le_refl 1⟩

/-- The schedule is symmetric on graph edges. -/
theorem st_sched_symm (s : Estimator.Setup) (hvalid : s.g.valid) (v : Fin s.g.n) (j : ℕ)
    {a b : Fin s.g.n} (hadj : s.g.graph.Adj a b) :
    s.schedule v j a b = s.schedule v j b a := by
  unfold Estimator.Setup.schedule
  dsimp only
  rw [min_comm a b, target_symm s hvalid hadj]

/-- Away from the owner `v` the schedule does not depend on the stage. -/
theorem st_sched_indep (s : Estimator.Setup) (v : Fin s.g.n) (j j' : ℕ)
    {a b : Fin s.g.n} (h : min a b ≠ v) :
    s.schedule v j a b = s.schedule v j' a b := by
  unfold Estimator.Setup.schedule
  dsimp only
  simp only [h, if_false]

/-- The schedule at `v` of an edge `vw`. -/
theorem st_sched_self (s : Estimator.Setup) (v : Fin s.g.n) (j : ℕ) {w : Fin s.g.n}
    (hw : w ≠ v) :
    s.schedule v j v w =
      s.target v w + (if v < w then (1 - s.target v w) * s.u j else 0) := by
  unfold Estimator.Setup.schedule
  dsimp only
  rcases lt_or_gt_of_ne hw with h | h
  · have hm : min v w = w := min_eq_right h.le
    have hn : ¬ v < w := not_lt.mpr h.le
    simp only [hm, h, if_true, hn, if_false, add_zero]
  · have hm : min v w = v := min_eq_left h.le
    simp only [hm, lt_irrefl, if_false, if_true, h]

/-! ## Positivity -/

theorem stageW_nonneg (s : Estimator.Setup) (hvalid : s.g.valid) (v : Fin s.g.n) (j : ℕ)
    (x : Fin s.g.n → ℕ) : 0 ≤ stageW s v j x := by
  unfold stageW
  refine mul_nonneg (pow_nonneg (bs_blankWeight_nonneg s) _) (Finset.prod_nonneg ?_)
  intro e he
  have hadj : s.g.graph.Adj e.1 e.2 :=
    adj_of_mem_activeEdges ((pf_mem_onSet _ _ e).mp he).1
  split_ifs
  · exact (st_sched_nonneg s hvalid v j hadj).1
  · exact zero_le_one

theorem st_blank_mem (s : Estimator.Setup) : s.blank ∈ chainStates s := by
  unfold chainStates
  refine Fintype.mem_piFinset.mpr fun i => ?_
  split_ifs
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_singleton_self _

theorem st_blank_W (s : Estimator.Setup) (v : Fin s.g.n) (j : ℕ) :
    stageW s v j s.blank = s.blankWeight ^ s.remainder.card := by
  unfold stageW
  have h1 : s.remainder.filter (fun i => s.blank i = s.blank i) = s.remainder :=
    Finset.filter_true_of_mem fun _ _ => rfl
  have h2 : ∏ e ∈ onSet s.g.activeEdges s.remainder,
      (if s.blank e.1 = s.blank e.2 then s.schedule v j e.1 e.2 else 1) = 1 := by
    refine Finset.prod_eq_one fun e he => ?_
    have hne : e.1 ≠ e.2 := ne_of_mem_activeEdges ((pf_mem_onSet _ _ e).mp he).1
    have hb : s.blank e.1 ≠ s.blank e.2 := fun h => hne (blank_injective s h)
    simp only [hb, if_false]
  rw [h1, h2, mul_one]

theorem stageZ_pos (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η)
    (v : Fin s.g.n) (j : ℕ) : 0 < stageZ s v j := by
  unfold stageZ
  have hpos : 0 < stageW s v j s.blank := by
    rw [st_blank_W]
    exact pow_pos (blankWeight_pos s hη0) _
  exact lt_of_lt_of_le hpos
    (Finset.single_le_sum (fun x _ => stageW_nonneg s hvalid v j x) (st_blank_mem s))

/-! ## The ratio lies in `[1/2, 1]` -/

/-- A product of numbers in `[0,1]` loses at most the sum of the decreases. -/
theorem st_prod_sub_le {ι : Type*} (T : Finset ι) (a b : ι → ℚ)
    (hb0 : ∀ i ∈ T, 0 ≤ b i) (hba : ∀ i ∈ T, b i ≤ a i) (ha1 : ∀ i ∈ T, a i ≤ 1) :
    ∏ i ∈ T, a i - ∏ i ∈ T, b i ≤ ∑ i ∈ T, (a i - b i) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert j T hj ih =>
      have hb0' : ∀ i ∈ T, 0 ≤ b i := fun i hi => hb0 i (Finset.mem_insert_of_mem hi)
      have hba' : ∀ i ∈ T, b i ≤ a i := fun i hi => hba i (Finset.mem_insert_of_mem hi)
      have ha1' : ∀ i ∈ T, a i ≤ 1 := fun i hi => ha1 i (Finset.mem_insert_of_mem hi)
      have hIH := ih hb0' hba' ha1'
      have hbaj := hba j (Finset.mem_insert_self j T)
      have haj1 := ha1 j (Finset.mem_insert_self j T)
      have hA1 : ∏ i ∈ T, a i ≤ 1 :=
        Finset.prod_le_one (fun i hi => le_trans (hb0' i hi) (hba' i hi)) ha1'
      have hBA : ∏ i ∈ T, b i ≤ ∏ i ∈ T, a i := Finset.prod_le_prod hb0' hba'
      rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
      nlinarith [mul_nonneg (sub_nonneg.mpr hbaj) (sub_nonneg.mpr hA1),
        mul_nonneg (sub_nonneg.mpr (le_trans hbaj haj1)) (sub_nonneg.mpr hBA)]

theorem st_adj_of_mem {s : Estimator.Setup} {v w : Fin s.g.n}
    (hw : w ∈ nbr s.g.graph v ∩ s.remainder) : s.g.graph.Adj v w := by
  have h := (Finset.mem_inter.mp hw).1
  unfold nbr at h
  exact (Finset.mem_filter.mp h).2

/-- `2^{cLog x} ≥ x`. -/
theorem st_le_two_pow_cLog (x : ℚ) (hx : 0 < x) : x ≤ (2 : ℚ) ^ Estimator.cLog x := by
  have hx' : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hceil : Real.log (x : ℝ) / Real.log 2 ≤ ((Estimator.cLog x : ℕ) : ℝ) := by
    unfold Estimator.cLog
    exact Nat.le_ceil _
  rw [div_le_iff₀ hlog2] at hceil
  have h1 : Real.log (x : ℝ) ≤ Real.log ((2 : ℝ) ^ Estimator.cLog x) := by
    rw [Real.log_pow]
    exact hceil
  have h2 : (x : ℝ) ≤ (2 : ℝ) ^ Estimator.cLog x :=
    (Real.log_le_log_iff hx' (by positivity)).mp h1
  exact_mod_cast h2

/-- `1 + Q/λ ≤ 2^k`. -/
theorem st_two_pow_k (s : Estimator.Setup) (hη0 : 0 < s.η) :
    1 + (s.g.Q : ℚ) / s.blankWeight ≤ (2 : ℚ) ^ s.k := by
  have hbw := blankWeight_pos s hη0
  have hpos : 0 < 1 + (s.g.Q : ℚ) / s.blankWeight := by positivity
  exact st_le_two_pow_cLog _ hpos

/-- `Q/(2^k - 1) ≤ λ`. -/
theorem st_Q_gap (s : Estimator.Setup) (hη0 : 0 < s.η) (hk : 0 < s.k) :
    (s.g.Q : ℚ) * (1 / ((2 : ℚ) ^ s.k - 1)) ≤ s.blankWeight := by
  have hbw := blankWeight_pos s hη0
  have h2 := st_two_pow_k s hη0
  have h1 := st_two_pow_k_gt_one s hk
  have h3 : (s.g.Q : ℚ) / s.blankWeight ≤ (2 : ℚ) ^ s.k - 1 := by linarith
  rw [div_le_iff₀ hbw] at h3
  rw [mul_one_div, div_le_iff₀ (by linarith)]
  linarith

/-- `ℓ_v ≤ Q`. -/
theorem st_card_le_Q (s : Estimator.Setup) (v : Fin s.g.n) :
    ((s.g.L v).card : ℚ) ≤ (s.g.Q : ℚ) := by
  have h : (s.g.L v).card ≤ s.g.Q := by
    unfold CountInput.Q
    exact Finset.card_le_card (Finset.subset_biUnion_of_mem s.g.L (Finset.mem_univ v))
  exact_mod_cast h

/-- `∑_{w ∈ N(v) ∩ R} (1 - target v w) ≤ effective v ≤ ℓ_v`. -/
theorem st_sum_one_sub_target_le (s : Estimator.Setup) (hvalid : s.g.valid) (v : Fin s.g.n) :
    ∑ w ∈ nbr s.g.graph v ∩ s.remainder, (1 - s.target v w) ≤ ((s.g.L v).card : ℚ) := by
  calc ∑ w ∈ nbr s.g.graph v ∩ s.remainder, (1 - s.target v w)
      ≤ ∑ w ∈ nbr s.g.graph v ∩ s.remainder, (1 - s.g.β v w) := by
        refine Finset.sum_le_sum fun w hw => ?_
        have := (target_mem_unit s hvalid (st_adj_of_mem hw)).2.2
        linarith
    _ ≤ ∑ w ∈ nbr s.g.graph v, (1 - s.g.β v w) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left ?_
        intro w hw _
        have hadj : s.g.graph.Adj v w := by
          unfold nbr at hw
          exact (Finset.mem_filter.mp hw).2
        have := (hvalid.1 v w hadj).2.2
        linarith
    _ = s.g.effective v := rfl
    _ ≤ _ := hvalid.2 v

/-- The weight `P` of the edges owned by `v` inside the remainder. -/
def st_P (s : Estimator.Setup) (v : Fin s.g.n) : ℚ :=
  ∑ w ∈ nbr s.g.graph v ∩ s.remainder, if v < w then (1 - s.target v w) else 0

theorem st_P_bounds (s : Estimator.Setup) (hvalid : s.g.valid) (v : Fin s.g.n) :
    0 ≤ st_P s v ∧ st_P s v ≤ ∑ w ∈ nbr s.g.graph v ∩ s.remainder, (1 - s.target v w) := by
  constructor
  · refine Finset.sum_nonneg fun w hw => ?_
    have := (target_mem_unit s hvalid (st_adj_of_mem hw)).2.1
    split_ifs
    · linarith
    · exact le_refl 0
  · refine Finset.sum_le_sum fun w hw => ?_
    have := (target_mem_unit s hvalid (st_adj_of_mem hw)).2.1
    split_ifs
    · exact le_refl _
    · linarith

/-- The factors of a site sum decrease with the stage. -/
theorem st_fac (s : Estimator.Setup) (hvalid : s.g.valid) (v : Fin s.g.n) {j : ℕ}
    (hj : j < s.k) (x : Fin s.g.n → ℕ) {w : Fin s.g.n}
    (hw : w ∈ nbr s.g.graph v ∩ s.remainder) (c : ℕ) :
    0 ≤ (if x w = c then s.schedule v (j + 1) v w else 1) ∧
      (if x w = c then s.schedule v (j + 1) v w else 1) ≤
        (if x w = c then s.schedule v j v w else 1) ∧
      (if x w = c then s.schedule v j v w else 1) ≤ 1 := by
  have hadj := st_adj_of_mem hw
  have hne : w ≠ v := hadj.ne'
  obtain ⟨h0, -⟩ := st_sched_nonneg s hvalid v (j + 1) hadj
  obtain ⟨-, h1'⟩ := st_sched_nonneg s hvalid v j hadj
  have ht := (target_mem_unit s hvalid hadj).2.1
  have hu := u_succ_le_half s hj
  have hu0 := u_nonneg s (j + 1)
  have hle : s.schedule v (j + 1) v w ≤ s.schedule v j v w := by
    rw [st_sched_self s v j hne, st_sched_self s v (j + 1) hne]
    split_ifs
    · nlinarith
    · exact le_refl _
  split_ifs
  · exact ⟨h0, hle, h1'⟩
  · exact ⟨zero_le_one, le_refl 1, le_refl 1⟩

/-- (a) The site sum does not increase with the stage. -/
theorem st_siteSum_mono (s : Estimator.Setup) (hvalid : s.g.valid) (v : Fin s.g.n) {j : ℕ}
    (hj : j < s.k) (x : Fin s.g.n → ℕ) :
    s.siteSum v (j + 1) x ≤ s.siteSum v j x := by
  unfold Estimator.Setup.siteSum
  refine add_le_add (le_refl _) (Finset.sum_le_sum fun c _ => ?_)
  exact Finset.prod_le_prod (fun w hw => (st_fac s hvalid v hj x hw c).1)
    (fun w hw => (st_fac s hvalid v hj x hw c).2.1)

/-- (b) The drop of the site sum is at most `P (u_j - u_{j+1})`. -/
theorem st_siteSum_drop (s : Estimator.Setup) (hvalid : s.g.valid) (v : Fin s.g.n) {j : ℕ}
    (hj : j < s.k) (x : Fin s.g.n → ℕ) :
    s.siteSum v j x - s.siteSum v (j + 1) x ≤ st_P s v * (s.u j - s.u (j + 1)) := by
  have hdu : 0 ≤ s.u j - s.u (j + 1) := by
    have := u_succ_le_half s hj
    have := u_nonneg s j
    linarith
  have hstep : ∀ c ∈ s.g.L v,
      (∏ w ∈ nbr s.g.graph v ∩ s.remainder, if x w = c then s.schedule v j v w else 1) -
        (∏ w ∈ nbr s.g.graph v ∩ s.remainder, if x w = c then s.schedule v (j + 1) v w else 1)
      ≤ ∑ w ∈ nbr s.g.graph v ∩ s.remainder,
          (if x w = c then s.schedule v j v w - s.schedule v (j + 1) v w else 0) := by
    intro c _
    refine le_trans (st_prod_sub_le _ _ _ (fun w hw => (st_fac s hvalid v hj x hw c).1)
      (fun w hw => (st_fac s hvalid v hj x hw c).2.1)
      (fun w hw => (st_fac s hvalid v hj x hw c).2.2)) (le_of_eq ?_)
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs <;> ring
  have hcol : ∀ w ∈ nbr s.g.graph v ∩ s.remainder,
      ∑ c ∈ s.g.L v, (if x w = c then s.schedule v j v w - s.schedule v (j + 1) v w else 0)
      ≤ (if v < w then (1 - s.target v w) * (s.u j - s.u (j + 1)) else 0) := by
    intro w hw
    have hadj := st_adj_of_mem hw
    have hne : w ≠ v := hadj.ne'
    have ht := (target_mem_unit s hvalid hadj).2.1
    have hd : s.schedule v j v w - s.schedule v (j + 1) v w =
        (if v < w then (1 - s.target v w) * (s.u j - s.u (j + 1)) else 0) := by
      rw [st_sched_self s v j hne, st_sched_self s v (j + 1) hne]
      split_ifs <;> ring
    have hd0 : 0 ≤ s.schedule v j v w - s.schedule v (j + 1) v w := by
      rw [hd]
      split_ifs
      · exact mul_nonneg (by linarith) hdu
      · exact le_refl 0
    rw [Finset.sum_ite_eq, ← hd]
    split_ifs
    · exact le_refl _
    · exact hd0
  calc s.siteSum v j x - s.siteSum v (j + 1) x
      = ∑ c ∈ s.g.L v,
          ((∏ w ∈ nbr s.g.graph v ∩ s.remainder, if x w = c then s.schedule v j v w else 1) -
          (∏ w ∈ nbr s.g.graph v ∩ s.remainder,
            if x w = c then s.schedule v (j + 1) v w else 1)) := by
        unfold Estimator.Setup.siteSum
        rw [Finset.sum_sub_distrib]
        ring
    _ ≤ ∑ c ∈ s.g.L v, ∑ w ∈ nbr s.g.graph v ∩ s.remainder,
          (if x w = c then s.schedule v j v w - s.schedule v (j + 1) v w else 0) :=
        Finset.sum_le_sum hstep
    _ = ∑ w ∈ nbr s.g.graph v ∩ s.remainder, ∑ c ∈ s.g.L v,
          (if x w = c then s.schedule v j v w - s.schedule v (j + 1) v w else 0) :=
        Finset.sum_comm
    _ ≤ ∑ w ∈ nbr s.g.graph v ∩ s.remainder,
          (if v < w then (1 - s.target v w) * (s.u j - s.u (j + 1)) else 0) :=
        Finset.sum_le_sum hcol
    _ = st_P s v * (s.u j - s.u (j + 1)) := by
        unfold st_P
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun w _ => ?_
        split_ifs <;> ring

/-- (c) `A_j ≥ λ + P u_j`. -/
theorem st_siteSum_lower (s : Estimator.Setup) (hvalid : s.g.valid) (v : Fin s.g.n) (j : ℕ)
    (x : Fin s.g.n → ℕ) :
    s.blankWeight + st_P s v * s.u j ≤ s.siteSum v j x := by
  have hfac : ∀ w ∈ nbr s.g.graph v ∩ s.remainder, ∀ c : ℕ,
      0 ≤ 1 - (if x w = c then s.schedule v j v w else 1) ∧
        1 - (if x w = c then s.schedule v j v w else 1) ≤ 1 := by
    intro w hw c
    obtain ⟨h0, h1⟩ := st_sched_nonneg s hvalid v j (st_adj_of_mem hw)
    split_ifs
    · constructor <;> linarith
    · constructor <;> norm_num
  have hstep : ∀ c ∈ s.g.L v,
      1 - ∑ w ∈ nbr s.g.graph v ∩ s.remainder,
          (if x w = c then 1 - s.schedule v j v w else 0)
      ≤ ∏ w ∈ nbr s.g.graph v ∩ s.remainder, if x w = c then s.schedule v j v w else 1 := by
    intro c _
    have h := one_sub_sum_le_prod (nbr s.g.graph v ∩ s.remainder)
      (fun w => 1 - (if x w = c then s.schedule v j v w else 1))
      (fun w hw => (hfac w hw c).1) (fun w hw => (hfac w hw c).2)
    have e1 : ∑ w ∈ nbr s.g.graph v ∩ s.remainder,
        (1 - (if x w = c then s.schedule v j v w else 1)) =
        ∑ w ∈ nbr s.g.graph v ∩ s.remainder,
          (if x w = c then 1 - s.schedule v j v w else 0) := by
      refine Finset.sum_congr rfl fun w _ => ?_
      split_ifs <;> ring
    have e2 : ∏ w ∈ nbr s.g.graph v ∩ s.remainder,
        (1 - (1 - (if x w = c then s.schedule v j v w else 1))) =
        ∏ w ∈ nbr s.g.graph v ∩ s.remainder, (if x w = c then s.schedule v j v w else 1) := by
      refine Finset.prod_congr rfl fun w _ => ?_
      ring
    rw [e1, e2] at h
    exact h
  have hcol : ∀ w ∈ nbr s.g.graph v ∩ s.remainder,
      ∑ c ∈ s.g.L v, (if x w = c then 1 - s.schedule v j v w else 0)
      ≤ (1 - s.target v w) - (if v < w then (1 - s.target v w) * s.u j else 0) := by
    intro w hw
    have hadj := st_adj_of_mem hw
    have hne : w ≠ v := hadj.ne'
    have hd : 1 - s.schedule v j v w =
        (1 - s.target v w) - (if v < w then (1 - s.target v w) * s.u j else 0) := by
      rw [st_sched_self s v j hne]
      ring
    have hd0 : 0 ≤ 1 - s.schedule v j v w := by
      have := (st_sched_nonneg s hvalid v j hadj).2
      linarith
    rw [Finset.sum_ite_eq, ← hd]
    split_ifs
    · exact le_refl _
    · exact hd0
  have hsum : ∑ w ∈ nbr s.g.graph v ∩ s.remainder,
      ((1 - s.target v w) - (if v < w then (1 - s.target v w) * s.u j else 0)) =
      ∑ w ∈ nbr s.g.graph v ∩ s.remainder, (1 - s.target v w) - st_P s v * s.u j := by
    rw [Finset.sum_sub_distrib]
    unfold st_P
    rw [Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs <;> ring
  have hT := st_sum_one_sub_target_le s hvalid v
  have hmain : ((s.g.L v).card : ℚ) -
      ∑ w ∈ nbr s.g.graph v ∩ s.remainder, ∑ c ∈ s.g.L v,
        (if x w = c then 1 - s.schedule v j v w else 0)
      ≤ ∑ c ∈ s.g.L v,
          ∏ w ∈ nbr s.g.graph v ∩ s.remainder, if x w = c then s.schedule v j v w else 1 := by
    calc ((s.g.L v).card : ℚ) -
        ∑ w ∈ nbr s.g.graph v ∩ s.remainder, ∑ c ∈ s.g.L v,
          (if x w = c then 1 - s.schedule v j v w else 0)
        = ∑ c ∈ s.g.L v, (1 - ∑ w ∈ nbr s.g.graph v ∩ s.remainder,
            (if x w = c then 1 - s.schedule v j v w else 0)) := by
          rw [Finset.sum_sub_distrib, Finset.sum_comm, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ _ := Finset.sum_le_sum hstep
  have hcol' := Finset.sum_le_sum hcol
  rw [hsum] at hcol'
  unfold Estimator.Setup.siteSum
  linarith

/-- **The ratio lies in `[1/2, 1]`.** -/
theorem stageY_mem (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η) (hη1 : s.η < 1)
    {v : Fin s.g.n} (hv : v ∈ s.remainder) {j : ℕ} (hj : j < s.k) (x : Fin s.g.n → ℕ) :
    1 / 2 ≤ stageY s v j x ∧ stageY s v j x ≤ 1 := by
  -- neither `v ∈ R` nor `η < 1` is needed for this bound
  have _ := hv
  have _ := hη1
  have hA := siteSum_pos s hvalid.1 hη0 v j x
  have hmono := st_siteSum_mono s hvalid v hj x
  have hdrop := st_siteSum_drop s hvalid v hj x
  have hlow := st_siteSum_lower s hvalid v j x
  have hk : 0 < s.k := by omega
  have hgap := u_gap s hj
  have hQg := st_Q_gap s hη0 hk
  obtain ⟨hP0, hP1⟩ := st_P_bounds s hvalid v
  have hPQ : st_P s v ≤ (s.g.Q : ℚ) :=
    le_trans hP1 (le_trans (st_sum_one_sub_target_le s hvalid v) (st_card_le_Q s v))
  have hg0 : 0 ≤ 1 / ((2 : ℚ) ^ s.k - 1) := by
    have := st_two_pow_k_gt_one s hk
    apply div_nonneg zero_le_one
    linarith
  have hPg : st_P s v * (1 / ((2 : ℚ) ^ s.k - 1)) ≤ s.blankWeight :=
    le_trans (mul_le_mul_of_nonneg_right hPQ hg0) hQg
  have e1 : st_P s v * (s.u j - s.u (j + 1)) =
      (st_P s v * s.u j + st_P s v * (s.u j - 2 * s.u (j + 1))) / 2 := by ring
  rw [hgap] at e1
  have hhalf : s.siteSum v j x / 2 ≤ s.siteSum v (j + 1) x := by linarith
  unfold stageY
  constructor
  · rw [le_div_iff₀ hA]
    linarith
  · rw [div_le_one hA]
    exact hmono

/-! ## Unbiasedness -/

/-- Decompose a sum over a product set by the value at `v`. -/
theorem st_sum_split {n : ℕ} (T : Fin n → Finset ℕ) (v : Fin n) (b : ℕ) (hb : b ∈ T v)
    (G : (Fin n → ℕ) → ℚ) :
    ∑ x ∈ Fintype.piFinset T, G x =
      ∑ y ∈ (Fintype.piFinset T).filter (fun y => y v = b), ∑ c ∈ T v,
        G (Function.update y v c) := by
  rw [← Finset.sum_product' (f := fun y c => G (Function.update y v c))]
  refine Finset.sum_nbij' (fun x => (Function.update x v b, x v))
    (fun p => Function.update p.1 v p.2) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    have hx' := Fintype.mem_piFinset.mp hx
    simp only [Finset.mem_product, Finset.mem_filter, Fintype.mem_piFinset,
      Function.update_self]
    refine ⟨⟨fun i => ?_, by simp⟩, hx' v⟩
    rcases eq_or_ne i v with h | h
    · rw [h, Function.update_self]
      exact hb
    · rw [Function.update_of_ne h]
      exact hx' i
  · rintro ⟨y, c⟩ hp
    simp only [Finset.mem_product, Finset.mem_filter, Fintype.mem_piFinset] at hp
    rw [Fintype.mem_piFinset]
    intro i
    rcases eq_or_ne i v with h | h
    · rw [h, Function.update_self]
      exact hp.2
    · rw [Function.update_of_ne h]
      exact hp.1.1 i
  · intro x _
    simp only [Function.update_idem, Function.update_eq_self]
  · rintro ⟨y, c⟩ hp
    simp only [Finset.mem_product, Finset.mem_filter] at hp
    simp only [Function.update_idem, Function.update_self]
    rw [← hp.1.2, Function.update_eq_self]
  · intro x _
    simp only [Function.update_idem, Function.update_eq_self]

theorem st_mem_active {g : CountInput} {e : Fin g.n × Fin g.n} :
    e ∈ g.activeEdges ↔ e.1 < e.2 ∧ g.graph.Adj e.1 e.2 := by
  unfold CountInput.activeEdges edges
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem st_mem_N {s : Estimator.Setup} {v w : Fin s.g.n} :
    w ∈ nbr s.g.graph v ∩ s.remainder ↔ s.g.graph.Adj v w ∧ w ∈ s.remainder := by
  unfold nbr
  simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]

/-- A state of the sampler never shows the blank of `v` away from `v`. -/
theorem st_ne_blank {s : Estimator.Setup} {x : Fin s.g.n → ℕ} (hx : x ∈ chainStates s)
    {v w : Fin s.g.n} (h : w ≠ v) : x w ≠ s.blank v := by
  have hw := Fintype.mem_piFinset.mp hx w
  intro heq
  rw [heq] at hw
  split_ifs at hw with hR
  · rcases Finset.mem_insert.mp hw with h1 | h1
    · exact h (blank_injective s h1).symm
    · exact blank_notMem_L' s v w h1
  · exact h (blank_injective s (Finset.mem_singleton.mp hw)).symm

/-- The edges of the remainder at `v`, indexed by the other endpoint. -/
theorem st_touch (s : Estimator.Setup) (hvalid : s.g.valid) {v : Fin s.g.n}
    (hv : v ∈ s.remainder) (j : ℕ) (y : Fin s.g.n → ℕ) :
    ∏ e ∈ (onSet s.g.activeEdges s.remainder).filter (fun e => e.1 = v ∨ e.2 = v),
        (if y e.1 = y e.2 then s.schedule v j e.1 e.2 else 1) =
      ∏ w ∈ nbr s.g.graph v ∩ s.remainder, (if y w = y v then s.schedule v j v w else 1) := by
  refine Finset.prod_nbij' (fun e => if e.1 = v then e.2 else e.1)
    (fun w => if v < w then (v, w) else (w, v)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ he
    rw [Finset.mem_filter, pf_mem_onSet, st_mem_active] at he
    obtain ⟨⟨⟨hab, hadj⟩, ha, hb⟩, hv'⟩ := he
    dsimp only at hab hadj ha hb hv' ⊢
    rw [st_mem_N]
    by_cases h : a = v
    · rw [if_pos h]
      rw [h] at hadj
      exact ⟨hadj, hb⟩
    · rw [if_neg h]
      have hb' : b = v := hv'.resolve_left h
      rw [hb'] at hadj
      exact ⟨hadj.symm, ha⟩
  · intro w hw
    rw [st_mem_N] at hw
    obtain ⟨hadj, hw⟩ := hw
    by_cases h : v < w
    · rw [if_pos h, Finset.mem_filter, pf_mem_onSet, st_mem_active]
      exact ⟨⟨⟨h, hadj⟩, hv, hw⟩, Or.inl rfl⟩
    · rw [if_neg h, Finset.mem_filter, pf_mem_onSet, st_mem_active]
      have hlt : w < v := lt_of_le_of_ne (not_lt.mp h) hadj.ne'
      exact ⟨⟨⟨hlt, hadj.symm⟩, hw, hv⟩, Or.inr rfl⟩
  · rintro ⟨a, b⟩ he
    rw [Finset.mem_filter, pf_mem_onSet, st_mem_active] at he
    obtain ⟨⟨⟨hab, hadj⟩, ha, hb⟩, hv'⟩ := he
    dsimp only at hab hadj ha hb hv' ⊢
    by_cases h : a = v
    · rw [if_pos h]
      rw [h] at hab
      rw [if_pos hab, h]
    · rw [if_neg h]
      have hb' : b = v := hv'.resolve_left h
      rw [hb'] at hab
      rw [if_neg (not_lt.mpr hab.le), hb']
  · intro w hw
    rw [st_mem_N] at hw
    have hne : w ≠ v := hw.1.ne'
    by_cases h : v < w
    · simp only [if_pos h, if_true]
    · simp only [if_neg h, hne, if_false]
  · rintro ⟨a, b⟩ he
    rw [Finset.mem_filter, pf_mem_onSet, st_mem_active] at he
    obtain ⟨⟨⟨hab, hadj⟩, ha, hb⟩, hv'⟩ := he
    dsimp only at hab hadj ha hb hv' ⊢
    by_cases h : a = v
    · rw [if_pos h]
      rw [h]
      by_cases hy : y v = y b
      · rw [if_pos hy, if_pos hy.symm]
      · rw [if_neg hy, if_neg (Ne.symm hy)]
    · rw [if_neg h]
      have hb' : b = v := hv'.resolve_left h
      rw [hb'] at hadj
      rw [hb']
      by_cases hy : y a = y v
      · rw [if_pos hy, if_pos hy, st_sched_symm s hvalid v j hadj]
      · rw [if_neg hy, if_neg hy]

/-- The contribution of site `v` with label `c`, given the rest of `x`. -/
def st_site (s : Estimator.Setup) (v : Fin s.g.n) (j : ℕ) (x : Fin s.g.n → ℕ) (c : ℕ) : ℚ :=
  if c = s.blank v then s.blankWeight
  else ∏ w ∈ nbr s.g.graph v ∩ s.remainder, if x w = c then s.schedule v j v w else 1

/-- The exterior weight: everything not involving `v`. -/
def st_ext (s : Estimator.Setup) (v : Fin s.g.n) (j : ℕ) (x : Fin s.g.n → ℕ) : ℚ :=
  (∏ i ∈ s.remainder.erase v, if x i = s.blank i then s.blankWeight else 1) *
    ∏ e ∈ (onSet s.g.activeEdges s.remainder).filter (fun e => ¬ (e.1 = v ∨ e.2 = v)),
      (if x e.1 = x e.2 then s.schedule v j e.1 e.2 else 1)

/-- The exterior weight does not depend on the stage. -/
theorem st_ext_indep (s : Estimator.Setup) (v : Fin s.g.n) (j j' : ℕ) (x : Fin s.g.n → ℕ) :
    st_ext s v j x = st_ext s v j' x := by
  unfold st_ext
  congr 1
  refine Finset.prod_congr rfl fun e he => ?_
  have h := (Finset.mem_filter.mp he).2
  rw [not_or] at h
  have hmin : min e.1 e.2 ≠ v := by
    rcases min_choice e.1 e.2 with hm | hm <;> rw [hm]
    · exact h.1
    · exact h.2
  rw [st_sched_indep s v j j' hmin]

/-- Summing the site contributions over the labels at `v` gives the site sum. -/
theorem st_siteSum_eq (s : Estimator.Setup) (v : Fin s.g.n) (j : ℕ) (x : Fin s.g.n → ℕ) :
    s.siteSum v j x = ∑ c ∈ insert (s.blank v) (s.g.L v), st_site s v j x c := by
  rw [Finset.sum_insert (blank_notMem_L s v)]
  unfold Estimator.Setup.siteSum st_site
  rw [if_pos rfl]
  congr 1
  refine Finset.sum_congr rfl fun c hc => ?_
  have hne : c ≠ s.blank v := fun h => blank_notMem_L s v (h ▸ hc)
  rw [if_neg hne]

/-- The site sum ignores the label at `v`. -/
theorem st_siteSum_update (s : Estimator.Setup) (v : Fin s.g.n) (j : ℕ) (x : Fin s.g.n → ℕ)
    (c : ℕ) : s.siteSum v j (Function.update x v c) = s.siteSum v j x := by
  unfold Estimator.Setup.siteSum
  congr 1
  refine Finset.sum_congr rfl fun c' _ => Finset.prod_congr rfl fun w hw => ?_
  rw [Function.update_of_ne (st_adj_of_mem hw).ne']

/-- The stage weight factorizes as exterior times site contribution. -/
theorem st_W_factor (s : Estimator.Setup) (hvalid : s.g.valid) {v : Fin s.g.n}
    (hv : v ∈ s.remainder) (j : ℕ) (x : Fin s.g.n → ℕ)
    (hx : ∀ w, w ≠ v → x w ≠ s.blank v) (c : ℕ) :
    stageW s v j (Function.update x v c) = st_ext s v j x * st_site s v j x c := by
  have hbl : s.blankWeight ^
      (s.remainder.filter (fun i => Function.update x v c i = s.blank i)).card
      = (if c = s.blank v then s.blankWeight else 1) *
        ∏ i ∈ s.remainder.erase v, (if x i = s.blank i then s.blankWeight else 1) := by
    rw [← Finset.prod_const, Finset.prod_filter,
      ← Finset.mul_prod_erase s.remainder
        (fun i => if Function.update x v c i = s.blank i then s.blankWeight else 1) hv]
    rw [Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have hed : ∏ e ∈ onSet s.g.activeEdges s.remainder,
      (if Function.update x v c e.1 = Function.update x v c e.2
        then s.schedule v j e.1 e.2 else 1)
      = (∏ w ∈ nbr s.g.graph v ∩ s.remainder, if x w = c then s.schedule v j v w else 1) *
        ∏ e ∈ (onSet s.g.activeEdges s.remainder).filter (fun e => ¬ (e.1 = v ∨ e.2 = v)),
          (if x e.1 = x e.2 then s.schedule v j e.1 e.2 else 1) := by
    rw [← Finset.prod_filter_mul_prod_filter_not (onSet s.g.activeEdges s.remainder)
      (fun e => e.1 = v ∨ e.2 = v)]
    congr 1
    · rw [st_touch s hvalid hv j]
      refine Finset.prod_congr rfl fun w hw => ?_
      have hne : w ≠ v := (st_adj_of_mem hw).ne'
      rw [Function.update_of_ne hne, Function.update_self]
    · refine Finset.prod_congr rfl fun e he => ?_
      have h := (Finset.mem_filter.mp he).2
      rw [not_or] at h
      rw [Function.update_of_ne h.1, Function.update_of_ne h.2]
  unfold stageW st_ext st_site
  rw [hbl, hed]
  by_cases hc : c = s.blank v
  · have h1 : ∏ w ∈ nbr s.g.graph v ∩ s.remainder,
        (if x w = c then s.schedule v j v w else 1) = 1 := by
      refine Finset.prod_eq_one fun w hw => ?_
      have : x w ≠ c := hc ▸ hx w (st_adj_of_mem hw).ne'
      simp only [this, if_false]
    rw [h1, if_pos hc]
    ring
  · rw [if_neg hc, if_neg hc]
    ring

/-- Decompose a sum over the sampler states by the label at `v`. -/
theorem st_chain_split (s : Estimator.Setup) {v : Fin s.g.n} (hv : v ∈ s.remainder)
    (G : (Fin s.g.n → ℕ) → ℚ) :
    ∑ x ∈ chainStates s, G x =
      ∑ y ∈ (chainStates s).filter (fun y => y v = s.blank v),
        ∑ c ∈ insert (s.blank v) (s.g.L v), G (Function.update y v c) := by
  have hT : (if v ∈ s.remainder then insert (s.blank v) (s.g.L v)
      else ({s.blank v} : Finset ℕ)) = insert (s.blank v) (s.g.L v) := if_pos hv
  have hb : s.blank v ∈ (if v ∈ s.remainder then insert (s.blank v) (s.g.L v)
      else ({s.blank v} : Finset ℕ)) := by
    rw [hT]
    exact Finset.mem_insert_self _ _
  have h := st_sum_split (fun i => if i ∈ s.remainder then insert (s.blank i) (s.g.L i)
    else ({s.blank i} : Finset ℕ)) v (s.blank v) hb G
  simp only [hT] at h
  exact h

/-- **Unbiasedness**: averaging `Y` under the stage-`j` weights gives `Z_{j+1}`. -/
theorem sum_stageW_mul_stageY (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η)
    {v : Fin s.g.n} (hv : v ∈ s.remainder) (j : ℕ) :
    ∑ x ∈ chainStates s, stageW s v j x * stageY s v j x = stageZ s v (j + 1) := by
  unfold stageZ
  rw [st_chain_split s hv, st_chain_split s hv]
  refine Finset.sum_congr rfl fun y hy => ?_
  have hyb : ∀ w, w ≠ v → y w ≠ s.blank v :=
    fun w hw => st_ne_blank (Finset.mem_filter.mp hy).1 hw
  have hA := siteSum_pos s hvalid.1 hη0 v j y
  calc ∑ c ∈ insert (s.blank v) (s.g.L v),
        stageW s v j (Function.update y v c) * stageY s v j (Function.update y v c)
      = ∑ c ∈ insert (s.blank v) (s.g.L v),
          st_site s v j y c * (st_ext s v j y * (s.siteSum v (j + 1) y / s.siteSum v j y)) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [st_W_factor s hvalid hv j y hyb c]
        unfold stageY
        rw [st_siteSum_update, st_siteSum_update]
        ring
    _ = s.siteSum v j y * (st_ext s v j y * (s.siteSum v (j + 1) y / s.siteSum v j y)) := by
        rw [← Finset.sum_mul, ← st_siteSum_eq]
    _ = st_ext s v (j + 1) y * s.siteSum v (j + 1) y := by
        rw [st_ext_indep s v j (j + 1)]
        field_simp
    _ = ∑ c ∈ insert (s.blank v) (s.g.L v), stageW s v (j + 1) (Function.update y v c) := by
        rw [st_siteSum_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [st_W_factor s hvalid hv (j + 1) y hyb c]

/-! ## The variance budget -/

/-- Products of affine maps with nonnegative coefficients are nondecreasing on `[0, ∞)`. -/
theorem st_prod_affine_mono {ι : Type*} (E : Finset ι) (a b : ι → ℚ)
    (ha : ∀ e ∈ E, 0 ≤ a e) (hb : ∀ e ∈ E, 0 ≤ b e) {t t' : ℚ} (ht : 0 ≤ t) (htt : t ≤ t') :
    ∏ e ∈ E, (a e + b e * t) ≤ ∏ e ∈ E, (a e + b e * t') :=
  Finset.prod_le_prod (fun e he => add_nonneg (ha e he) (mul_nonneg (hb e he) ht))
    (fun e he => by
      have := mul_le_mul_of_nonneg_left htt (hb e he)
      linarith)

/-- Such products are midpoint-convex between `0` and `t`: `2 G(t/2) ≤ G(t) + G(0)`. -/
theorem st_prod_affine_half {ι : Type*} (E : Finset ι) (a b : ι → ℚ)
    (ha : ∀ e ∈ E, 0 ≤ a e) (hb : ∀ e ∈ E, 0 ≤ b e) {t : ℚ} (ht : 0 ≤ t) :
    2 * ∏ e ∈ E, (a e + b e * (t / 2)) ≤
      ∏ e ∈ E, (a e + b e * t) + ∏ e ∈ E, (a e + b e * 0) := by
  induction E using Finset.induction_on with
  | empty =>
      simp only [Finset.prod_empty]
      norm_num
  | insert j E hj ih =>
      have ha' : ∀ e ∈ E, 0 ≤ a e := fun e he => ha e (Finset.mem_insert_of_mem he)
      have hb' : ∀ e ∈ E, 0 ≤ b e := fun e he => hb e (Finset.mem_insert_of_mem he)
      have hIH := ih ha' hb'
      have haj := ha j (Finset.mem_insert_self j E)
      have hbj := hb j (Finset.mem_insert_self j E)
      have hqr := st_prod_affine_mono E a b ha' hb' (by linarith : (0 : ℚ) ≤ t / 2)
        (by linarith : t / 2 ≤ t)
      rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.prod_insert hj]
      nlinarith [mul_le_mul_of_nonneg_left hIH haj,
        mul_le_mul_of_nonneg_left hqr (mul_nonneg hbj ht)]

/-- Constant part of an edge factor at owner `v`. -/
def st_a (s : Estimator.Setup) (v : Fin s.g.n) (x : Fin s.g.n → ℕ)
    (e : Fin s.g.n × Fin s.g.n) : ℚ :=
  if x e.1 = x e.2 then (if min e.1 e.2 < v then s.target e.1 e.2
    else if min e.1 e.2 = v then s.target e.1 e.2 else 1) else 1

/-- Slope of an edge factor at owner `v` in the schedule parameter. -/
def st_b (s : Estimator.Setup) (v : Fin s.g.n) (x : Fin s.g.n → ℕ)
    (e : Fin s.g.n × Fin s.g.n) : ℚ :=
  if x e.1 = x e.2 then (if min e.1 e.2 < v then 0
    else if min e.1 e.2 = v then 1 - s.target e.1 e.2 else 0) else 0

/-- The stage partition function as a function of the schedule parameter `t = u_j`. -/
def st_F (s : Estimator.Setup) (v : Fin s.g.n) (t : ℚ) : ℚ :=
  ∑ x ∈ chainStates s, s.blankWeight ^ (s.remainder.filter (fun i => x i = s.blank i)).card *
    ∏ e ∈ onSet s.g.activeEdges s.remainder, (st_a s v x e + st_b s v x e * t)

theorem st_stageZ_eq_F (s : Estimator.Setup) (v : Fin s.g.n) (j : ℕ) :
    stageZ s v j = st_F s v (s.u j) := by
  unfold stageZ st_F stageW
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun e _ => ?_
  unfold st_a st_b Estimator.Setup.schedule
  dsimp only
  split_ifs <;> ring

theorem st_ab_nonneg (s : Estimator.Setup) (hvalid : s.g.valid) (v : Fin s.g.n)
    (x : Fin s.g.n → ℕ) {e : Fin s.g.n × Fin s.g.n}
    (he : e ∈ onSet s.g.activeEdges s.remainder) : 0 ≤ st_a s v x e ∧ 0 ≤ st_b s v x e := by
  have hadj : s.g.graph.Adj e.1 e.2 := adj_of_mem_activeEdges ((pf_mem_onSet _ _ e).mp he).1
  obtain ⟨h0, h1, -⟩ := target_mem_unit s hvalid hadj
  unfold st_a st_b
  split_ifs <;> constructor <;> linarith

theorem st_F_mono (s : Estimator.Setup) (hvalid : s.g.valid) (v : Fin s.g.n) {t t' : ℚ}
    (ht : 0 ≤ t) (htt : t ≤ t') : st_F s v t ≤ st_F s v t' := by
  unfold st_F
  refine Finset.sum_le_sum fun x _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (bs_blankWeight_nonneg s) _)
  exact st_prod_affine_mono _ _ _ (fun e he => (st_ab_nonneg s hvalid v x he).1)
    (fun e he => (st_ab_nonneg s hvalid v x he).2) ht htt

theorem st_F_half (s : Estimator.Setup) (hvalid : s.g.valid) (v : Fin s.g.n) {t : ℚ}
    (ht : 0 ≤ t) : 2 * st_F s v (t / 2) ≤ st_F s v t + st_F s v 0 := by
  unfold st_F
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  have h := st_prod_affine_half (onSet s.g.activeEdges s.remainder) (st_a s v x) (st_b s v x)
    (fun e he => (st_ab_nonneg s hvalid v x he).1)
    (fun e he => (st_ab_nonneg s hvalid v x he).2) ht
  have hw := pow_nonneg (bs_blankWeight_nonneg s)
    (s.remainder.filter (fun i => x i = s.blank i)).card
  nlinarith [mul_le_mul_of_nonneg_left h hw]

theorem st_Z_succ_le (s : Estimator.Setup) (hvalid : s.g.valid) (v : Fin s.g.n) {j : ℕ}
    (hj : j < s.k) : stageZ s v (j + 1) ≤ stageZ s v j := by
  rw [st_stageZ_eq_F, st_stageZ_eq_F]
  have h1 := u_succ_le_half s hj
  have h2 := u_nonneg s (j + 1)
  exact st_F_mono s hvalid v h2 (by linarith)

theorem st_Z_two (s : Estimator.Setup) (hvalid : s.g.valid) (v : Fin s.g.n) {j : ℕ}
    (hj : j < s.k) : 2 * stageZ s v (j + 1) ≤ stageZ s v j + stageZ s v s.k := by
  rw [st_stageZ_eq_F, st_stageZ_eq_F, st_stageZ_eq_F, u_k]
  have h1 := u_succ_le_half s hj
  have h2 := u_nonneg s (j + 1)
  have h3 := st_F_mono s hvalid v h2 h1
  have h4 := st_F_half s hvalid v (u_nonneg s j)
  linarith

/-- One term of the variance budget. -/
theorem st_var_term (Zj Zj1 Zk : ℚ) (hj : 0 < Zj) (hj1 : 0 < Zj1) (hk : 0 < Zk)
    (hle : Zj1 ≤ Zj) (h2 : 2 * Zj1 ≤ Zj + Zk) :
    (1 - Zj1 / Zj) * (Zj1 / Zj - 1 / 2) ≤ Zk / 2 * (1 / Zj1 - 1 / Zj) := by
  have h1 : 0 ≤ 1 - Zj1 / Zj := by
    rw [sub_nonneg, div_le_one hj]
    exact hle
  have key : Zj1 / Zj - 1 / 2 ≤ Zk / (2 * Zj) := by
    have e : Zj1 / Zj - 1 / 2 = (2 * Zj1 - Zj) / (2 * Zj) := by
      field_simp
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have step1 := mul_le_mul_of_nonneg_left key h1
  have e2 : (1 - Zj1 / Zj) * (Zk / (2 * Zj)) = Zk * (Zj - Zj1) / (2 * Zj * Zj) := by
    field_simp
  have e3 : Zk / 2 * (1 / Zj1 - 1 / Zj) = Zk * (Zj - Zj1) / (2 * Zj * Zj1) := by
    field_simp
  have step2 : Zk * (Zj - Zj1) / (2 * Zj * Zj) ≤ Zk * (Zj - Zj1) / (2 * Zj * Zj1) :=
    div_le_div_of_nonneg_left (mul_nonneg hk.le (by linarith)) (by positivity)
      (by nlinarith)
  rw [e2] at step1
  rw [e3]
  linarith

/-- **Variance budget per site.** -/
theorem sum_var_budget (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η)
    (hη1 : s.η < 1) {v : Fin s.g.n} (hv : v ∈ s.remainder) :
    ∑ j ∈ Finset.range s.k,
      (1 - stageZ s v (j + 1) / stageZ s v j) * (stageZ s v (j + 1) / stageZ s v j - 1 / 2)
      ≤ 1 / 2 := by
  -- neither `v ∈ R` nor `η < 1` is needed for this bound
  have _ := hv
  have _ := hη1
  have hZ := fun j => stageZ_pos s hvalid hη0 v j
  have htel := Finset.sum_range_sub (fun j => 1 / stageZ s v j) s.k
  calc ∑ j ∈ Finset.range s.k,
        (1 - stageZ s v (j + 1) / stageZ s v j) * (stageZ s v (j + 1) / stageZ s v j - 1 / 2)
      ≤ ∑ j ∈ Finset.range s.k,
          stageZ s v s.k / 2 * (1 / stageZ s v (j + 1) - 1 / stageZ s v j) :=
        Finset.sum_le_sum fun j hj => st_var_term _ _ _ (hZ j) (hZ (j + 1)) (hZ s.k)
          (st_Z_succ_le s hvalid v (Finset.mem_range.mp hj))
          (st_Z_two s hvalid v (Finset.mem_range.mp hj))
    _ = stageZ s v s.k / 2 * (1 / stageZ s v s.k - 1 / stageZ s v 0) := by
        rw [← Finset.mul_sum, htel]
    _ ≤ 1 / 2 := by
        have h0 := hZ 0
        have hk := hZ s.k
        have e : stageZ s v s.k / 2 * (1 / stageZ s v s.k - 1 / stageZ s v 0) =
            1 / 2 - stageZ s v s.k / (2 * stageZ s v 0) := by
          field_simp
        rw [e]
        have : 0 ≤ stageZ s v s.k / (2 * stageZ s v 0) := by positivity
        linarith

/-! ## The telescoping product -/

/-- Weight of the system in which exactly the owners of index `< m` have reached
their target factor. -/
def st_HW (s : Estimator.Setup) (m : ℕ) (x : Fin s.g.n → ℕ) : ℚ :=
  s.blankWeight ^ (s.remainder.filter (fun i => x i = s.blank i)).card *
    ∏ e ∈ onSet s.g.activeEdges s.remainder,
      (if x e.1 = x e.2 then (if (min e.1 e.2).val < m then s.target e.1 e.2 else 1) else 1)

def st_H (s : Estimator.Setup) (m : ℕ) : ℚ := ∑ x ∈ chainStates s, st_HW s m x

theorem st_HW_nonneg (s : Estimator.Setup) (hvalid : s.g.valid) (m : ℕ) (x : Fin s.g.n → ℕ) :
    0 ≤ st_HW s m x := by
  unfold st_HW
  refine mul_nonneg (pow_nonneg (bs_blankWeight_nonneg s) _) (Finset.prod_nonneg ?_)
  intro e he
  have hadj : s.g.graph.Adj e.1 e.2 :=
    adj_of_mem_activeEdges ((pf_mem_onSet _ _ e).mp he).1
  have := (target_mem_unit s hvalid hadj).1
  split_ifs <;> linarith

theorem st_H_pos (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η) (m : ℕ) :
    0 < st_H s m := by
  unfold st_H
  have hpos : 0 < st_HW s m s.blank := by
    unfold st_HW
    have h1 : s.remainder.filter (fun i => s.blank i = s.blank i) = s.remainder :=
      Finset.filter_true_of_mem fun _ _ => rfl
    have h2 : ∏ e ∈ onSet s.g.activeEdges s.remainder,
        (if s.blank e.1 = s.blank e.2 then
          (if (min e.1 e.2).val < m then s.target e.1 e.2 else 1) else 1) = 1 := by
      refine Finset.prod_eq_one fun e he => ?_
      have hne : e.1 ≠ e.2 := ne_of_mem_activeEdges ((pf_mem_onSet _ _ e).mp he).1
      have hb : s.blank e.1 ≠ s.blank e.2 := fun h => hne (blank_injective s h)
      simp only [hb, if_false]
    rw [h1, h2, mul_one]
    exact pow_pos (blankWeight_pos s hη0) _
  exact lt_of_lt_of_le hpos
    (Finset.single_le_sum (fun x _ => st_HW_nonneg s hvalid m x) (st_blank_mem s))

/-- At the last stage of `v` the owners `≤ v` have reached their target. -/
theorem st_sched_k (s : Estimator.Setup) (v a b : Fin s.g.n) :
    s.schedule v s.k a b = if (min a b).val < v.val + 1 then s.target a b else 1 := by
  unfold Estimator.Setup.schedule
  dsimp only
  rw [u_k, mul_zero, add_zero]
  rcases lt_trichotomy (min a b) v with h | h | h
  · have h' : (min a b).val < v.val + 1 := by
      have := Fin.lt_def.mp h
      omega
    rw [if_pos h, if_pos h']
  · have h' : (min a b).val < v.val + 1 := by
      rw [h]
      omega
    have hn : ¬ min a b < v := by
      rw [h]
      exact lt_irrefl v
    rw [if_neg hn, if_pos h, if_pos h']
  · have h' : ¬ (min a b).val < v.val + 1 := by
      have := Fin.lt_def.mp h
      omega
    rw [if_neg (not_lt.mpr h.le), if_neg h.ne', if_neg h']

/-- At the first stage of `v` only the owners `< v` have reached their target. -/
theorem st_sched_zero (s : Estimator.Setup) (hk : 0 < s.k) (v a b : Fin s.g.n) :
    s.schedule v 0 a b = if (min a b).val < v.val then s.target a b else 1 := by
  unfold Estimator.Setup.schedule
  dsimp only
  rw [u_zero s hk]
  rcases lt_trichotomy (min a b) v with h | h | h
  · rw [if_pos h, if_pos (Fin.lt_def.mp h)]
  · have hn : ¬ min a b < v := by
      rw [h]
      exact lt_irrefl v
    have h' : ¬ (min a b).val < v.val := by
      rw [h]
      exact lt_irrefl _
    rw [if_neg hn, if_pos h, if_neg h']
    ring
  · have h' : ¬ (min a b).val < v.val := by
      have := Fin.lt_def.mp h
      omega
    rw [if_neg (not_lt.mpr h.le), if_neg h.ne', if_neg h']

theorem st_stageZ_k (s : Estimator.Setup) (v : Fin s.g.n) :
    stageZ s v s.k = st_H s (v.val + 1) := by
  unfold stageZ st_H stageW st_HW
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [st_sched_k]

theorem st_stageZ_zero (s : Estimator.Setup) (hk : 0 < s.k) (v : Fin s.g.n) :
    stageZ s v 0 = st_H s v.val := by
  unfold stageZ st_H stageW st_HW
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [st_sched_zero s hk]

/-- Passing an index carried by no site of the remainder changes nothing. -/
theorem st_H_succ (s : Estimator.Setup) (m : ℕ) (hm : ∀ w ∈ s.remainder, w.val ≠ m) :
    st_H s (m + 1) = st_H s m := by
  unfold st_H st_HW
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun e he => ?_
  have hmem : min e.1 e.2 ∈ s.remainder := by
    obtain ⟨-, h1, h2⟩ := (pf_mem_onSet _ _ e).mp he
    rcases min_choice e.1 e.2 with h | h <;> rw [h]
    · exact h1
    · exact h2
  have hne := hm _ hmem
  have hiff : (min e.1 e.2).val < m + 1 ↔ (min e.1 e.2).val < m := by omega
  simp only [hiff]

/-- Before any edge is lowered the sum factorizes. -/
theorem st_H_zero (s : Estimator.Setup) :
    st_H s 0 = ∏ i ∈ s.remainder, ((s.g.L i).card + s.blankWeight : ℚ) := by
  have hw : ∀ x : Fin s.g.n → ℕ, st_HW s 0 x = ∏ i, (if i ∈ s.remainder then
      (if x i = s.blank i then s.blankWeight else 1) else 1) := by
    intro x
    unfold st_HW
    have h1 : ∏ e ∈ onSet s.g.activeEdges s.remainder, (if x e.1 = x e.2 then
        (if (min e.1 e.2).val < 0 then s.target e.1 e.2 else 1) else 1) = 1 :=
      Finset.prod_eq_one fun e _ => by simp
    rw [h1, mul_one, ← Finset.prod_const, Finset.prod_filter, Finset.prod_ite_mem_eq]
  unfold st_H chainStates
  simp only [hw]
  have key := Finset.prod_univ_sum
    (fun i => if i ∈ s.remainder then insert (s.blank i) (s.g.L i)
      else ({s.blank i} : Finset ℕ))
    (fun i c => if i ∈ s.remainder then (if c = s.blank i then s.blankWeight else 1)
      else (1 : ℚ))
  rw [← key, ← Finset.prod_ite_mem_eq s.remainder
    (fun i => ((s.g.L i).card + s.blankWeight : ℚ))]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ s.remainder
  · simp only [hi, ↓reduceIte]
    rw [Finset.sum_insert (blank_notMem_L s i), if_pos rfl]
    have h2 : ∑ c ∈ s.g.L i, (if c = s.blank i then s.blankWeight else 1)
        = ((s.g.L i).card : ℚ) := by
      rw [Finset.sum_congr rfl fun c hc => if_neg (fun (h : c = s.blank i) => blank_notMem_L s i (h ▸ hc))]
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [h2, add_comm]
  · simp only [hi, ↓reduceIte, Finset.sum_const, Finset.card_singleton, one_smul]

/-- After every edge is lowered we get `Z_{R,λ}`. -/
theorem st_H_n (s : Estimator.Setup) : st_H s s.g.n = blankZ s := by
  unfold st_H blankZ
  refine Finset.sum_nbij' (fun x i => if i ∈ s.remainder then x i else 0)
    (fun y i => if i ∈ s.remainder then y i else s.blank i) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [Fintype.mem_piFinset]
    intro i
    have h := Fintype.mem_piFinset.mp hx i
    by_cases hi : i ∈ s.remainder
    · simp only [hi, ↓reduceIte] at h ⊢
      exact h
    · simp only [hi, ↓reduceIte]
      exact Finset.mem_singleton_self 0
  · intro y hy
    unfold chainStates
    rw [Fintype.mem_piFinset]
    intro i
    have h := Fintype.mem_piFinset.mp hy i
    by_cases hi : i ∈ s.remainder
    · simp only [hi, ↓reduceIte] at h ⊢
      exact h
    · simp only [hi, ↓reduceIte]
      exact Finset.mem_singleton_self _
  · intro x hx
    funext i
    by_cases hi : i ∈ s.remainder
    · simp only [hi, ↓reduceIte]
    · simp only [hi, ↓reduceIte]
      have h := Fintype.mem_piFinset.mp hx i
      simp only [hi, ↓reduceIte] at h
      exact (Finset.mem_singleton.mp h).symm
  · intro y hy
    funext i
    by_cases hi : i ∈ s.remainder
    · simp only [hi, ↓reduceIte]
    · simp only [hi, ↓reduceIte]
      have h := Fintype.mem_piFinset.mp hy i
      simp only [hi, ↓reduceIte] at h
      exact (Finset.mem_singleton.mp h).symm
  · intro x _
    unfold st_HW
    have hf : s.remainder.filter (fun i => x i = s.blank i) =
        s.remainder.filter (fun i => (if i ∈ s.remainder then x i else 0) = s.blank i) :=
      Finset.filter_congr fun i hi => by simp only [hi, ↓reduceIte]
    rw [hf]
    congr 1
    refine Finset.prod_congr rfl fun e he => ?_
    obtain ⟨-, h1, h2⟩ := (pf_mem_onSet _ _ e).mp he
    have hlt : (min e.1 e.2).val < s.g.n := (min e.1 e.2).isLt
    simp only [sep_w, h1, h2, hlt, ↓reduceIte]

theorem st_list_telescope (f : ℕ → ℚ) (hf : ∀ j, f j ≠ 0) (n : ℕ) :
    ((List.range n).map (fun j => f (j + 1) / f j)).prod = f n / f 0 := by
  induction n with
  | zero => simp [div_self (hf 0)]
  | succ n ih =>
      rw [List.range_succ, List.map_append, List.prod_append, ih]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rw [div_mul_div_comm, mul_comm (f n) (f (n + 1)), mul_div_mul_right _ _ (hf n)]

theorem st_range_telescope (f : ℕ → ℚ) (hf : ∀ j, f j ≠ 0) (n : ℕ) :
    ∏ m ∈ Finset.range n, f (m + 1) / f m = f n / f 0 := by
  induction n with
  | zero => simp [div_self (hf 0)]
  | succ n ih =>
      rw [Finset.prod_range_succ, ih]
      rw [div_mul_div_comm, mul_comm (f n) (f (n + 1)), mul_div_mul_right _ _ (hf n)]

/-- With no colors at all there is a single stage count `k = 0`. -/
theorem st_Q_zero_of_k (s : Estimator.Setup) (hη0 : 0 < s.η) (hk : s.k = 0) : s.g.Q = 0 := by
  by_contra hQ
  have hQ1 : (1 : ℚ) ≤ (s.g.Q : ℚ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hQ
  have hbw := blankWeight_pos s hη0
  have hx1 : (1 : ℚ) < 1 + (s.g.Q : ℚ) / s.blankWeight := by
    have := div_pos (by linarith : (0 : ℚ) < (s.g.Q : ℚ)) hbw
    linarith
  have hx : (1 : ℝ) < (((1 + (s.g.Q : ℚ) / s.blankWeight : ℚ)) : ℝ) := by exact_mod_cast hx1
  have hlog : 0 < Real.log (((1 + (s.g.Q : ℚ) / s.blankWeight : ℚ)) : ℝ) / Real.log 2 :=
    div_pos (Real.log_pos hx) (Real.log_pos (by norm_num))
  have hpos : 0 < s.k := by
    unfold Estimator.Setup.k Estimator.cLog
    exact Nat.ceil_pos.mpr hlog
  omega

/-- With no colors the edge factors never act. -/
theorem st_H_const (s : Estimator.Setup) (hQ : s.g.Q = 0) (m : ℕ) : st_H s m = st_H s 0 := by
  have hL : ∀ i, s.g.L i = ∅ := by
    intro i
    have h : Finset.univ.biUnion s.g.L = ∅ := Finset.card_eq_zero.mp hQ
    exact Finset.subset_empty.mp
      (h ▸ Finset.subset_biUnion_of_mem s.g.L (Finset.mem_univ i))
  have hbl : ∀ x ∈ chainStates s, ∀ i, x i = s.blank i := by
    intro x hx i
    have h := Fintype.mem_piFinset.mp hx i
    split_ifs at h
    · rw [hL, insert_empty_eq] at h
      exact Finset.mem_singleton.mp h
    · exact Finset.mem_singleton.mp h
  unfold st_H
  refine Finset.sum_congr rfl fun x hx => ?_
  unfold st_HW
  congr 1
  refine Finset.prod_congr rfl fun e he => ?_
  have hE := ((pf_mem_onSet _ _ e).mp he).1
  have hne : x e.1 ≠ x e.2 := by
    rw [hbl x hx e.1, hbl x hx e.2]
    exact fun h => ne_of_mem_activeEdges hE (blank_injective s h)
  simp only [hne, ↓reduceIte]

/-- **The telescoping product of the stage ratios equals `Z_{R,λ}`.** -/
theorem batch_mean_product (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η) :
    (∏ i ∈ s.remainder, ((s.g.L i).card + s.blankWeight : ℚ)) *
      ((s.remainder.sort (· ≤ ·)).map (fun v =>
        ((List.range s.k).map (fun j => stageZ s v (j + 1) / stageZ s v j)).prod)).prod
    = blankZ s := by
  have hZ : ∀ v j, stageZ s v j ≠ 0 := fun v j => (stageZ_pos s hvalid hη0 v j).ne'
  have hH : ∀ m, st_H s m ≠ 0 := fun m => (st_H_pos s hvalid hη0 m).ne'
  have hin : ∀ v, ((List.range s.k).map (fun j => stageZ s v (j + 1) / stageZ s v j)).prod
      = stageZ s v s.k / stageZ s v 0 :=
    fun v => st_list_telescope (fun j => stageZ s v j) (hZ v) s.k
  simp only [hin]
  rw [← List.prod_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
  rw [← st_H_zero, ← st_H_n]
  rcases Nat.eq_zero_or_pos s.k with hk | hk
  · have hQ := st_Q_zero_of_k s hη0 hk
    have h1 : ∀ v, stageZ s v s.k / stageZ s v 0 = 1 := fun v => by
      rw [hk]
      exact div_self (hZ v 0)
    simp only [h1, Finset.prod_const_one, mul_one]
    exact (st_H_const s hQ s.g.n).symm
  · have h1 : ∀ v, stageZ s v s.k / stageZ s v 0 = st_H s (v.val + 1) / st_H s v.val :=
      fun v => by rw [st_stageZ_k, st_stageZ_zero s hk]
    simp only [h1]
    have h2 : ∏ v ∈ s.remainder, st_H s (v.val + 1) / st_H s v.val
        = ∏ v : Fin s.g.n, st_H s (v.val + 1) / st_H s v.val := by
      refine Finset.prod_subset (Finset.subset_univ _) fun v _ hv => ?_
      have : st_H s (v.val + 1) = st_H s v.val :=
        st_H_succ s v.val (fun w hw heq => hv (Fin.ext heq ▸ hw))
      rw [this, div_self (hH _)]
    have h3 := Fin.prod_univ_eq_prod_range (fun m => st_H s (m + 1) / st_H s m) s.g.n
    rw [h2, h3, st_range_telescope (fun m => st_H s m) hH s.g.n]
    field_simp [hH 0]

end Forest.Est
