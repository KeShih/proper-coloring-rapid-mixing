import Proofs.EstBatchLaw
import Proofs.EstExhaust

/-!
# Est: the per-batch estimate of Lemma `count:partial`, given the sampler accuracy

`paper/v4/main.tex`, Lemma `count:partial`: with exact samples the chance of relative error above
`a = η/8` is at most `1/8` (Chebyshev); replacing the samples by runs of the sampler adds at most
`LJψ = 1/24`; exhausting the batch cap costs at most `1/12` (Markov).  Total `1/4`.

* `piD s v j`: the stage law `π_{v,j}` (weights `stageW / stageZ` on `chainStates`).
* `exact_batch_le`: the ideal batch with exact samples leaves the window with probability `≤ 1/8`.
* `hbatch_of_tv`: if every sample law is within `ℓ¹` distance `ψ` of its stage law, every batch
  leaves the window `[(1-η/8) Z_{R,λ}, (1+η/8) Z_{R,λ}]` with probability at most `1/4`.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Est
open Forest Forest.Estimator Forest.Bit

/-! ## The stage law -/

/-- The stationary law of the stage `(v, j)`. -/
def piD (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η) (v : Fin s.g.n) (j : ℕ) :
    FDist (Fin s.g.n → ℕ) where
  supp := chainStates s
  w x := if x ∈ chainStates s then ((stageW s v j x / stageZ s v j : ℚ) : ℝ) else 0
  nonneg x := by
    split_ifs
    · have h1 := stageW_nonneg s hvalid v j x
      have h2 := stageZ_pos s hvalid hη0 v j
      exact_mod_cast div_nonneg h1 h2.le
    · exact le_rfl
  zero_of_notMem x hx := by rw [if_neg hx]

theorem piD_sum (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η) (v : Fin s.g.n)
    (j : ℕ) (φ : (Fin s.g.n → ℕ) → ℝ) :
    ∑ x ∈ (piD s hvalid hη0 v j).supp, (piD s hvalid hη0 v j).w x * φ x
      = ∑ x ∈ chainStates s, ((stageW s v j x / stageZ s v j : ℚ) : ℝ) * φ x := by
  refine Finset.sum_congr rfl (fun x hx => ?_)
  show (if x ∈ chainStates s then _ else 0) * φ x = _
  rw [if_pos hx]

/-- `∑_x (W x / Z) · f x`, computed in `ℚ`. -/
theorem hb_sum_div (s : Estimator.Setup) (v : Fin s.g.n) (j : ℕ) (f : (Fin s.g.n → ℕ) → ℚ) :
    ∑ x ∈ chainStates s, ((stageW s v j x / stageZ s v j : ℚ) : ℝ) * (f x : ℝ)
      = (((∑ x ∈ chainStates s, stageW s v j x * f x) / stageZ s v j : ℚ) : ℝ) := by
  rw [div_eq_mul_inv, Finset.sum_mul, Rat.cast_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  push_cast
  ring

theorem total_piD (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η) (v : Fin s.g.n)
    (j : ℕ) : (piD s hvalid hη0 v j).total = 1 := by
  unfold FDist.total
  rw [FDist.mass_true]
  have h := piD_sum s hvalid hη0 v j (fun _ => ((1 : ℚ) : ℝ))
  simp only [Rat.cast_one, mul_one] at h
  rw [h]
  have h2 := hb_sum_div s v j (fun _ => 1)
  simp only [Rat.cast_one, mul_one] at h2
  rw [h2]
  have hZ := stageZ_pos s hvalid hη0 v j
  have : (∑ x ∈ chainStates s, stageW s v j x) / stageZ s v j = 1 := by
    rw [div_eq_one_iff_eq hZ.ne']
    rfl
  rw [this, Rat.cast_one]

/-! ## A clamped ratio and congruence of batches -/

/-- The averaged ratio, replaced by `1` outside the stages actually used. -/
def hbY (s : Estimator.Setup) (v : Fin s.g.n) (j : ℕ) (x : Fin s.g.n → ℕ) : ℚ :=
  if v ∈ s.remainder ∧ j < s.k then stageY s v j x else 1

theorem hbY_mem (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η) (hη1 : s.η < 1)
    (v : Fin s.g.n) (j : ℕ) (x : Fin s.g.n → ℕ) : (1 / 2 : ℚ) ≤ hbY s v j x ∧ hbY s v j x ≤ 1 := by
  unfold hbY
  split_ifs with h
  · exact stageY_mem s hvalid hη0 hη1 h.1 h.2 x
  · norm_num

theorem hb_mapM_congr {α β : Type} (xs : List α) (F F' : α → FDist β)
    (h : ∀ x ∈ xs, F x = F' x) : FDist.mapM xs F = FDist.mapM xs F' := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [FDist.mapM]
    rw [h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem hb_batchD_congr {σ α : Type} (vs : List σ) (k J : ℕ) (P : σ → ℕ → FDist α)
    (Y Y' : σ → ℕ → α → ℚ) (z₀ : ℚ) (h : ∀ v ∈ vs, ∀ j < k, Y v j = Y' v j) :
    batchD vs k J P Y z₀ = batchD vs k J P Y' z₀ := by
  unfold batchD
  rw [hb_mapM_congr vs _ (fun v => (FDist.mapM (List.range k)
    (fun j => meanD J (P v j) (Y' v j))).bind fun byStage => FDist.dirac byStage.prod)]
  intro v hv
  rw [hb_mapM_congr (List.range k) _ (fun j => meanD J (P v j) (Y' v j))]
  intro j hj
  rw [h v hv j (List.mem_range.mp hj)]

theorem oneBatchD_eq_batchD_hbY (s : Estimator.Setup) :
    oneBatchD s = batchD (s.remainder.sort (· ≤ ·)) s.k s.J (sampleD s) (hbY s)
      (∏ i ∈ s.remainder, ((s.g.L i).card + s.blankWeight : ℚ)) := by
  rw [oneBatchD_eq_batchD]
  apply hb_batchD_congr
  intro v hv j hj
  funext x
  unfold hbY
  rw [if_pos ⟨(Finset.mem_sort _).mp hv, hj⟩]
  rfl

/-! ## List sums -/

theorem hb_list_range_sum (k : ℕ) (f : ℕ → ℝ) :
    ((List.range k).map f).sum = ∑ j ∈ Finset.range k, f j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

theorem hb_list_sum_le_const {σ : Type} (l : List σ) (f : σ → ℝ) (c : ℝ) (h : ∀ v ∈ l, f v ≤ c) :
    (l.map f).sum ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons v l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h v List.mem_cons_self
    have h2 := ih (fun u hu => h u (List.mem_cons_of_mem v hu))
    push_cast
    linarith

/-! ## Exact samples: Chebyshev -/

theorem hb_mean_eq (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η) {v : Fin s.g.n}
    (hv : v ∈ s.remainder) {j : ℕ} (hj : j < s.k) :
    ∑ x ∈ (piD s hvalid hη0 v j).supp, (piD s hvalid hη0 v j).w x * (hbY s v j x : ℝ)
      = ((stageZ s v (j + 1) / stageZ s v j : ℚ) : ℝ) := by
  rw [piD_sum, hb_sum_div]
  congr 2
  have hY : ∀ x, hbY s v j x = stageY s v j x := fun x => by
    unfold hbY
    rw [if_pos ⟨hv, hj⟩]
  simp only [hY]
  exact sum_stageW_mul_stageY s hvalid hη0 hv j

/-- `exp x - 1 ≤ 2x` for `0 ≤ x ≤ 1/2`. -/
theorem hb_exp_sub_one_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : Real.exp x - 1 ≤ 2 * x := by
  have hneg := Real.add_one_le_exp (-x)
  have hmul : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have hpos := Real.exp_pos x
  nlinarith

theorem exact_batch_le (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η)
    (hη1 : s.η < 1) (hh : 1 ≤ s.h) :
    (batchD (s.remainder.sort (· ≤ ·)) s.k s.J (piD s hvalid hη0) (hbY s)
        (∏ i ∈ s.remainder, ((s.g.L i).card + s.blankWeight : ℚ))).mass
      (fun z => ¬ ((1 - s.η / 8) * blankZ s ≤ z ∧ z ≤ (1 + s.η / 8) * blankZ s)) ≤ 1 / 8 := by
  set vs := s.remainder.sort (· ≤ ·) with hvs
  set z₀ : ℚ := ∏ i ∈ s.remainder, ((s.g.L i).card + s.blankWeight : ℚ) with hz₀
  have hlam := blankWeight_pos s hη0
  have hz₀pos : 0 < z₀ := Finset.prod_pos (fun i _ => by positivity)
  have hJ : 0 < s.J := ex_one_le_J s hh hη0
  set a : ℝ := (s.η : ℝ) / 8 with ha
  have ha0 : 0 < a := by
    have : (0 : ℝ) < (s.η : ℝ) := by exact_mod_cast hη0
    rw [ha]; positivity
  have hmem_vs : ∀ v ∈ vs, v ∈ s.remainder := fun v hv => (Finset.mem_sort _).mp hv
  -- the variance budget
  have hV : ((vs.map fun v => ((List.range s.k).map fun j =>
      (∑ x ∈ (piD s hvalid hη0 v j).supp, (piD s hvalid hη0 v j).w x * (hbY s v j x : ℝ) ^ 2)
        - (∑ x ∈ (piD s hvalid hη0 v j).supp,
            (piD s hvalid hη0 v j).w x * (hbY s v j x : ℝ)) ^ 2).sum).sum)
      ≤ (s.h : ℝ) / 2 := by
    have hper : ∀ v ∈ vs, ((List.range s.k).map fun j =>
        (∑ x ∈ (piD s hvalid hη0 v j).supp, (piD s hvalid hη0 v j).w x * (hbY s v j x : ℝ) ^ 2)
          - (∑ x ∈ (piD s hvalid hη0 v j).supp,
              (piD s hvalid hη0 v j).w x * (hbY s v j x : ℝ)) ^ 2).sum ≤ 1 / 2 := by
      intro v hv
      have hvR := hmem_vs v hv
      rw [hb_list_range_sum]
      have hterm : ∀ j ∈ Finset.range s.k,
          (∑ x ∈ (piD s hvalid hη0 v j).supp, (piD s hvalid hη0 v j).w x * (hbY s v j x : ℝ) ^ 2)
            - (∑ x ∈ (piD s hvalid hη0 v j).supp,
                (piD s hvalid hη0 v j).w x * (hbY s v j x : ℝ)) ^ 2
          ≤ (((1 - stageZ s v (j + 1) / stageZ s v j)
              * (stageZ s v (j + 1) / stageZ s v j - 1 / 2) : ℚ) : ℝ) := by
        intro j hj
        have hjk := Finset.mem_range.mp hj
        have hvar := bl_var_le_of_mem_Icc (piD s hvalid hη0 v j) (total_piD s hvalid hη0 v j)
          (fun x => (hbY s v j x : ℝ)) (fun x _ => by
            have := hbY_mem s hvalid hη0 hη1 v j x
            constructor
            · have h := this.1
              have : ((1 / 2 : ℚ) : ℝ) ≤ (hbY s v j x : ℝ) := by exact_mod_cast h
              simpa using this
            · exact_mod_cast this.2)
        have hE := hb_mean_eq s hvalid hη0 hvR hjk
        unfold FDist.E at hvar
        rw [hE] at hvar
        rw [hE]
        push_cast at hvar ⊢
        exact hvar
      calc ∑ j ∈ Finset.range s.k,
            ((∑ x ∈ (piD s hvalid hη0 v j).supp, (piD s hvalid hη0 v j).w x * (hbY s v j x : ℝ) ^ 2)
              - (∑ x ∈ (piD s hvalid hη0 v j).supp,
                  (piD s hvalid hη0 v j).w x * (hbY s v j x : ℝ)) ^ 2)
          ≤ ∑ j ∈ Finset.range s.k, (((1 - stageZ s v (j + 1) / stageZ s v j)
              * (stageZ s v (j + 1) / stageZ s v j - 1 / 2) : ℚ) : ℝ) :=
            Finset.sum_le_sum hterm
        _ = ((∑ j ∈ Finset.range s.k, (1 - stageZ s v (j + 1) / stageZ s v j)
              * (stageZ s v (j + 1) / stageZ s v j - 1 / 2) : ℚ) : ℝ) := by push_cast; rfl
        _ ≤ 1 / 2 := by
            have := sum_var_budget s hvalid hη0 hη1 hvR
            have h' : ((∑ j ∈ Finset.range s.k, (1 - stageZ s v (j + 1) / stageZ s v j)
                * (stageZ s v (j + 1) / stageZ s v j - 1 / 2) : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by
              exact_mod_cast this
            simpa using h'
    have := hb_list_sum_le_const vs _ (1 / 2) hper
    have hlen : (vs.length : ℝ) = s.h := by
      rw [hvs, Finset.length_sort]
      rfl
    rw [hlen] at this
    linarith
  have hcheb := batch_chebyshev vs s.k s.J hJ (piD s hvalid hη0) (total_piD s hvalid hη0)
    (hbY s) (fun v j x _ => hbY_mem s hvalid hη0 hη1 v j x) ((s.h : ℝ) / 2) hV z₀ hz₀pos a ha0
  -- the centre is `Z_{R,λ}`
  have hm : (z₀ : ℝ) * (vs.map fun v => ((List.range s.k).map fun j =>
      ∑ x ∈ (piD s hvalid hη0 v j).supp, (piD s hvalid hη0 v j).w x * (hbY s v j x : ℝ)).prod).prod
      = (blankZ s : ℝ) := by
    have hinner : ∀ v ∈ vs, ((List.range s.k).map fun j =>
        ∑ x ∈ (piD s hvalid hη0 v j).supp, (piD s hvalid hη0 v j).w x * (hbY s v j x : ℝ)).prod
        = ((((List.range s.k).map fun j => stageZ s v (j + 1) / stageZ s v j).prod : ℚ) : ℝ) := by
      intro v hv
      rw [Rat.cast_list_prod, List.map_map]
      congr 1
      refine List.map_congr_left (fun j hj => ?_)
      exact hb_mean_eq s hvalid hη0 (hmem_vs v hv) (List.mem_range.mp hj)
    have hcast : (((z₀ * (vs.map fun v => ((List.range s.k).map fun j =>
        stageZ s v (j + 1) / stageZ s v j).prod).prod : ℚ)) : ℝ)
        = (z₀ : ℝ) * (vs.map fun v => ((((List.range s.k).map fun j =>
            stageZ s v (j + 1) / stageZ s v j).prod : ℚ) : ℝ)).prod := by
      rw [Rat.cast_mul, Rat.cast_list_prod, List.map_map]
      rfl
    rw [List.map_congr_left hinner, ← hcast, hz₀, batch_mean_product s hvalid hη0]
  simp only [hm] at hcheb
  -- the window event lies inside the Chebyshev event
  have hsub : ∀ z : ℚ, ¬ ((1 - s.η / 8) * blankZ s ≤ z ∧ z ≤ (1 + s.η / 8) * blankZ s) →
      a * (blankZ s : ℝ) < |(z : ℝ) - (blankZ s : ℝ)| := by
    intro z hz
    by_contra hcon
    push Not at hcon
    rw [abs_le] at hcon
    apply hz
    constructor
    · have : ((1 - s.η / 8) * blankZ s : ℚ) ≤ z := by
        have h1 : (((1 - s.η / 8) * blankZ s : ℚ) : ℝ) ≤ (z : ℝ) := by
          push_cast; rw [ha] at hcon; linarith
        exact_mod_cast h1
      exact this
    · have h1 : (z : ℝ) ≤ (((1 + s.η / 8) * blankZ s : ℚ) : ℝ) := by
        push_cast; rw [ha] at hcon; linarith
      exact_mod_cast h1
  refine (FDist.mass_mono _ hsub).trans (hcheb.trans ?_)
  -- `(exp(2h/J) - 1)/a² ≤ 1/8`
  have hJR : (0 : ℝ) < (s.J : ℝ) := by exact_mod_cast hJ
  have hJbig : 32 * (s.h : ℝ) ≤ a ^ 2 * (s.J : ℝ) := by
    have hceil : (32 * (s.h : ℚ) / s.accuracy ^ 2 : ℚ) ≤ (s.J : ℚ) := by
      unfold Estimator.Setup.J
      exact Nat.le_ceil _
    have hacc : (s.accuracy : ℝ) = a := by
      rw [ha]; unfold Estimator.Setup.accuracy; push_cast; ring
    have hacc0 : (0 : ℝ) < (s.accuracy : ℝ) := by rw [hacc]; exact ha0
    have h' : ((32 * (s.h : ℚ) / s.accuracy ^ 2 : ℚ) : ℝ) ≤ ((s.J : ℚ) : ℝ) :=
      Rat.cast_le.mpr hceil
    push_cast at h'
    rw [div_le_iff₀ (by positivity), hacc] at h'
    linarith
  have hx0 : 0 ≤ 4 * ((s.h : ℝ) / 2) / (s.J : ℝ) := by positivity
  have hx : 4 * ((s.h : ℝ) / 2) / (s.J : ℝ) ≤ a ^ 2 / 16 := by
    rw [div_le_iff₀ hJR]
    nlinarith
  have ha1 : a ^ 2 / 16 ≤ 1 / 2 := by
    have : (s.η : ℝ) < 1 := by exact_mod_cast hη1
    have : a < 1 := by rw [ha]; linarith
    nlinarith
  have hexp := hb_exp_sub_one_le hx0 (hx.trans ha1)
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-! ## The per-batch estimate -/

theorem hbatch_of_tv (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η)
    (hη1 : s.η < 1) (hnd : ¬ (s.zeroCase ∨ s.h * s.g.Q = 0))
    (htv : ∀ v ∈ s.remainder, ∀ j < s.k,
      (sampleD s v j).l1 (piD s hvalid hη0 v j) ≤ (s.ψ : ℝ)) :
    chance (fun v : Tape s.cap =>
      ¬ ((1 - s.η / 8) * blankZ s ≤ s.batchValue (List.ofFn v) ∧
          s.batchValue (List.ofFn v) ≤ (1 + s.η / 8) * blankZ s)) ≤ 1 / 4 := by
  set W : ℚ → Prop := fun z => (1 - s.η / 8) * blankZ s ≤ z ∧ z ≤ (1 + s.η / 8) * blankZ s
    with hW
  set vs := s.remainder.sort (· ≤ ·) with hvs
  set z₀ : ℚ := ∏ i ∈ s.remainder, ((s.g.L i).card + s.blankWeight : ℚ) with hz₀
  have hcap := cap_pos s hη0 hnd
  -- split the event
  have hsplit : ∀ v : Tape s.cap, ¬ W (s.batchValue (List.ofFn v)) →
      s.oneBatch.run (List.ofFn v) = none ∨
        ∃ a r, s.oneBatch.run (List.ofFn v) = some (a, r) ∧ ¬ W a := by
    intro v hv
    have htake : (List.ofFn v).take s.cap = List.ofFn v :=
      List.take_of_length_le (by simp)
    unfold Estimator.Setup.batchValue at hv
    rw [htake] at hv
    rcases hrun : s.oneBatch.run (List.ofFn v) with _ | ⟨a, r⟩
    · exact Or.inl rfl
    · rw [hrun] at hv
      exact Or.inr ⟨a, r, rfl, hv⟩
  have h1 : chance (fun v : Tape s.cap => ¬ W (s.batchValue (List.ofFn v)))
      ≤ chance (fun v : Tape s.cap => s.oneBatch.run (List.ofFn v) = none)
        + prN s.cap s.oneBatch (fun a => ¬ W a) :=
    (chance_mono hsplit).trans (chance_union_le _ _)
  have hexh := chance_exhaust_le s hcap
  -- the ideal batch
  have hdom : prN s.cap s.oneBatch (fun a => ¬ W a) ≤ (oneBatchD s).mass (fun a => ¬ W a) :=
    dom_oneBatch s s.cap _
  rw [oneBatchD_eq_batchD_hbY] at hdom
  have hhyb := batch_hybrid vs s.k s.J (sampleD s) (piD s hvalid hη0) (total_sampleD s)
    (total_piD s hvalid hη0) (hbY s) z₀ (fun a => ¬ W a)
  have hh1 : 1 ≤ s.h := by
    rcases Nat.eq_zero_or_pos s.h with h0 | h0
    · exact absurd (Or.inr (by rw [h0, zero_mul])) hnd
    · exact h0
  have hQ1 : 1 ≤ s.g.Q := by
    rcases Nat.eq_zero_or_pos s.g.Q with h0 | h0
    · exact absurd (Or.inr (by rw [h0, mul_zero])) hnd
    · exact h0
  have hexact := exact_batch_le s hvalid hη0 hη1 hh1
  -- the sampler term
  have hmem_vs : ∀ v ∈ vs, v ∈ s.remainder := fun v hv => (Finset.mem_sort _).mp hv
  have hsum : (vs.map fun v => ((List.range s.k).map fun j =>
      (sampleD s v j).l1 (piD s hvalid hη0 v j)).sum).sum ≤ (s.h : ℝ) * (s.k * (s.ψ : ℝ)) := by
    have hper : ∀ v ∈ vs, ((List.range s.k).map fun j =>
        (sampleD s v j).l1 (piD s hvalid hη0 v j)).sum ≤ s.k * (s.ψ : ℝ) := by
      intro v hv
      have := hb_list_sum_le_const (List.range s.k) _ (s.ψ : ℝ)
        (fun j hj => htv v (hmem_vs v hv) j (List.mem_range.mp hj))
      simpa using this
    have := hb_list_sum_le_const vs _ _ hper
    have hlen : (vs.length : ℝ) = s.h := by
      rw [hvs, Finset.length_sort]
      rfl
    rw [hlen] at this
    exact this
  have hJLψ : (s.J : ℝ) * ((s.h : ℝ) * (s.k * (s.ψ : ℝ))) = 1 / 24 := by
    have hJ : 0 < s.J := ex_one_le_J s hh1 hη0
    have hk : 0 < s.k := ex_one_le_k s hQ1 hη0
    have hh : 0 < s.h := hh1
    have hψ : (s.ψ : ℝ) = 1 / (24 * (s.L : ℝ) * (s.J : ℝ)) := by
      unfold Estimator.Setup.ψ; push_cast; ring
    have hL : (s.L : ℝ) = (s.h : ℝ) * (s.k : ℝ) := by
      unfold Estimator.Setup.L; push_cast; ring
    rw [hψ, hL]
    have hJR : (0 : ℝ) < (s.J : ℝ) := by exact_mod_cast hJ
    have hkR : (0 : ℝ) < (s.k : ℝ) := by exact_mod_cast hk
    have hhR : (0 : ℝ) < (s.h : ℝ) := by exact_mod_cast hh
    field_simp
  have hJ0 : (0 : ℝ) ≤ (s.J : ℝ) := Nat.cast_nonneg _
  have h2 : (s.J : ℝ) * (vs.map fun v => ((List.range s.k).map fun j =>
      (sampleD s v j).l1 (piD s hvalid hη0 v j)).sum).sum ≤ 1 / 24 := by
    rw [← hJLψ]
    exact mul_le_mul_of_nonneg_left hsum hJ0
  show chance (fun v : Tape s.cap => ¬ W (s.batchValue (List.ofFn v))) ≤ 1 / 4
  linarith

end Forest.Est
