import Potts.Hardness.Ports.AsymConcAux3
import Potts.Hardness.Ports.AsymMoments

/-!
# Layer (ii), §2: two-replica concentration, assembly (01 line 85)

* `far_gap`: compactness of the allowed face and `twoReplica_Phi_eq_max_iff` give
  `γ > 0` with `Φ_{K⊗K}(Q) ≤ 2M - γ` for allowed `Q` at distance `≥ ε` from the products.
* `farNum_le`: the core type bound `typeSum_le` (with `T = K ⊗ K`, two replicas joined into
  one assignment with alphabet `[q]²`) bounds the far two-replica mass over **all**
  configurations by `(nΔ)! C n^k e^{n(2M - γ)}`.
* `tilt2_simple_lower`: Cauchy–Schwarz and `firstMoment_simple` give
  `tilt2 simple ≥ (nΔ)! e^{2n(M - η)}`.
* `twoReplica_concentration_simple` (the frozen statement of `AsymConc.lean`) and
  `twoReplica_concentration_regular` (the same with all configurations in the numerator and
  the regular tilt in the denominator, which is what `quenched_phase_concentration` needs).
-/

open Finset Filter Topology
open scoped Classical

namespace Potts.Hardness.Ports.AsymConc

noncomputable section

variable {n Δ q d : ℕ} {B : ℝ}

/-! ### The gap away from the product tables -/

theorem isClosed_allowed {ι κ : Type*} [Fintype ι] [Fintype κ] (T : ι → κ → ℝ) :
    IsClosed {Q : ι → κ → ℝ | Allowed T Q} := by
  have hset : {Q : ι → κ → ℝ | Allowed T Q} =
      {Q | ∀ i j, 0 ≤ Q i j} ∩ {Q | ∑ i, ∑ j, Q i j = 1} ∩
        ⋂ i, ⋂ j, {Q : ι → κ → ℝ | 0 < Q i j → 0 < T i j} := by
    ext Q
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun h => ⟨⟨h.nonneg, h.sum_one⟩, h.supp⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
  rw [hset]
  refine ((?_ : IsClosed _).inter ?_).inter
    (isClosed_iInter fun i => isClosed_iInter fun j => ?_)
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_le continuous_const ((continuous_apply j).comp (continuous_apply i))
  · exact isClosed_eq (by fun_prop) continuous_const
  · by_cases hT : 0 < T i j
    · simp [hT]
    · have : {Q : ι → κ → ℝ | 0 < Q i j → 0 < T i j} = {Q | Q i j ≤ 0} := by
        ext Q; simp [hT]
      rw [this]
      exact isClosed_le ((continuous_apply j).comp (continuous_apply i)) continuous_const

theorem continuous_Phi {ι κ : Type*} [Fintype ι] [Fintype κ] (T : ι → κ → ℝ) (d : ℕ) :
    Continuous fun Q : ι → κ → ℝ => Phi T Q d := by
  unfold Phi ent ent2 rowM colM
  fun_prop

theorem isCompact_allowed {ι κ : Type*} [Fintype ι] [Fintype κ] (T : ι → κ → ℝ) :
    IsCompact {Q : ι → κ → ℝ | Allowed T Q} := by
  refine (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
    (a := (0 : ℝ)) (b := 1)).of_isClosed_subset (isClosed_allowed T) ?_
  intro Q hQ
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_const]
  intro i j
  refine ⟨hQ.nonneg i j, ?_⟩
  calc Q i j ≤ ∑ j', Q i j' := Finset.single_le_sum (fun j' _ => hQ.nonneg i j') (mem_univ j)
    _ ≤ ∑ i', ∑ j', Q i' j' := Finset.single_le_sum
        (fun i' _ => Finset.sum_nonneg fun j' _ => hQ.nonneg i' j') (mem_univ i)
    _ = 1 := hQ.sum_one

/-- **The gap** `γ_ε > 0` (01 line 85): allowed two-replica tables at distance at least `ε`
from the products have `Φ_{K⊗K} ≤ 2M - γ`. -/
theorem far_gap (h : ParamRange q d B) (ε : ℝ) (hε : 0 < ε) :
    ∃ γ > 0, ∀ Q, Allowed (tensor (Kt q B) (Kt q B)) Q →
      ε ≤ Metric.infDist Q (prodTables q d B) →
      Phi (tensor (Kt q B) (Kt q B)) Q d ≤ 2 * Mexp q d B - γ := by
  set T := tensor (Kt q B) (Kt q B)
  set S := {Q | Allowed T Q} ∩ {Q | ε ≤ Metric.infDist Q (prodTables q d B)}
  have hS : IsCompact S := (isCompact_allowed T).inter_right
    (isClosed_le continuous_const (Metric.continuous_infDist_pt _))
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · refine ⟨1, one_pos, fun Q hQ hd => ?_⟩
    have : Q ∈ S := ⟨hQ, hd⟩
    rw [hSe] at this
    exact absurd this (Set.notMem_empty Q)
  obtain ⟨Q0, hQ0, hmax⟩ := hS.exists_isMaxOn hSne (continuous_Phi T d).continuousOn
  have hle := twoReplica_Phi_le h.hB0 h.hq2 h.hd1 hQ0.1
  have hne : Phi T Q0 d ≠ 2 * Mexp q d B := by
    intro heq
    obtain ⟨α₁, β₁, α₂, β₂, h₁, h₂, hQ⟩ :=
      (twoReplica_Phi_eq_max_iff h.hq h.hB0 h.hd1 hQ0.1).1 (by rw [heq]; rfl)
    have hmem : Q0 ∈ prodTables q d B := ⟨_, ⟨α₁, β₁, h₁, rfl⟩, _, ⟨α₂, β₂, h₂, rfl⟩, hQ⟩
    have h0 := Metric.infDist_zero_of_mem hmem
    have := hQ0.2
    simp only [Set.mem_ofPred_eq] at this
    linarith
  have hlt : Phi T Q0 d < 2 * Mexp q d B := lt_of_le_of_ne (by unfold Mexp; exact hle) hne
  refine ⟨2 * Mexp q d B - Phi T Q0 d, by linarith, fun Q hQ hd => ?_⟩
  have := hmax (show Q ∈ S from ⟨hQ, hd⟩)
  simp only [Set.mem_ofPred_eq] at this
  linarith

/-! ### The denominator: `tilt2 simple ≥ (nΔ)! e^{2n(M-η)}` (Cauchy–Schwarz) -/

theorem card_cfg (n d : ℕ) : Fintype.card (Cfg n (d + 1)) = (n * (d + 1)).factorial := by
  simp [Cfg, Fintype.card_perm, Fintype.card_prod, Fintype.card_fin]

theorem tilt2_simple_lower (h : ParamRange q d B) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ((n * (d + 1)).factorial : ℝ) *
        Real.exp (n * (2 * Mexp q d B - 2 * η)) ≤
      tilt2 q B (IsSimpleCfg (n := n) (Δ := d + 1)) := by
  filter_upwards [firstMoment_simple h η hη] with n hn
  set L : ℝ := ((n * (d + 1)).factorial : ℝ)
  have hL : 0 < L := by positivity
  set f : Cfg n (d + 1) → ℝ := fun σ => if IsSimpleCfg σ then cfgZ q B σ else 0
  have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Cfg n (d + 1)))) (f := f)
  have hcard : ((#(univ : Finset (Cfg n (d + 1))) : ℕ) : ℝ) = L := by
    rw [Finset.card_univ, card_cfg]
  have hsq : ∑ σ, f σ ^ 2 = tilt2 q B (IsSimpleCfg (n := n) (Δ := d + 1)) := by
    unfold tilt2
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases hs : IsSimpleCfg σ <;> simp [f, hs]
  rw [hcard, hsq] at hcs
  have hexp : Real.exp (n * (2 * Mexp q d B - 2 * η)) =
      Real.exp (n * (Mexp q d B - η)) ^ 2 := by
    rw [← Real.exp_nat_mul]; ring_nf
  have h1 : (L * Real.exp (n * (Mexp q d B - η))) ^ 2 ≤ (∑ σ, f σ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hn 2
  have h2 : L * (L * Real.exp (n * (2 * Mexp q d B - 2 * η))) ≤
      L * tilt2 q B (IsSimpleCfg (n := n) (Δ := d + 1)) := by
    rw [hexp]; nlinarith
  exact le_of_mul_le_mul_left h2 hL

/-! ### The numerator: the far two-replica mass over all configurations -/

theorem cfgWeight_nonneg (hB : 0 ≤ B) (σ : Cfg n Δ) (x y : Fin n → Fin q) :
    0 ≤ cfgWeight B σ x y :=
  Finset.prod_nonneg fun _ _ => K_nonneg hB _ _

theorem cfgWeight_mul (σ : Cfg n Δ) (x₁ y₁ x₂ y₂ : Fin n → Fin q) :
    cfgWeight B σ x₁ y₁ * cfgWeight B σ x₂ y₂ =
      ∏ s, tensor (Kt q B) (Kt q B) (pairSpin x₁ x₂ s.1) (pairSpin y₁ y₂ (σ s).1) := by
  unfold cfgWeight
  rw [← Finset.prod_mul_distrib]
  rfl

/-- The pair of replicas as one assignment with joint alphabet `[q]²`. -/
theorem num_reindex (σ : Cfg n Δ) (P : (Fin q × Fin q → Fin q × Fin q → ℝ) → Prop) :
    ∑ x₁ : Fin n → Fin q, ∑ y₁ : Fin n → Fin q, ∑ x₂ : Fin n → Fin q, ∑ y₂ : Fin n → Fin q,
      (if P (edgeTable σ (pairSpin x₁ x₂) (pairSpin y₁ y₂))
        then cfgWeight B σ x₁ y₁ * cfgWeight B σ x₂ y₂ else 0) =
    ∑ X : Fin n → Fin q × Fin q, ∑ Y : Fin n → Fin q × Fin q,
      (if P (edgeTable σ X Y) then ∏ s, tensor (Kt q B) (Kt q B) (X s.1) (Y (σ s).1)
        else 0) := by
  set e := (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Fin q) (fun _ => Fin q)).symm
  set F : (Fin n → Fin q × Fin q) → (Fin n → Fin q × Fin q) → ℝ := fun X Y =>
    if P (edgeTable σ X Y) then ∏ s, tensor (Kt q B) (Kt q B) (X s.1) (Y (σ s).1) else 0
  calc _ = ∑ x₁ : Fin n → Fin q, ∑ x₂ : Fin n → Fin q, ∑ y₁ : Fin n → Fin q,
        ∑ y₂ : Fin n → Fin q, F (pairSpin x₁ x₂) (pairSpin y₁ y₂) := by
          refine Finset.sum_congr rfl fun x₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x₂ _ => Finset.sum_congr rfl fun y₁ _ =>
            Finset.sum_congr rfl fun y₂ _ => ?_
          simp only [F, cfgWeight_mul]
    _ = ∑ p : (Fin n → Fin q) × (Fin n → Fin q), ∑ p' : (Fin n → Fin q) × (Fin n → Fin q),
          F (e p) (e p') := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => ?_
          rw [Fintype.sum_prod_type]
          rfl
    _ = _ := Fintype.sum_equiv e _ _ fun p => Fintype.sum_equiv e _ _ fun p' => rfl

/-- The far two-replica mass over **all** configurations. -/
def farNum (q d : ℕ) (B ε : ℝ) (n : ℕ) : ℝ :=
  ∑ σ : Cfg n (d + 1),
    ∑ x₁ : Fin n → Fin q, ∑ y₁ : Fin n → Fin q, ∑ x₂ : Fin n → Fin q, ∑ y₂ : Fin n → Fin q,
      (if ε ≤ Metric.infDist (edgeTable σ (pairSpin x₁ x₂) (pairSpin y₁ y₂)) (prodTables q d B)
        then cfgWeight B σ x₁ y₁ * cfgWeight B σ x₂ y₂ else 0)

theorem farNum_le (h : ParamRange q d B) (ε : ℝ) (hε : 0 < ε) :
    ∃ γ > 0, ∃ C : ℝ, ∃ k : ℕ, ∀ n : ℕ, 0 < n →
      farNum q d B ε n ≤ ((n * (d + 1)).factorial : ℝ) * (C * (n : ℝ) ^ k) *
        Real.exp (n * (2 * Mexp q d B - γ)) := by
  obtain ⟨γ, hγ, hgap⟩ := far_gap h ε hε
  obtain ⟨C, k, hC⟩ := typeSum_le (tensor (Kt q B) (Kt q B))
    (fun i j => mul_nonneg (Kt_nonneg h.hB0 _ _) (Kt_nonneg h.hB0 _ _)) d
    (fun Q => ε ≤ Metric.infDist Q (prodTables q d B)) (2 * Mexp q d B - γ)
    (fun Q hQ hP => hgap Q hQ hP)
  refine ⟨γ, hγ, C, k, fun n hn => ?_⟩
  unfold farNum
  exact le_trans (le_of_eq (Finset.sum_congr rfl fun σ _ => num_reindex (B := B) σ
    (fun Q => ε ≤ Metric.infDist Q (prodTables q d B)))) (hC n hn)

theorem farNum_nonneg (hB : 0 ≤ B) (ε : ℝ) (n : ℕ) : 0 ≤ farNum q d B ε n := by
  unfold farNum
  refine Finset.sum_nonneg fun σ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_
  split_ifs
  · exact mul_nonneg (cfgWeight_nonneg hB _ _ _) (cfgWeight_nonneg hB _ _ _)
  · exact le_rfl

theorem tendsto_poly_exp (C : ℝ) (k : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => C * (n : ℝ) ^ k * Real.exp (-(a * n))) atTop (𝓝 0) := by
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop ha)
  have h2 := h1.const_mul (C / a ^ k)
  rw [mul_zero] at h2
  refine h2.congr fun n => ?_
  simp only [Function.comp_apply]
  rw [mul_pow]
  field_simp

/-- The ratio bound shared by both versions. -/
theorem ratio_le (h : ParamRange q d B) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∃ k : ℕ, ∃ a > 0, ∀ᶠ n : ℕ in atTop,
      0 < tilt2 q B (IsSimpleCfg (n := n) (Δ := d + 1)) ∧
      farNum q d B ε n / tilt2 q B (IsSimpleCfg (n := n) (Δ := d + 1)) ≤
        C * (n : ℝ) ^ k * Real.exp (-(a * n)) := by
  obtain ⟨γ, hγ, C, k, hC⟩ := farNum_le h ε hε
  refine ⟨C, k, γ / 2, by positivity, ?_⟩
  filter_upwards [tilt2_simple_lower h (γ / 4) (by positivity), eventually_gt_atTop 0]
    with n hden hn
  set L : ℝ := ((n * (d + 1)).factorial : ℝ)
  have hL : 0 < L := by positivity
  have hE := Real.exp_pos (n * (2 * Mexp q d B - 2 * (γ / 4)))
  have hpos : 0 < tilt2 q B (IsSimpleCfg (n := n) (Δ := d + 1)) :=
    lt_of_lt_of_le (mul_pos hL hE) hden
  refine ⟨hpos, ?_⟩
  rw [div_le_iff₀ hpos]
  have hsplit : Real.exp (n * (2 * Mexp q d B - γ)) =
      Real.exp (-(γ / 2 * n)) * Real.exp (n * (2 * Mexp q d B - 2 * (γ / 4))) := by
    rw [← Real.exp_add]; ring_nf
  have hnum := hC n hn
  rw [hsplit] at hnum
  have hpoly : 0 ≤ C * (n : ℝ) ^ k := by
    by_contra hneg
    push Not at hneg
    have := farNum_nonneg h.hB0 ε n (q := q) (d := d)
    have : L * (C * (n : ℝ) ^ k) * (Real.exp (-(γ / 2 * n)) *
        Real.exp (n * (2 * Mexp q d B - 2 * (γ / 4)))) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hL hneg) (by positivity)
    linarith
  calc farNum q d B ε n ≤ L * (C * (n : ℝ) ^ k) * (Real.exp (-(γ / 2 * n)) *
        Real.exp (n * (2 * Mexp q d B - 2 * (γ / 4)))) := hnum
    _ = C * (n : ℝ) ^ k * Real.exp (-(γ / 2 * n)) *
        (L * Real.exp (n * (2 * Mexp q d B - 2 * (γ / 4)))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hden (mul_nonneg hpoly (Real.exp_pos _).le)

/-! ### The two forms of the concentration statement -/

/-- **Two-replica concentration** under the simple `Z²`-tilt (the frozen statement of
`AsymConc.lean`). -/
theorem twoReplica_concentration_simple (h : ParamRange q d B) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ =>
      (∑ σ : Cfg n (d + 1), if IsSimpleCfg σ then
        ∑ x₁ : Fin n → Fin q, ∑ y₁ : Fin n → Fin q, ∑ x₂ : Fin n → Fin q,
          ∑ y₂ : Fin n → Fin q,
          (if ε ≤ Metric.infDist (edgeTable σ (pairSpin x₁ x₂) (pairSpin y₁ y₂))
              (prodTables q d B)
            then cfgWeight B σ x₁ y₁ * cfgWeight B σ x₂ y₂ else 0)
        else 0) / tilt2 q B (IsSimpleCfg (n := n) (Δ := d + 1))) atTop (𝓝 0) := by
  obtain ⟨C, k, a, ha, hev⟩ := ratio_le h ε hε
  refine squeeze_zero' ?_ ?_ (tendsto_poly_exp C k ha)
  · refine Eventually.of_forall fun n => div_nonneg ?_ ?_
    · refine Finset.sum_nonneg fun σ _ => ?_
      split_ifs
      · refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_
        split_ifs
        · exact mul_nonneg (cfgWeight_nonneg h.hB0 _ _ _) (cfgWeight_nonneg h.hB0 _ _ _)
        · exact le_rfl
      · exact le_rfl
    · unfold tilt2
      exact Finset.sum_nonneg fun σ _ => by split_ifs <;> positivity
  · filter_upwards [hev] with n ⟨hpos, hle⟩
    refine le_trans (div_le_div_of_nonneg_right ?_ hpos.le) hle
    unfold farNum
    refine Finset.sum_le_sum fun σ _ => ?_
    split_ifs
    · exact le_rfl
    · refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_
      split_ifs
      · exact mul_nonneg (cfgWeight_nonneg h.hB0 _ _ _) (cfgWeight_nonneg h.hB0 _ _ _)
      · exact le_rfl

/-- **Two-replica concentration under the regular tilt**: all configurations in the
numerator, `tilt2 (fun _ => True)` in the denominator. This is the form needed by
`quenched_phase_concentration` (projection to one replica, then Markov). -/
theorem twoReplica_concentration_regular (h : ParamRange q d B) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ =>
      (∑ σ : Cfg n (d + 1),
        ∑ x₁ : Fin n → Fin q, ∑ y₁ : Fin n → Fin q, ∑ x₂ : Fin n → Fin q,
          ∑ y₂ : Fin n → Fin q,
          (if ε ≤ Metric.infDist (edgeTable σ (pairSpin x₁ x₂) (pairSpin y₁ y₂))
              (prodTables q d B)
            then cfgWeight B σ x₁ y₁ * cfgWeight B σ x₂ y₂ else 0)) /
        tilt2 q B (fun _ : Cfg n (d + 1) => True)) atTop (𝓝 0) := by
  obtain ⟨C, k, a, ha, hev⟩ := ratio_le h ε hε
  refine squeeze_zero' (Eventually.of_forall fun n => div_nonneg (farNum_nonneg h.hB0 ε n) ?_)
    ?_ (tendsto_poly_exp C k ha)
  · unfold tilt2; exact Finset.sum_nonneg fun σ _ => by positivity
  · filter_upwards [hev] with n ⟨hpos, hle⟩
    refine le_trans (div_le_div_of_nonneg_left (farNum_nonneg h.hB0 ε n) hpos ?_) hle
    unfold tilt2
    refine Finset.sum_le_sum fun σ _ => ?_
    by_cases hs : IsSimpleCfg σ
    · simp [hs]
    · simp only [hs, if_false, if_true]; positivity

end

end Potts.Hardness.Ports.AsymConc
