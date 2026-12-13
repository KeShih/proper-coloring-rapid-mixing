import Potts.Hardness.Ports.AsymQuenchedAux2
import Potts.Hardness.Ports.AsymConc

/-! # Quenched phase concentration, part 3: two replicas over all configurations

* `exists_gap`: compactness of the allowed face, `twoReplica_Phi_le` and
  `twoReplica_Phi_eq_max_iff` give `Φ_{K⊗K} ≤ 2M - γ` on allowed tables at distance `≥ ε`
  from the products `Q_s ⊗ Q_t` (PORTS §2, "compactness on the allowed face").
* `tilt2_lower`: Cauchy–Schwarz over the `(nΔ)!` configurations and `firstMoment_simple`
  give `tilt2 all ≥ (nΔ)! e^{2n(M - η)}` (PORTS §2, displayed inequality).
* `bad2_eq`: the two-replica far mass `bad2` is the `K ⊗ K` sum of `sum_le_general` with
  colours `Fin q × Fin q`.
* `bad2_ratio_tendsto`: `Σ_σ bad2 σ ε' / tilt2 all → 0` for every `ε' > 0`, over **all**
  configurations (multigraphs included): this is the "concentration for `m = 0`" of PORTS §5.
-/

open Finset Filter Topology Real
open scoped Classical

namespace Potts.Hardness.Ports.AsymQuenched

open Potts.Hardness Potts.Hardness.Ports

noncomputable section

variable {n Δ q d : ℕ} {B : ℝ}

/-! ### The gap away from the products -/

theorem continuous_Phi {ι κ : Type*} [Fintype ι] [Fintype κ] (T : ι → κ → ℝ) (d : ℕ) :
    Continuous fun Q : ι → κ → ℝ => Phi T Q d := by
  have hQ : ∀ i j, Continuous fun Q : ι → κ → ℝ => Q i j := fun i j =>
    (continuous_apply j).comp (continuous_apply i)
  have hrow : Continuous fun Q : ι → κ → ℝ => ent (rowM Q) :=
    continuous_finsetSum _ fun i _ => Real.continuous_negMulLog.comp
      (continuous_finsetSum _ fun j _ => hQ i j)
  have hcol : Continuous fun Q : ι → κ → ℝ => ent (colM Q) :=
    continuous_finsetSum _ fun j _ => Real.continuous_negMulLog.comp
      (continuous_finsetSum _ fun i _ => hQ i j)
  have hent2 : Continuous fun Q : ι → κ → ℝ => ent2 Q :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      Real.continuous_negMulLog.comp (hQ i j)
  have hlin : Continuous fun Q : ι → κ → ℝ => ∑ i, ∑ j, Q i j * log (T i j) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (hQ i j).mul continuous_const
  exact (continuous_const.mul (hrow.add hcol)).add (continuous_const.mul (hent2.add hlin))

/-- **The gap** (01 line 85, PORTS §2): allowed two-replica tables at distance at least `ε`
from the products `Q_s ⊗ Q_t` have `Φ_{K⊗K} ≤ 2M - γ`. -/
theorem exists_gap (h : ParamRange q d B) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ > 0, ∀ Q, Allowed (tensor (Kt q B) (Kt q B)) Q →
      ε ≤ Metric.infDist Q (prodTables q d B) →
        Phi (tensor (Kt q B) (Kt q B)) Q d ≤ 2 * Mexp q d B - γ := by
  set T := tensor (Kt q B) (Kt q B) with hT_def
  set S : Set (Fin q × Fin q → Fin q × Fin q → ℝ) :=
    {Q | (∀ i j, 0 ≤ Q i j) ∧ ∑ i, ∑ j, Q i j = 1 ∧ (∀ i j, T i j ≤ 0 → Q i j ≤ 0) ∧
      ε ≤ Metric.infDist Q (prodTables q d B)} with hS
  have hallowed : ∀ Q ∈ S, Allowed T Q := fun Q hQ =>
    { nonneg := hQ.1
      sum_one := hQ.2.1
      supp := fun i j hij => by
        by_contra hneg
        exact absurd (hQ.2.2.1 i j (not_lt.1 hneg)) (not_le.2 hij) }
  have hmem : ∀ Q, Allowed T Q → ε ≤ Metric.infDist Q (prodTables q d B) → Q ∈ S :=
    fun Q hQ hd => ⟨hQ.nonneg, hQ.sum_one, fun i j hij => by
      by_contra hneg
      exact absurd (hQ.supp i j (not_le.1 hneg)) (not_lt.2 hij), hd⟩
  have hbox : S ⊆ Set.pi Set.univ (fun _ => Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1)) := by
    intro Q hQ i _ j _
    refine ⟨hQ.1 i j, ?_⟩
    calc Q i j ≤ ∑ j', Q i j' :=
          single_le_sum (f := fun j' => Q i j') (fun j' _ => hQ.1 i j') (mem_univ j)
      _ ≤ ∑ i', ∑ j', Q i' j' :=
          single_le_sum (f := fun i' => ∑ j', Q i' j')
            (fun i' _ => sum_nonneg fun j' _ => hQ.1 i' j') (mem_univ i)
      _ = 1 := hQ.2.1
  have hQc : ∀ i j, Continuous fun Q : Fin q × Fin q → Fin q × Fin q → ℝ => Q i j :=
    fun i j => (continuous_apply j).comp (continuous_apply i)
  have hclosed : IsClosed S := by
    refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
    · have heq : {Q : Fin q × Fin q → Fin q × Fin q → ℝ | ∀ i j, 0 ≤ Q i j} =
          ⋂ i, ⋂ j, {Q : Fin q × Fin q → Fin q × Fin q → ℝ | 0 ≤ Q i j} := by
        ext Q; simp
      show IsClosed {Q : Fin q × Fin q → Fin q × Fin q → ℝ | ∀ i j, 0 ≤ Q i j}
      rw [heq]
      exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le continuous_const (hQc i j)
    · exact isClosed_eq (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        hQc i j) continuous_const
    · have heq : {Q : Fin q × Fin q → Fin q × Fin q → ℝ | ∀ i j, T i j ≤ 0 → Q i j ≤ 0} =
          ⋂ i, ⋂ j, ⋂ (_ : T i j ≤ 0),
            {Q : Fin q × Fin q → Fin q × Fin q → ℝ | Q i j ≤ 0} := by
        ext Q; simp
      show IsClosed {Q : Fin q × Fin q → Fin q × Fin q → ℝ | ∀ i j, T i j ≤ 0 → Q i j ≤ 0}
      rw [heq]
      exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_le (hQc i j) continuous_const
    · exact isClosed_le continuous_const (Metric.continuous_infDist_pt _)
  have hcompact : IsCompact S :=
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset
      hclosed hbox
  rcases S.eq_empty_or_nonempty with hempty | hne
  · refine ⟨1, one_pos, fun Q hQ hd => ?_⟩
    have := hmem Q hQ hd
    rw [hempty] at this
    exact absurd this (Set.notMem_empty Q)
  obtain ⟨Q₀, hQ₀, hmax⟩ := hcompact.exists_isMaxOn hne (continuous_Phi T d).continuousOn
  have hle : Phi T Q₀ d ≤ 2 * Mexp q d B :=
    twoReplica_Phi_le h.hB0 h.hq2 h.hd1 (hallowed Q₀ hQ₀)
  have hlt : Phi T Q₀ d < 2 * Mexp q d B := by
    refine lt_of_le_of_ne hle fun heq => ?_
    obtain ⟨α₁, β₁, α₂, β₂, h₁, h₂, hQ⟩ :=
      (twoReplica_Phi_eq_max_iff h.hq h.hB0 h.hd1 (hallowed Q₀ hQ₀)).1 heq
    have hprod : Q₀ ∈ prodTables q d B := ⟨_, ⟨α₁, β₁, h₁, rfl⟩, _, ⟨α₂, β₂, h₂, rfl⟩, hQ⟩
    have h0 := hQ₀.2.2.2
    rw [Metric.infDist_zero_of_mem hprod] at h0
    linarith
  refine ⟨2 * Mexp q d B - Phi T Q₀ d, by linarith, fun Q hQ hd => ?_⟩
  have := isMaxOn_iff.1 hmax Q (hmem Q hQ hd)
  linarith

/-! ### Lower bound on the regular tilt -/

theorem cfgWeight_nonneg (hB : 0 ≤ B) (σ : Cfg n Δ) (x y : Fin n → Fin q) :
    0 ≤ cfgWeight B σ x y :=
  prod_nonneg fun _ _ => K_nonneg hB _ _

theorem cfgZ_nonneg (hB : 0 ≤ B) (σ : Cfg n Δ) : 0 ≤ cfgZ q B σ :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => cfgWeight_nonneg hB σ _ _

theorem tilt2_nonneg (P : Cfg n Δ → Prop) : 0 ≤ tilt2 q B P :=
  sum_nonneg fun σ _ => by split_ifs <;> positivity

theorem card_cfg (n Δ : ℕ) : Fintype.card (Cfg n Δ) = (n * Δ).factorial := by
  rw [Fintype.card_perm, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- **`E[Z²] ≥ (E Z)²`** with `firstMoment_simple`: `tilt2 all ≥ (nΔ)! e^{2n(M - η)}`. -/
theorem tilt2_lower (h : ParamRange q d B) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ((n * (d + 1)).factorial : ℝ) * exp (n * (2 * Mexp q d B - 2 * η)) ≤
      tilt2 q B (fun _ : Cfg n (d + 1) => True) := by
  filter_upwards [firstMoment_simple h η hη] with n hn
  have hB := h.hB0
  set F : ℝ := ((n * (d + 1)).factorial : ℝ) with hF
  have hF0 : 0 < F := by positivity
  set A := ∑ σ : Cfg n (d + 1), cfgZ q B σ with hA_def
  have hA : F * exp (n * (Mexp q d B - η)) ≤ A := by
    refine hn.trans (sum_le_sum fun σ _ => ?_)
    split_ifs
    · exact le_rfl
    · exact cfgZ_nonneg hB σ
  have hT2 : tilt2 q B (fun _ : Cfg n (d + 1) => True) = ∑ σ : Cfg n (d + 1), cfgZ q B σ ^ 2 := by
    unfold tilt2
    simp only [if_true]
  have hCS : A ^ 2 ≤ F * tilt2 q B (fun _ : Cfg n (d + 1) => True) := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Cfg n (d + 1))))
      (f := fun σ => cfgZ q B σ)
    rw [card_univ, card_cfg] at h1
    rw [hT2]
    exact h1
  have h0 : 0 ≤ F * exp (n * (Mexp q d B - η)) := by positivity
  have h2 : (F * exp (n * (Mexp q d B - η))) ^ 2 ≤ F * tilt2 q B (fun _ : Cfg n (d + 1) => True) :=
    (pow_le_pow_left₀ h0 hA 2).trans hCS
  have h3 : exp (n * (Mexp q d B - η)) ^ 2 = exp (n * (2 * Mexp q d B - 2 * η)) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [mul_pow, h3, sq, mul_assoc] at h2
  exact le_of_mul_le_mul_left h2 hF0

/-! ### Two replicas as one colouring with colours `Fin q × Fin q` -/

/-- Joint far mass of two replicas on `σ` (inner sum of `twoReplica_concentration`). -/
def bad2 (q d : ℕ) (B : ℝ) (σ : Cfg n Δ) (ε : ℝ) : ℝ :=
  ∑ x₁ : Fin n → Fin q, ∑ y₁ : Fin n → Fin q, ∑ x₂ : Fin n → Fin q, ∑ y₂ : Fin n → Fin q,
    (if ε ≤ Metric.infDist (edgeTable σ (pairSpin x₁ x₂) (pairSpin y₁ y₂)) (prodTables q d B)
      then cfgWeight B σ x₁ y₁ * cfgWeight B σ x₂ y₂ else 0)

theorem bad2_nonneg (hB : 0 ≤ B) (σ : Cfg n Δ) (ε : ℝ) : 0 ≤ bad2 q d B σ ε := by
  unfold bad2
  refine sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => ?_
  split_ifs
  · exact mul_nonneg (cfgWeight_nonneg hB σ _ _) (cfgWeight_nonneg hB σ _ _)
  · exact le_rfl

theorem sum_pairSpin {M : Type*} [AddCommMonoid M] (G : (Fin n → Fin q × Fin q) → M) :
    ∑ a : Fin n → Fin q, ∑ b : Fin n → Fin q, G (pairSpin a b) = ∑ X, G X := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Fin q)
    (fun _ => Fin q)).symm _ _ (fun _ => rfl)

theorem sum_pair_reindex {M : Type*} [AddCommMonoid M]
    (F : (Fin n → Fin q × Fin q) → (Fin n → Fin q × Fin q) → M) :
    ∑ x₁ : Fin n → Fin q, ∑ y₁ : Fin n → Fin q, ∑ x₂ : Fin n → Fin q, ∑ y₂ : Fin n → Fin q,
      F (pairSpin x₁ x₂) (pairSpin y₁ y₂) = ∑ X, ∑ Y, F X Y := by
  calc ∑ x₁ : Fin n → Fin q, ∑ y₁ : Fin n → Fin q, ∑ x₂ : Fin n → Fin q,
        ∑ y₂ : Fin n → Fin q, F (pairSpin x₁ x₂) (pairSpin y₁ y₂)
      = ∑ x₁ : Fin n → Fin q, ∑ x₂ : Fin n → Fin q, ∑ y₁ : Fin n → Fin q,
        ∑ y₂ : Fin n → Fin q, F (pairSpin x₁ x₂) (pairSpin y₁ y₂) :=
        sum_congr rfl fun x₁ _ => sum_comm
    _ = ∑ x₁ : Fin n → Fin q, ∑ x₂ : Fin n → Fin q, ∑ Y, F (pairSpin x₁ x₂) Y :=
        sum_congr rfl fun x₁ _ => sum_congr rfl fun x₂ _ => sum_pairSpin _
    _ = ∑ X, ∑ Y, F X Y := sum_pairSpin (fun X => ∑ Y, F X Y)

theorem bad2_eq (σ : Cfg n Δ) (ε : ℝ) :
    bad2 q d B σ ε = ∑ X : Fin n → Fin q × Fin q, ∑ Y : Fin n → Fin q × Fin q,
      (if ε ≤ Metric.infDist (edgeTable σ X Y) (prodTables q d B)
        then ∏ s, tensor (Kt q B) (Kt q B) (X s.1) (Y (σ s).1) else 0) := by
  rw [← sum_pair_reindex (fun X Y => if ε ≤ Metric.infDist (edgeTable σ X Y) (prodTables q d B)
    then ∏ s, tensor (Kt q B) (Kt q B) (X s.1) (Y (σ s).1) else 0)]
  unfold bad2
  refine sum_congr rfl fun x₁ _ => sum_congr rfl fun y₁ _ => sum_congr rfl fun x₂ _ =>
    sum_congr rfl fun y₂ _ => ?_
  congr 1
  rw [cfgWeight, cfgWeight, ← prod_mul_distrib]
  rfl

/-! ### Polynomial times exponential decay -/

theorem tendsto_poly_exp {c : ℝ} (hc : 0 < c) (K : ℕ) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ K * exp (-(n : ℝ) * c)) atTop (𝓝 0) := by
  have hg : Tendsto (fun n : ℕ => c * ((n : ℝ) + 1)) atTop atTop :=
    Tendsto.const_mul_atTop hc (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h1 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero K).comp hg).const_mul
    (exp c / c ^ K)
  rw [mul_zero] at h1
  refine h1.congr fun n => ?_
  simp only [Function.comp_apply]
  have hcK : c ^ K ≠ 0 := pow_ne_zero _ hc.ne'
  have he : exp c * exp (-(c * ((n : ℝ) + 1))) = exp (-(n : ℝ) * c) := by
    rw [← exp_add]; congr 1; ring
  rw [mul_pow, ← he]
  field_simp

/-- The polynomial factor of `sum_le_general` with `r = |κ|` colours. -/
def polyFactor (d r n : ℕ) : ℝ :=
  (((n * (d + 1) : ℕ) : ℝ) + 1) ^ (r * r) * (exp 1 * (((n * (d + 1) : ℕ) : ℝ) + 1)) ^ r *
    (((n : ℝ) + 1) ^ r * ((n : ℝ) + 1) ^ r)

theorem polyFactor_nonneg (d r n : ℕ) : 0 ≤ polyFactor d r n := by
  unfold polyFactor; positivity

theorem polyFactor_le (d r n : ℕ) :
    polyFactor d r n ≤ (((d : ℝ) + 1) ^ (r * r) * (exp 1 * ((d : ℝ) + 1)) ^ r) *
      ((n : ℝ) + 1) ^ (r * r + r + r + r) := by
  have hm1 : (((n * (d + 1) : ℕ) : ℝ) + 1) ≤ ((d : ℝ) + 1) * ((n : ℝ) + 1) := by
    push_cast
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    nlinarith
  calc polyFactor d r n ≤ (((d : ℝ) + 1) * ((n : ℝ) + 1)) ^ (r * r) *
        (exp 1 * (((d : ℝ) + 1) * ((n : ℝ) + 1))) ^ r *
          (((n : ℝ) + 1) ^ r * ((n : ℝ) + 1) ^ r) := by
        unfold polyFactor
        gcongr
    _ = _ := by simp only [mul_pow]; ring

theorem tendsto_polyFactor_exp (d r : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => polyFactor d r n * exp (-(n : ℝ) * c)) atTop (𝓝 0) := by
  have h1 := (tendsto_poly_exp hc (r * r + r + r + r)).const_mul
    (((d : ℝ) + 1) ^ (r * r) * (exp 1 * ((d : ℝ) + 1)) ^ r)
  rw [mul_zero] at h1
  refine squeeze_zero (fun n => mul_nonneg (polyFactor_nonneg d r n) (exp_pos _).le)
    (fun n => ?_) h1
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (polyFactor_le d r n) (exp_pos _).le

/-! ### Concentration of two replicas over all configurations -/

/-- **Two-replica concentration over all configurations** under the regular tilt (01 (3),
PORTS §§2–3, 5): for every `ε' > 0` the far two-replica mass is `o(tilt2 all)`. -/
theorem bad2_ratio_tendsto (h : ParamRange q d B) (ε' : ℝ) (hε' : 0 < ε') :
    Tendsto (fun n : ℕ => (∑ σ : Cfg n (d + 1), bad2 q d B σ ε') /
      tilt2 q B (fun _ : Cfg n (d + 1) => True)) atTop (𝓝 0) := by
  obtain ⟨γ, hγ, hgap⟩ := exists_gap h hε'
  have hB := h.hB0
  have hT : ∀ i j, 0 ≤ tensor (Kt q B) (Kt q B) i j := fun i j =>
    mul_nonneg (Kt_nonneg hB _ _) (Kt_nonneg hB _ _)
  set r := Fintype.card (Fin q × Fin q) with hr
  have hup : ∀ n : ℕ, 0 < n → ∑ σ : Cfg n (d + 1), bad2 q d B σ ε' ≤
      polyFactor d r n * exp (-(n : ℝ) * (γ / 2)) *
        (((n * (d + 1)).factorial : ℝ) * exp (n * (2 * Mexp q d B - 2 * (γ / 4)))) := by
    intro n hn
    rw [sum_congr rfl fun σ _ => bad2_eq σ ε']
    refine (sum_le_general hT hn (fun Q => ε' ≤ Metric.infDist Q (prodTables q d B))
      (fun Q hQ hP => hgap Q hQ hP)).trans (le_of_eq ?_)
    have hexp : exp (n * (2 * Mexp q d B - γ)) =
        exp (-(n : ℝ) * (γ / 2)) * exp (n * (2 * Mexp q d B - 2 * (γ / 4))) := by
      rw [← exp_add]; congr 1; ring
    rw [hexp, polyFactor]
    ring
  refine squeeze_zero' (Eventually.of_forall fun n =>
    div_nonneg (sum_nonneg fun σ _ => bad2_nonneg hB σ _) (tilt2_nonneg _)) ?_
    (tendsto_polyFactor_exp d r (half_pos hγ))
  filter_upwards [tilt2_lower h (η := γ / 4) (by positivity), eventually_gt_atTop 0]
    with n hn hn0
  have hden : 0 < ((n * (d + 1)).factorial : ℝ) * exp (n * (2 * Mexp q d B - 2 * (γ / 4))) := by
    positivity
  rw [div_le_iff₀ (hden.trans_le hn)]
  calc ∑ σ : Cfg n (d + 1), bad2 q d B σ ε'
      ≤ polyFactor d r n * exp (-(n : ℝ) * (γ / 2)) *
        (((n * (d + 1)).factorial : ℝ) * exp (n * (2 * Mexp q d B - 2 * (γ / 4)))) := hup n hn0
    _ ≤ polyFactor d r n * exp (-(n : ℝ) * (γ / 2)) *
        tilt2 q B (fun _ : Cfg n (d + 1) => True) := by
        have := polyFactor_nonneg d r n
        gcongr

/-! ### Projection to one replica and Markov's inequality -/

theorem card_pair_proj (σ : Cfg n Δ) (x₁ x₂ y₁ y₂ : Fin n → Fin q) (a b : Fin q) :
    ∑ a' : Fin q, ∑ b' : Fin q,
      #{s : Fin n × Fin Δ | pairSpin x₁ x₂ s.1 = (a, a') ∧ pairSpin y₁ y₂ (σ s).1 = (b, b')} =
      #{s : Fin n × Fin Δ | x₁ s.1 = a ∧ y₁ (σ s).1 = b} := by
  rw [card_eq_sum_card_fiberwise (f := fun s : Fin n × Fin Δ => (x₂ s.1, y₂ (σ s).1))
    (t := (univ : Finset (Fin q × Fin q))) (fun _ _ => mem_coe.2 (mem_univ _)),
    Fintype.sum_prod_type]
  refine sum_congr rfl fun a' _ => sum_congr rfl fun b' _ => ?_
  rw [filter_filter]
  refine congrArg card (filter_congr fun s _ => ?_)
  simp only [pairSpin, Prod.mk.injEq]
  tauto

/-- Projection of a joint edge table to the first replica. -/
def proj (P : Fin q × Fin q → Fin q × Fin q → ℝ) : Fin q → Fin q → ℝ :=
  fun a b => ∑ a' : Fin q, ∑ b' : Fin q, P (a, a') (b, b')

theorem proj_edgeTable (σ : Cfg n Δ) (x₁ x₂ y₁ y₂ : Fin n → Fin q) :
    proj (edgeTable σ (pairSpin x₁ x₂) (pairSpin y₁ y₂)) = edgeTable σ x₁ y₁ := by
  funext a b
  unfold proj edgeTable
  simp_rw [← sum_div]
  congr 1
  have hc := congrArg (Nat.cast (R := ℝ)) (card_pair_proj σ x₁ x₂ y₁ y₂ a b)
  push_cast at hc
  convert hc using 3 <;> first | rfl | (simp only [Finset.filter_congr_decidable]) | congr!

theorem dist_proj_le (P P' : Fin q × Fin q → Fin q × Fin q → ℝ) :
    dist (proj P) (proj P') ≤ (q : ℝ) ^ 2 * dist P P' := by
  have hD : 0 ≤ (q : ℝ) ^ 2 * dist P P' := by positivity
  refine (dist_pi_le_iff hD).2 fun a => (dist_pi_le_iff hD).2 fun b => ?_
  rw [Real.dist_eq]
  unfold proj
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ a' b' : Fin q, |P (a, a') (b, b') - P' (a, a') (b, b')| ≤ dist P P' :=
    fun a' b' => by
      rw [← Real.dist_eq]
      exact (dist_le_pi_dist (P (a, a')) (P' (a, a')) (b, b')).trans
        (dist_le_pi_dist P P' (a, a'))
  calc ∑ a', |∑ b', P (a, a') (b, b') - ∑ b', P' (a, a') (b, b')|
      ≤ ∑ a' : Fin q, ∑ b' : Fin q, dist P P' := by
        refine sum_le_sum fun a' _ => ?_
        rw [← sum_sub_distrib]
        exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b' _ => hterm a' b')
    _ = (q : ℝ) ^ 2 * dist P P' := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem sum_phaseTable (h : ParamRange q d B) {Q : Fin q → Fin q → ℝ}
    (hQ : Q ∈ phaseTables q d B) : ∑ a, ∑ b, Q a b = 1 := by
  obtain ⟨α, β, hαβ, rfl⟩ := hQ
  exact (hαβ.allowed_table (Kt_nonneg h.hB0) (normT_Kt_pos h.hq2 h.hd1)).sum_one

theorem proj_prod (h : ParamRange q d B) {R : Fin q × Fin q → Fin q × Fin q → ℝ}
    (hR : R ∈ prodTables q d B) : ∃ Q ∈ phaseTables q d B, proj R = Q := by
  obtain ⟨Q₁, hQ₁, Q₂, hQ₂, rfl⟩ := hR
  refine ⟨Q₁, hQ₁, funext fun a => funext fun b => ?_⟩
  unfold proj
  simp_rw [← mul_sum]
  rw [sum_phaseTable h hQ₂, mul_one]

theorem prodTables_nonempty (h : ParamRange q d B) : (prodTables q d B).Nonempty := by
  obtain ⟨z, hz⟩ := phaseSet_nonempty h
  set Q := table (Kt q B) d (normT (Kt q B) d) z.1 z.2
  have hQ : Q ∈ phaseTables q d B := ⟨z.1, z.2, hz, rfl⟩
  exact ⟨_, Q, hQ, Q, hQ, rfl⟩

/-- A far single-replica table forces a far joint table (constant `q²`). -/
theorem far_joint (h : ParamRange q d B) {ε : ℝ} (σ : Cfg n Δ) (x₁ x₂ y₁ y₂ : Fin n → Fin q)
    (hfar : ε ≤ Metric.infDist (edgeTable σ x₁ y₁) (phaseTables q d B)) :
    ε / (q : ℝ) ^ 2 ≤
      Metric.infDist (edgeTable σ (pairSpin x₁ x₂) (pairSpin y₁ y₂)) (prodTables q d B) := by
  have hq : (0 : ℝ) < (q : ℝ) ^ 2 := by have := h.hq; positivity
  refine (Metric.le_infDist (prodTables_nonempty h)).2 fun R hR => ?_
  obtain ⟨Q, hQ, hRQ⟩ := proj_prod h hR
  rw [div_le_iff₀ hq]
  calc ε ≤ Metric.infDist (edgeTable σ x₁ y₁) (phaseTables q d B) := hfar
    _ ≤ dist (edgeTable σ x₁ y₁) Q := Metric.infDist_le_dist_of_mem hQ
    _ = dist (proj (edgeTable σ (pairSpin x₁ x₂) (pairSpin y₁ y₂))) (proj R) := by
        rw [proj_edgeTable, hRQ]
    _ ≤ (q : ℝ) ^ 2 * dist (edgeTable σ (pairSpin x₁ x₂) (pairSpin y₁ y₂)) R :=
        dist_proj_le _ _
    _ = _ := mul_comm _ _

/-- **Markov on one configuration**: `1{ε < gibbsFar} Z² ≤ ε⁻¹ · bad2(ε/q²)`. -/
theorem markov_one (h : ParamRange q d B) {ε : ℝ} (hε : 0 < ε) (σ : Cfg n Δ) :
    (if ε < gibbsFar q d B σ ε then cfgZ q B σ ^ 2 else 0) ≤
      (1 / ε) * bad2 q d B σ (ε / (q : ℝ) ^ 2) := by
  have hB := h.hB0
  split_ifs with hc
  swap
  · exact mul_nonneg (by positivity) (bad2_nonneg hB σ _)
  set Z := cfgZ q B σ with hZ_def
  set F1 := ∑ x : Fin n → Fin q, ∑ y : Fin n → Fin q,
    if ε ≤ Metric.infDist (edgeTable σ x y) (phaseTables q d B) then cfgWeight B σ x y
    else 0 with hF1
  have hgf : gibbsFar q d B σ ε = F1 / Z := rfl
  have hZ0 : 0 ≤ Z := cfgZ_nonneg hB σ
  have hZpos : 0 < Z := by
    rcases hZ0.eq_or_lt with h0 | h0
    · exfalso; rw [hgf, ← h0, div_zero] at hc; linarith
    · exact h0
  have h1 : ε * Z < F1 := by rw [hgf, lt_div_iff₀ hZpos] at hc; exact hc
  have h2 : F1 * Z ≤ bad2 q d B σ (ε / (q : ℝ) ^ 2) := by
    rw [hF1, hZ_def]
    unfold cfgZ bad2
    simp_rw [sum_mul, mul_sum]
    refine sum_le_sum fun x₁ _ => sum_le_sum fun y₁ _ => sum_le_sum fun x₂ _ =>
      sum_le_sum fun y₂ _ => ?_
    by_cases hfar : ε ≤ Metric.infDist (edgeTable σ x₁ y₁) (phaseTables q d B)
    · rw [if_pos hfar, if_pos (far_joint h σ x₁ x₂ y₁ y₂ hfar)]
    · rw [if_neg hfar, zero_mul]
      split_ifs
      · exact mul_nonneg (cfgWeight_nonneg hB σ _ _) (cfgWeight_nonneg hB σ _ _)
      · exact le_rfl
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hε]
  nlinarith

/-- **Quenched phase concentration** (01 line 87, PORTS §5), the statement of
`quenched_phase_concentration`: Markov per configuration and `bad2_ratio_tendsto`. -/
theorem quenched_main (h : ParamRange q d B) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ =>
      (∑ σ : Cfg n (d + 1), if ε < gibbsFar q d B σ ε then cfgZ q B σ ^ 2 else 0) /
        tilt2 q B (fun _ : Cfg n (d + 1) => True)) atTop (𝓝 0) := by
  have hq : (0 : ℝ) < (q : ℝ) ^ 2 := by have := h.hq; positivity
  have hlim := (bad2_ratio_tendsto h (ε / (q : ℝ) ^ 2) (div_pos hε hq)).const_mul (1 / ε)
  rw [mul_zero] at hlim
  refine squeeze_zero (fun n => div_nonneg (sum_nonneg fun σ _ => by split_ifs <;> positivity)
    (tilt2_nonneg _)) (fun n => ?_) hlim
  rw [mul_div_assoc', mul_sum]
  exact div_le_div_of_nonneg_right (sum_le_sum fun σ _ => markov_one h hε σ) (tilt2_nonneg _)

end

end Potts.Hardness.Ports.AsymQuenched
