import Potts.Hardness.Ports.AsymSimpleAux8

/-! # Simplicity under the regular tilt, part 9: linear vertex classes under the regular tilt

Two-replica concentration under the regular `Z²` tilt, in the form needed for the switching
argument (PORTS §5): with probability at least `1/2` every joint vertex class of the pair of
assignments has at least `ξ n` vertices. Proof: the joint edge table is then far from the
dominant product tables `Q_s ⊗ Q_t` (their marginals are at least `μ² > 0`), far tables have
`Φ_{K⊗K} ≤ 2M - γ` (compactness, `twoReplica_Phi_eq_max_iff`), and the type bounds
`typeSum_le`/`typeSum_ge` compare their mass with the total.
-/

open Finset Filter Topology
open scoped Classical

namespace Potts.Hardness.Ports.AsymSimple

open Potts.Hardness Potts.Hardness.Ports

noncomputable section

variable {n Δ q d : ℕ} {B : ℝ}

/-! ### The gap away from the product tables -/

theorem isClosed_allowed' {ι κ : Type*} [Fintype ι] [Fintype κ] (T : ι → κ → ℝ) :
    IsClosed {Q : ι → κ → ℝ | Allowed T Q} := by
  have hset : {Q : ι → κ → ℝ | Allowed T Q} =
      {Q | ∀ i j, 0 ≤ Q i j} ∩ {Q | ∑ i, ∑ j, Q i j = 1} ∩
        ⋂ i, ⋂ j, {Q : ι → κ → ℝ | 0 < Q i j → 0 < T i j} := by
    ext Q
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun h => ⟨⟨h.nonneg, h.sum_one⟩, h.supp⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
  rw [hset]
  refine ((?_ : IsClosed _).inter ?_).inter (isClosed_iInter fun i => isClosed_iInter fun j => ?_)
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

theorem isCompact_allowed' {ι κ : Type*} [Fintype ι] [Fintype κ] (T : ι → κ → ℝ) :
    IsCompact {Q : ι → κ → ℝ | Allowed T Q} := by
  refine (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
    (a := (0 : ℝ)) (b := 1)).of_isClosed_subset (isClosed_allowed' T) ?_
  intro Q hQ
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_const]
  intro i j
  refine ⟨hQ.nonneg i j, ?_⟩
  calc Q i j ≤ ∑ j', Q i j' := Finset.single_le_sum (fun j' _ => hQ.nonneg i j') (mem_univ j)
    _ ≤ ∑ i', ∑ j', Q i' j' := Finset.single_le_sum
        (fun i' _ => Finset.sum_nonneg fun j' _ => hQ.nonneg i' j') (mem_univ i)
    _ = 1 := hQ.sum_one

/-- **The gap** (01 line 85): allowed two-replica tables at distance at least `ε` from the
products have `Φ_{K⊗K} ≤ 2M - γ`. -/
theorem far_gap' (h : ParamRange q d B) (ε : ℝ) (hε : 0 < ε) :
    ∃ γ > 0, ∀ Q, Allowed (tensor (Kt q B) (Kt q B)) Q →
      ε ≤ Metric.infDist Q (prodTables q d B) →
      Phi (tensor (Kt q B) (Kt q B)) Q d ≤ 2 * Mexp q d B - γ := by
  set T := tensor (Kt q B) (Kt q B)
  set S := {Q | Allowed T Q} ∩ {Q | ε ≤ Metric.infDist Q (prodTables q d B)}
  have hS : IsCompact S := (isCompact_allowed' T).inter_right
    (isClosed_le continuous_const (Metric.continuous_infDist_pt _))
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · refine ⟨1, one_pos, fun Q hQ hd => ?_⟩
    have : Q ∈ S := ⟨hQ, hd⟩
    rw [hSe] at this
    exact absurd this (Set.notMem_empty Q)
  obtain ⟨Q0, hQ0, hmax⟩ := hS.exists_isMaxOn hSne (continuous_Phi' T d).continuousOn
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

/-- An allowed two-replica table attaining `2M`. -/
theorem exists_max_table (h : ParamRange q d B) :
    ∃ Q, Allowed (tensor (Kt q B) (Kt q B)) Q ∧
      Phi (tensor (Kt q B) (Kt q B)) Q d = 2 * Mexp q d B := by
  have : Nonempty (Fin q) := ⟨⟨0, by have := h.hq; omega⟩⟩
  obtain ⟨α, β, hαβ⟩ := exists_isMaxPair (Kt q B) d
  have hK := Kt_nonneg (q := q) h.hB0
  have hKK : ∀ i j, 0 ≤ tensor (Kt q B) (Kt q B) i j := fun i j => mul_nonneg (hK _ _) (hK _ _)
  have hc := normT_Kt_pos (B := B) h.hq2 h.hd1
  have hc2 := normT_tensor hK hK h.hd1 (d := d)
  have hc2pos : 0 < normT (tensor (Kt q B) (Kt q B)) d := by rw [hc2]; positivity
  have hT2 := hαβ.vtensor hK hK h.hd1 hαβ
  refine ⟨_, hT2.allowed_table hKK hc2pos, ?_⟩
  rw [hT2.Phi_table hKK h.hd1 hc2pos, hc2, Real.log_mul hc.ne' hc.ne']
  unfold Mexp; ring

/-! ### From far tables to small vertex classes -/

theorem prodTables_nonempty' (h : ParamRange q d B) : (prodTables q d B).Nonempty := by
  have : Nonempty (Fin q) := ⟨⟨0, by have := h.hq; omega⟩⟩
  obtain ⟨α, β, hαβ⟩ := exists_isMaxPair (Kt q B) d
  exact ⟨_, _, ⟨α, β, hαβ, rfl⟩, _, ⟨α, β, hαβ, rfl⟩, rfl⟩

/-- A uniform positive lower bound on the marginals `α^Δ`, `β^Δ` of all phases. -/
theorem exists_marg_lower (h : ParamRange q d B) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ α β, IsMaxPair (Kt q B) d α β → ∀ a,
      μ ≤ α a ^ (d + 1) ∧ μ ≤ β a ^ (d + 1) := by
  have hq0 : Nonempty (Fin q) := ⟨⟨0, by have := h.hq; omega⟩⟩
  set S := (phaseSet_finite h).toFinset
  set V : Finset ℝ := (S ×ˢ (univ : Finset (Fin q))).image
    (fun p => min (p.1.1 p.2 ^ (d + 1)) (p.1.2 p.2 ^ (d + 1)))
  have hS : S.Nonempty := by
    obtain ⟨z, hz⟩ := phaseSet_nonempty h
    exact ⟨z, (Set.Finite.mem_toFinset _).2 hz⟩
  have hV : V.Nonempty := (hS.product univ_nonempty).image _
  refine ⟨V.min' hV, ?_, ?_⟩
  · obtain ⟨p, hp, hpe⟩ := Finset.mem_image.1 (V.min'_mem hV)
    rw [← hpe]
    have hz' : p.1 ∈ phaseSet q d B := (Set.Finite.mem_toFinset _).1 (Finset.mem_product.1 hp).1
    have hz : IsMaxPair (Kt q B) d p.1.1 p.1.2 := mem_phaseSet.1 hz'
    obtain ⟨hα, hβ⟩ := hz.Kt_pos h.hq h.hB0 h.hd1
    exact lt_min (pow_pos (hα _) _) (pow_pos (hβ _) _)
  · intro α β hαβ a
    have hmem : min (α a ^ (d + 1)) (β a ^ (d + 1)) ∈ V :=
      Finset.mem_image.2 ⟨((α, β), a),
        Finset.mem_product.2 ⟨(Set.Finite.mem_toFinset _).2 hαβ, mem_univ a⟩, rfl⟩
    have := V.min'_le _ hmem
    exact ⟨this.trans (min_le_left _ _), this.trans (min_le_right _ _)⟩

/-- Marginals of the product tables are at least `μ²`. -/
theorem prodTables_marg (h : ParamRange q d B) {μ : ℝ} (hμ : 0 < μ)
    (hμα : ∀ α β, IsMaxPair (Kt q B) d α β → ∀ a, μ ≤ α a ^ (d + 1) ∧ μ ≤ β a ^ (d + 1))
    {P : Fin q × Fin q → Fin q × Fin q → ℝ} (hP : P ∈ prodTables q d B)
    (i : Fin q × Fin q) : μ ^ 2 ≤ rowM P i ∧ μ ^ 2 ≤ colM P i := by
  obtain ⟨Q₁, ⟨α₁, β₁, h₁, rfl⟩, Q₂, ⟨α₂, β₂, h₂, rfl⟩, rfl⟩ := hP
  have hK := Kt_nonneg (q := q) h.hB0
  have hc := normT_Kt_pos (B := B) h.hq2 h.hd1
  set c := normT (Kt q B) d
  have hrow : rowM (fun (a b : Fin q × Fin q) => table (Kt q B) d c α₁ β₁ a.1 b.1 *
      table (Kt q B) d c α₂ β₂ a.2 b.2) i =
      rowM (table (Kt q B) d c α₁ β₁) i.1 * rowM (table (Kt q B) d c α₂ β₂) i.2 := by
    unfold rowM
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  have hcol : colM (fun (a b : Fin q × Fin q) => table (Kt q B) d c α₁ β₁ a.1 b.1 *
      table (Kt q B) d c α₂ β₂ a.2 b.2) i =
      colM (table (Kt q B) d c α₁ β₁) i.1 * colM (table (Kt q B) d c α₂ β₂) i.2 := by
    unfold colM
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  rw [hrow, hcol, h₁.rowM_table hK h.hd1 hc, h₂.rowM_table hK h.hd1 hc,
    h₁.colM_table hK h.hd1 hc, h₂.colM_table hK h.hd1 hc, sq]
  have a1 := hμα _ _ h₁ i.1
  have a2 := hμα _ _ h₂ i.2
  exact ⟨mul_le_mul a1.1 a2.1 hμ.le (hμ.le.trans a1.1),
    mul_le_mul a1.2 a2.2 hμ.le (hμ.le.trans a1.2)⟩

theorem rowM_near {E P : Fin q × Fin q → Fin q × Fin q → ℝ} {ε : ℝ} (hd : dist E P < ε)
    (i : Fin q × Fin q) : rowM P i - (q * q : ℝ) * ε < rowM E i := by
  have h1 : ∀ j, |E i j - P i j| < ε := fun j => by
    have := (dist_le_pi_dist (E i) (P i) j).trans (dist_le_pi_dist E P i)
    rw [Real.dist_eq] at this; exact lt_of_le_of_lt this hd
  have h2 : rowM P i - rowM E i ≤ ∑ j, |E i j - P i j| := by
    unfold rowM; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun j _ => by rw [abs_sub_comm]; exact le_abs_self _
  have h3 : ∑ j, |E i j - P i j| < ∑ _j : Fin q × Fin q, ε :=
    Finset.sum_lt_sum_of_nonempty ⟨i, mem_univ _⟩ fun j _ => h1 j
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul] at h3
  linarith

theorem colM_near {E P : Fin q × Fin q → Fin q × Fin q → ℝ} {ε : ℝ} (hd : dist E P < ε)
    (j : Fin q × Fin q) : colM P j - (q * q : ℝ) * ε < colM E j := by
  have h1 : ∀ i, |E i j - P i j| < ε := fun i => by
    have := (dist_le_pi_dist (E i) (P i) j).trans (dist_le_pi_dist E P i)
    rw [Real.dist_eq] at this; exact lt_of_le_of_lt this hd
  have h2 : colM P j - colM E j ≤ ∑ i, |E i j - P i j| := by
    unfold colM; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ => by rw [abs_sub_comm]; exact le_abs_self _
  have h3 : ∑ i, |E i j - P i j| < ∑ _i : Fin q × Fin q, ε :=
    Finset.sum_lt_sum_of_nonempty ⟨j, mem_univ _⟩ fun i _ => h1 i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul] at h3
  linarith

theorem rowM_edgeTable {χ : Type*} [Fintype χ] (σ : Cfg n Δ) (X Y : Fin n → χ) (i : χ) :
    rowM (edgeTable σ X Y) i = (#{v | X v = i} : ℝ) * Δ / ((n : ℝ) * Δ) := by
  unfold rowM edgeTable
  rw [← Finset.sum_div]
  congr 1
  have h1 : ∑ j, #{s : Fin n × Fin Δ | X s.1 = i ∧ Y (σ s).1 = j} =
      #{s : Fin n × Fin Δ | X s.1 = i} := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun s => Y (σ s).1) (t := univ)
      (fun _ _ => mem_univ _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.filter_filter]
  have h2 : #{s : Fin n × Fin Δ | X s.1 = i} = #{v | X v = i} * Δ := card_stub_class (Δ := Δ) X i
  have h3 : ((∑ j, #{s : Fin n × Fin Δ | X s.1 = i ∧ Y (σ s).1 = j} : ℕ) : ℝ) =
      (#{v | X v = i} : ℝ) * Δ := by
    rw [h1, h2]; push_cast; ring
  rw [← Nat.cast_sum]
  convert h3

theorem colM_edgeTable {χ : Type*} [Fintype χ] (σ : Cfg n Δ) (X Y : Fin n → χ) (j : χ) :
    colM (edgeTable σ X Y) j = (#{w | Y w = j} : ℝ) * Δ / ((n : ℝ) * Δ) := by
  unfold colM edgeTable
  rw [← Finset.sum_div]
  congr 1
  have h1 : ∑ i, #{s : Fin n × Fin Δ | X s.1 = i ∧ Y (σ s).1 = j} =
      #{s : Fin n × Fin Δ | Y (σ s).1 = j} := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun s => X s.1) (t := univ)
      (fun _ _ => mem_univ _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.filter_filter]
    congr 1; ext s; simp [and_comm]
  have h2 : #{s : Fin n × Fin Δ | Y (σ s).1 = j} = #{s : Fin n × Fin Δ | Y s.1 = j} := by
    rw [Finset.card_filter, Finset.card_filter]
    exact Equiv.sum_comp σ (fun s => if Y s.1 = j then 1 else 0)
  have h3 : #{s : Fin n × Fin Δ | Y s.1 = j} = #{w | Y w = j} * Δ := card_stub_class (Δ := Δ) Y j
  have h4 : ((∑ i, #{s : Fin n × Fin Δ | X s.1 = i ∧ Y (σ s).1 = j} : ℕ) : ℝ) =
      (#{w | Y w = j} : ℝ) * Δ := by
    rw [h1, h2, h3]; push_cast; ring
  rw [← Nat.cast_sum]
  convert h4

/-- Tables close to a product table have all vertex classes linear. -/
theorem far_of_not_vgood (h : ParamRange q d B) {μ : ℝ} (hμ : 0 < μ)
    (hμα : ∀ α β, IsMaxPair (Kt q B) d α β → ∀ a, μ ≤ α a ^ (d + 1) ∧ μ ≤ β a ^ (d + 1))
    (hn : 0 < n) (X Y : Fin n → Fin q × Fin q) (hX : ¬ VGood (μ ^ 2 / 2) X Y)
    (σ : Cfg n (d + 1)) :
    μ ^ 2 / (2 * (q * q)) ≤ Metric.infDist (edgeTable σ X Y) (prodTables q d B) := by
  have hq : (0 : ℝ) < q := by have := h.hq; positivity
  have hqε : (q * q : ℝ) * (μ ^ 2 / (2 * (q * q))) = μ ^ 2 / 2 := by field_simp
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hΔ : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  by_contra hlt
  push Not at hlt
  apply hX
  obtain ⟨P, hP, hdist⟩ := (Metric.infDist_lt_iff (prodTables_nonempty' h)).1 hlt
  constructor
  · intro v
    have h1 := rowM_near hdist (X v)
    have h2 := (prodTables_marg h hμ hμα hP (X v)).1
    rw [rowM_edgeTable, hqε, mul_div_mul_right _ _ hΔ.ne', lt_div_iff₀ hnR] at h1
    have h3 : μ ^ 2 * n ≤ rowM P (X v) * n := mul_le_mul_of_nonneg_right h2 hnR.le
    linarith
  · intro w
    have h1 := colM_near hdist (Y w)
    have h2 := (prodTables_marg h hμ hμα hP (Y w)).2
    rw [colM_edgeTable, hqε, mul_div_mul_right _ _ hΔ.ne', lt_div_iff₀ hnR] at h1
    have h3 : μ ^ 2 * n ≤ colM P (Y w) * n := mul_le_mul_of_nonneg_right h2 hnR.le
    linarith

/-! ### Linear vertex classes carry at least half the tilted mass -/

/-- **Regular-tilt concentration of the joint vertex classes** (PORTS §5). -/
theorem good_mass_ge (h : ParamRange q d B) :
    ∃ ξ : ℝ, 0 < ξ ∧ ∀ᶠ n : ℕ in atTop,
      tilt2 q B (fun _ : Cfg n (d + 1) => True) ≤
        2 * ∑ X : Fin n → Fin q × Fin q, ∑ Y : Fin n → Fin q × Fin q,
          if VGood ξ X Y then ∑ σ : Cfg n (d + 1), jointW q B σ X Y else 0 := by
  obtain ⟨μ, hμ, hμα⟩ := exists_marg_lower h
  have hq : (0 : ℝ) < q := by have := h.hq; positivity
  set ε : ℝ := μ ^ 2 / (2 * (q * q)) with hεdef
  set T := tensor (Kt q B) (Kt q B) with hTdef
  have hK := Kt_nonneg (q := q) h.hB0
  have hT : ∀ i j, 0 ≤ T i j := fun i j => mul_nonneg (hK _ _) (hK _ _)
  obtain ⟨γ, hγ, hgap⟩ := far_gap' h ε (by positivity)
  obtain ⟨C, k, hup⟩ := typeSum_le T hT d (fun Q => ε ≤ Metric.infDist Q (prodTables q d B))
    (2 * Mexp q d B - γ) (fun Q hQ hP => hgap Q hQ hP)
  obtain ⟨Qs, hQs, hPhis⟩ := exists_max_table h
  have hlow := typeSum_ge T hT d Qs hQs (γ / 4) (by positivity)
  have hratio : ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ k * Real.exp (-(3 * γ / 4 * n)) < 1 / 2 :=
    (tendsto_poly_exp' C k (a := 3 * γ / 4) (by positivity)).eventually
      (gt_mem_nhds (by norm_num))
  refine ⟨μ ^ 2 / 2, by positivity, ?_⟩
  filter_upwards [hlow, hratio, eventually_gt_atTop 0] with n hlo hra hn
  have hW0 := jointW_nonneg (q := q) (Δ := d + 1) (n := n) h.hB0
  set tot := ∑ σ : Cfg n (d + 1), ∑ X : Fin n → Fin q × Fin q, ∑ Y : Fin n → Fin q × Fin q,
    ∏ s, T (X s.1) (Y (σ s).1) with htotdef
  have hreorder : ∀ f : Cfg n (d + 1) → (Fin n → Fin q × Fin q) → (Fin n → Fin q × Fin q) → ℝ,
      ∑ σ, ∑ X, ∑ Y, f σ X Y = ∑ X, ∑ Y, ∑ σ, f σ X Y := by
    intro f
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun X _ => Finset.sum_comm
  have htilt : tilt2 q B (fun _ : Cfg n (d + 1) => True) = tot := by
    rw [tilt2_eq, htotdef, hreorder]
    simp only [if_true]
    rfl
  set far := ∑ σ : Cfg n (d + 1), ∑ X : Fin n → Fin q × Fin q, ∑ Y : Fin n → Fin q × Fin q,
    (if ε ≤ Metric.infDist (edgeTable σ X Y) (prodTables q d B)
      then ∏ s, T (X s.1) (Y (σ s).1) else 0) with hfardef
  have hfar : far ≤ tot / 2 := by
    have h1 := hup n hn
    rw [hPhis] at hlo
    set Lf := ((n * (d + 1)).factorial : ℝ)
    have hLf : 0 < Lf := by positivity
    have hY : 0 < Lf * Real.exp (n * (2 * Mexp q d B - γ / 4)) := by positivity
    have hsplit : Real.exp (n * (2 * Mexp q d B - γ)) =
        Real.exp (-(3 * γ / 4 * n)) * Real.exp (n * (2 * Mexp q d B - γ / 4)) := by
      rw [← Real.exp_add]; ring_nf
    calc far ≤ Lf * (C * (n : ℝ) ^ k) * Real.exp (n * (2 * Mexp q d B - γ)) := h1
      _ = (C * (n : ℝ) ^ k * Real.exp (-(3 * γ / 4 * n))) *
            (Lf * Real.exp (n * (2 * Mexp q d B - γ / 4))) := by rw [hsplit]; ring
      _ ≤ 1 / 2 * (Lf * Real.exp (n * (2 * Mexp q d B - γ / 4))) :=
          mul_le_mul_of_nonneg_right hra.le hY.le
      _ ≤ tot / 2 := by linarith
  have hle : tot ≤ (∑ X : Fin n → Fin q × Fin q, ∑ Y : Fin n → Fin q × Fin q,
      if VGood (μ ^ 2 / 2) X Y then ∑ σ : Cfg n (d + 1), jointW q B σ X Y else 0) + far := by
    rw [htotdef, hfardef, hreorder, hreorder, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun X _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun Y _ => ?_
    split_ifs with hv
    · exact le_add_of_nonneg_right (Finset.sum_nonneg fun σ _ => by
        split_ifs; exacts [Finset.prod_nonneg fun s _ => hT _ _, le_rfl])
    · rw [zero_add]
      exact Finset.sum_le_sum fun σ _ => by
        rw [if_pos (far_of_not_vgood h hμ hμα hn X Y hv σ)]
  rw [htilt]
  linarith

end

end Potts.Hardness.Ports.AsymSimple
