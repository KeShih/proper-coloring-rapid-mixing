import Potts.Hardness.Ports.PottsTable

/-!
# Layer (ii), §1: two replicas and the tensor equality case

**Finite-dimensional.** PORTS.md §1, paragraph 3; 01 lines 57–64.

For nonnegative tables `T, T'` the tensor table `(T ⊗ T')((i,i'),(j,j')) = T_ij T'_{i'j'}`
satisfies `c_{T⊗T'} = c_T c_{T'}` (`normT_tensor`). Every maximizing pair of `K ⊗ K` is a
tensor product of two maximizing pairs of `K` (`IsMaxPair.Kt_tensor_factor`), so the
optimal two-replica edge tables are exactly `Q_s ⊗ Q_t`, with `s, t` free to differ
(`twoReplica_Phi_eq_max_iff`).

The proof of the factorization differs from the mixed-norm (Minkowski) argument of 01 and
is shorter: bounding the inner sums column by column,
`obj_{T⊗T'}(α, β) = Σ_{i'j'} T'_{i'j'} obj_T(α_{·i'}, β_{·j'})
  ≤ c_T Σ_{i'j'} T'_{i'j'} A_{i'}^d B_{j'}^d = c_T obj_{T'}(A, B) ≤ c_T c_{T'}`,
with `A_{i'} = ‖α_{·i'}‖_Δ`, `B_{j'} = ‖β_{·j'}‖_Δ`. At a maximizer, `(A, B)` is maximizing
for `K` (hence strictly positive), and every normalized column pair `(α_{·i'}/A_{i'},
β_{·j'}/B_{j'})` with `K_{i'j'} > 0`, i.e. `i' ≠ j'`, is maximizing for `K`. Since one side
of a maximizing pair determines the other and `q ≥ 3` gives every two columns a common
`j' ∉ {i'₁, i'₂}`, all normalized columns coincide: `α = α̂ ⊗ A` and likewise `β = β̂ ⊗ B`.
-/

open Finset Real
open scoped Classical

namespace Potts.Hardness.Ports

noncomputable section

variable {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']

/-- The tensor table `T ⊗ T'`. -/
def tensor (T : ι → κ → ℝ) (T' : ι' → κ' → ℝ) : ι × ι' → κ × κ' → ℝ :=
  fun i j => T i.1 j.1 * T' i.2 j.2

/-- The tensor vector `α ⊗ α'`. -/
def vtensor (α : ι → ℝ) (α' : ι' → ℝ) : ι × ι' → ℝ := fun i => α i.1 * α' i.2

theorem vtensor_mem_sph {d : ℕ} {α : ι → ℝ} {α' : ι' → ℝ} (hα : α ∈ Sph (d + 1) ι)
    (hα' : α' ∈ Sph (d + 1) ι') : vtensor α α' ∈ Sph (d + 1) (ι × ι') := by
  refine ⟨fun i => mul_nonneg (hα.1 _) (hα'.1 _), ?_⟩
  simp only [vtensor, mul_pow, Fintype.sum_prod_type]
  rw [← Finset.sum_mul_sum, hα.2, hα'.2, one_mul]

theorem obj_tensor_vtensor (T : ι → κ → ℝ) (T' : ι' → κ' → ℝ) (d : ℕ) (α : ι → ℝ)
    (α' : ι' → ℝ) (β : κ → ℝ) (β' : κ' → ℝ) :
    obj (tensor T T') d (vtensor α α') (vtensor β β') = obj T d α β * obj T' d α' β' := by
  unfold obj tensor vtensor
  simp only [Fintype.sum_prod_type, mul_pow]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => by ring

/-- Column decomposition of the tensor objective. -/
theorem obj_tensor_eq (T : ι → κ → ℝ) (T' : ι' → κ' → ℝ) (d : ℕ) (α : ι × ι' → ℝ)
    (β : κ × κ' → ℝ) :
    obj (tensor T T') d α β =
      ∑ i', ∑ j', T' i' j' * obj T d (fun i => α (i, i')) (fun j => β (j, j')) := by
  unfold obj tensor
  simp only [Fintype.sum_prod_type, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i' _ => ?_
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => by ring

omit [Fintype ι] [Fintype κ] in
theorem normT_nonneg [Fintype ι] [Fintype κ] {T : ι → κ → ℝ} (hT : ∀ i j, 0 ≤ T i j)
    (d : ℕ) : 0 ≤ normT T d :=
  Real.sSup_nonneg (by rintro _ ⟨z, hz, rfl⟩; exact obj_nonneg hT d hz.1.1 hz.2.1)

/-- The column norms of a unit vector on a product form a unit vector. -/
theorem colNorm_mem_sph {d : ℕ} {α : ι × ι' → ℝ} (hα : α ∈ Sph (d + 1) (ι × ι')) :
    (fun i' => rnorm (d + 1) (fun i => α (i, i'))) ∈ Sph (d + 1) ι' := by
  refine ⟨fun i' => rnorm_nonneg (fun i => hα.1 _), ?_⟩
  simp_rw [rnorm_pow (Nat.succ_ne_zero d) (fun i => hα.1 (i, _))]
  rw [← hα.2, Fintype.sum_prod_type_right]

/-- The column bound: `obj_{T⊗T'}(α, β) ≤ c_T obj_{T'}(A, B)`. -/
theorem obj_tensor_le_col {T : ι → κ → ℝ} {T' : ι' → κ' → ℝ} (hT' : ∀ i j, 0 ≤ T' i j)
    {d : ℕ} (hd : 1 ≤ d) {α : ι × ι' → ℝ} {β : κ × κ' → ℝ} (hα : ∀ i, 0 ≤ α i)
    (hβ : ∀ j, 0 ≤ β j) :
    obj (tensor T T') d α β ≤ normT T d * obj T' d (fun i' => rnorm (d + 1) (fun i => α (i, i')))
      (fun j' => rnorm (d + 1) (fun j => β (j, j'))) := by
  rw [obj_tensor_eq, obj, Finset.mul_sum]
  refine Finset.sum_le_sum fun i' _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j' _ => ?_
  have := obj_le_normT_mul (T := T) hd (fun i => hα (i, i')) (fun j => hβ (j, j'))
  calc T' i' j' * obj T d (fun i => α (i, i')) (fun j => β (j, j'))
      ≤ T' i' j' * (normT T d * (rnorm (d + 1) (fun i => α (i, i')) ^ d *
          rnorm (d + 1) (fun j => β (j, j')) ^ d)) := mul_le_mul_of_nonneg_left this (hT' i' j')
    _ = _ := by ring

/-- `c_{T⊗T'} ≤ c_T c_{T'}`. -/
theorem normT_tensor_le {T : ι → κ → ℝ} {T' : ι' → κ' → ℝ} (hT : ∀ i j, 0 ≤ T i j)
    (hT' : ∀ i j, 0 ≤ T' i j) {d : ℕ} (hd : 1 ≤ d) :
    normT (tensor T T') d ≤ normT T d * normT T' d := by
  refine Real.sSup_le ?_ (mul_nonneg (normT_nonneg hT d) (normT_nonneg hT' d))
  rintro _ ⟨z, hz, rfl⟩
  refine (obj_tensor_le_col hT' hd hz.1.1 hz.2.1).trans ?_
  exact mul_le_mul_of_nonneg_left (obj_le_normT (colNorm_mem_sph hz.1) (colNorm_mem_sph hz.2))
    (normT_nonneg hT d)

/-- `c_{T⊗T'} = c_T c_{T'}`. -/
theorem normT_tensor [Nonempty ι] [Nonempty κ] [Nonempty ι'] [Nonempty κ']
    {T : ι → κ → ℝ} {T' : ι' → κ' → ℝ} (hT : ∀ i j, 0 ≤ T i j) (hT' : ∀ i j, 0 ≤ T' i j)
    {d : ℕ} (hd : 1 ≤ d) : normT (tensor T T') d = normT T d * normT T' d := by
  refine le_antisymm (normT_tensor_le hT hT' hd) ?_
  obtain ⟨α, β, h⟩ := exists_isMaxPair T d
  obtain ⟨α', β', h'⟩ := exists_isMaxPair T' d
  have := obj_le_normT (T := tensor T T') (vtensor_mem_sph h.1 h'.1) (vtensor_mem_sph h.2.1 h'.2.1)
  rwa [obj_tensor_vtensor, h.2.2, h'.2.2] at this

/-- Products of maximizing pairs are maximizing for the tensor table. -/
theorem IsMaxPair.vtensor [Nonempty ι] [Nonempty κ] [Nonempty ι'] [Nonempty κ']
    {T : ι → κ → ℝ} {T' : ι' → κ' → ℝ} (hT : ∀ i j, 0 ≤ T i j) (hT' : ∀ i j, 0 ≤ T' i j)
    {d : ℕ} (hd : 1 ≤ d) {α : ι → ℝ} {β : κ → ℝ} {α' : ι' → ℝ} {β' : κ' → ℝ}
    (h : IsMaxPair T d α β) (h' : IsMaxPair T' d α' β') :
    IsMaxPair (tensor T T') d (Ports.vtensor α α') (Ports.vtensor β β') :=
  ⟨vtensor_mem_sph h.1 h'.1, vtensor_mem_sph h.2.1 h'.2.1, by
    rw [obj_tensor_vtensor, h.2.2, h'.2.2, normT_tensor hT hT' hd]⟩

omit [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] in
/-- The table of a product pair is the product of the tables. -/
theorem table_tensor (T : ι → κ → ℝ) (T' : ι' → κ' → ℝ) (d : ℕ) (c c' : ℝ) (α : ι → ℝ)
    (α' : ι' → ℝ) (β : κ → ℝ) (β' : κ' → ℝ) :
    table (tensor T T') d (c * c') (vtensor α α') (vtensor β β') =
      fun i j => table T d c α β i.1 j.1 * table T' d c' α' β' i.2 j.2 := by
  funext i j
  unfold table tensor vtensor
  rw [div_mul_div_comm, mul_pow, mul_pow]
  congr 1; ring

variable {q : ℕ} {B : ℝ} {d : ℕ}

/-- **Tensor equality case** (01 lines 57–64): every maximizing pair of `K ⊗ K` is the
tensor product of two maximizing pairs of `K`. -/
theorem IsMaxPair.Kt_tensor_factor (hq : 3 ≤ q) (hB : 0 ≤ B) (hd : 1 ≤ d)
    {α β : Fin q × Fin q → ℝ} (h : IsMaxPair (tensor (Kt q B) (Kt q B)) d α β) :
    ∃ α₁ β₁ α₂ β₂, IsMaxPair (Kt q B) d α₁ β₁ ∧ IsMaxPair (Kt q B) d α₂ β₂ ∧
      α = Ports.vtensor α₁ α₂ ∧ β = Ports.vtensor β₁ β₂ := by
  have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  have hK := Kt_nonneg (q := q) hB
  have hc := normT_Kt_pos (B := B) (by omega : 2 ≤ q) hd
  set c := normT (Kt q B) d with hc_def
  have hc2 : normT (tensor (Kt q B) (Kt q B)) d = c * c := normT_tensor hK hK hd
  set αc : Fin q → Fin q → ℝ := fun i' i => α (i, i') with hαc
  set βc : Fin q → Fin q → ℝ := fun j' j => β (j, j') with hβc
  set A : Fin q → ℝ := fun i' => rnorm (d + 1) (αc i') with hA_def
  set Bv : Fin q → ℝ := fun j' => rnorm (d + 1) (βc j') with hB_def
  have hA : A ∈ Sph (d + 1) (Fin q) := colNorm_mem_sph h.1
  have hBs : Bv ∈ Sph (d + 1) (Fin q) := colNorm_mem_sph h.2.1
  have hterm : ∀ i' j', Kt q B i' j' * obj (Kt q B) d (αc i') (βc j') ≤
      Kt q B i' j' * (c * (A i' ^ d * Bv j' ^ d)) := fun i' j' =>
    mul_le_mul_of_nonneg_left (obj_le_normT_mul hd (fun i => h.1.1 _) (fun j => h.2.1.1 _))
      (hK i' j')
  have hsumc : ∑ i', ∑ j', Kt q B i' j' * (c * (A i' ^ d * Bv j' ^ d)) =
      c * obj (Kt q B) d A Bv := by
    rw [obj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j' _ => by ring
  have hobj : obj (tensor (Kt q B) (Kt q B)) d α β =
      ∑ i', ∑ j', Kt q B i' j' * obj (Kt q B) d (αc i') (βc j') := obj_tensor_eq _ _ d α β
  have hAB : obj (Kt q B) d A Bv ≤ c := obj_le_normT hA hBs
  have hval : obj (tensor (Kt q B) (Kt q B)) d α β = c * c := h.2.2.trans hc2
  have hle1 : c * c ≤ c * obj (Kt q B) d A Bv := by
    rw [← hval, hobj, ← hsumc]
    exact Finset.sum_le_sum fun i' _ => Finset.sum_le_sum fun j' _ => hterm i' j'
  have hABeq : obj (Kt q B) d A Bv = c := le_antisymm hAB (le_of_mul_le_mul_left hle1 hc)
  have hmaxAB : IsMaxPair (Kt q B) d A Bv := ⟨hA, hBs, hABeq⟩
  obtain ⟨hApos, hBpos⟩ := hmaxAB.Kt_pos hq hB hd
  have hzero : ∑ i', ∑ j', (Kt q B i' j' * (c * (A i' ^ d * Bv j' ^ d)) -
      Kt q B i' j' * obj (Kt q B) d (αc i') (βc j')) = 0 := by
    simp only [Finset.sum_sub_distrib]
    rw [hsumc, ← hobj, hval, hABeq]; ring
  have heq : ∀ i' j', Kt q B i' j' * obj (Kt q B) d (αc i') (βc j') =
      Kt q B i' j' * (c * (A i' ^ d * Bv j' ^ d)) := by
    intro i' j'
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i' _ => Finset.sum_nonneg fun j' _ =>
      sub_nonneg.2 (hterm i' j'))] at hzero
    have h1 := hzero i' (Finset.mem_univ _)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun j' _ => sub_nonneg.2 (hterm i' j'))] at h1
    have h2 := h1 j' (Finset.mem_univ _)
    linarith
  set αh : Fin q → Fin q → ℝ := fun i' => (A i')⁻¹ • αc i' with hαh_def
  set βh : Fin q → Fin q → ℝ := fun j' => (Bv j')⁻¹ • βc j' with hβh_def
  have hαh : ∀ i', αh i' ∈ Sph (d + 1) (Fin q) := fun i' =>
    inv_smul_mem_sph (Nat.succ_ne_zero d) (fun i => h.1.1 _) (hApos i').ne'
  have hβh : ∀ j', βh j' ∈ Sph (d + 1) (Fin q) := fun j' =>
    inv_smul_mem_sph (Nat.succ_ne_zero d) (fun j => h.2.1.1 _) (hBpos j').ne'
  have hmax : ∀ i' j', i' ≠ j' → IsMaxPair (Kt q B) d (αh i') (βh j') := by
    intro i' j' hij
    refine ⟨hαh i', hβh j', ?_⟩
    have hK1 : Kt q B i' j' = 1 := by unfold Kt K; simp [hij]
    have e := heq i' j'
    rw [hK1, one_mul, one_mul] at e
    have hA0 := (hApos i').ne'
    have hB0 := (hBpos j').ne'
    simp only [αh, βh]
    rw [obj_smul, e]
    have hA' : A i' ^ d ≠ 0 := pow_ne_zero _ hA0
    have hB' : Bv j' ^ d ≠ 0 := pow_ne_zero _ hB0
    calc (A i')⁻¹ ^ d * (Bv j')⁻¹ ^ d * (c * (A i' ^ d * Bv j' ^ d))
        = c * ((A i' ^ d)⁻¹ * A i' ^ d) * ((Bv j' ^ d)⁻¹ * Bv j' ^ d) := by
          rw [inv_pow, inv_pow]; ring
      _ = c := by rw [inv_mul_cancel₀ hA', inv_mul_cancel₀ hB', mul_one, mul_one]
  have hcolα : ∀ i₁ i₂, αh i₁ = αh i₂ := by
    intro i₁ i₂
    obtain ⟨j', h1, h2⟩ := exists_ne_ne hq i₁ i₂
    exact (hmax i₁ j' (Ne.symm h1)).left_unique hK hd hc (hmax i₂ j' (Ne.symm h2))
  have hcolβ : ∀ j₁ j₂, βh j₁ = βh j₂ := by
    intro j₁ j₂
    obtain ⟨i', h1, h2⟩ := exists_ne_ne hq j₁ j₂
    exact (hmax i' j₁ h1).right_unique hK hd hc (hmax i' j₂ h2)
  have ha : (⟨0, by omega⟩ : Fin q) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  refine ⟨αh ⟨0, by omega⟩, βh ⟨1, by omega⟩, A, Bv, hmax _ _ ha, hmaxAB, ?_, ?_⟩
  · funext p
    obtain ⟨i, i'⟩ := p
    simp only [Ports.vtensor]
    rw [hcolα _ i']
    have hA0 := (hApos i').ne'
    simp only [αh, αc, Pi.smul_apply, smul_eq_mul]
    rw [mul_right_comm, inv_mul_cancel₀ hA0, one_mul]
  · funext p
    obtain ⟨j, j'⟩ := p
    simp only [Ports.vtensor]
    rw [hcolβ _ j']
    have hB0 := (hBpos j').ne'
    simp only [βh, βc, Pi.smul_apply, smul_eq_mul]
    rw [mul_right_comm, inv_mul_cancel₀ hB0, one_mul]

/-- **Two-replica optimal tables** (01 line 57; PORTS §1): the maximum of `Φ_{K⊗K}` is
`2M` with `M = Δ log c`, attained exactly at the products `Q_s ⊗ Q_t`. -/
theorem twoReplica_Phi_eq_max_iff (hq : 3 ≤ q) (hB : 0 ≤ B) (hd : 1 ≤ d)
    {Q : Fin q × Fin q → Fin q × Fin q → ℝ} (hQ : Allowed (tensor (Kt q B) (Kt q B)) Q) :
    Phi (tensor (Kt q B) (Kt q B)) Q d = 2 * (((d : ℝ) + 1) * log (normT (Kt q B) d)) ↔
      ∃ α₁ β₁ α₂ β₂, IsMaxPair (Kt q B) d α₁ β₁ ∧ IsMaxPair (Kt q B) d α₂ β₂ ∧
        Q = fun i j => table (Kt q B) d (normT (Kt q B) d) α₁ β₁ i.1 j.1 *
          table (Kt q B) d (normT (Kt q B) d) α₂ β₂ i.2 j.2 := by
  have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  have hK := Kt_nonneg (q := q) hB
  have hc := normT_Kt_pos (B := B) (by omega : 2 ≤ q) hd
  have hKK : ∀ i j, 0 ≤ tensor (Kt q B) (Kt q B) i j := fun i j => mul_nonneg (hK _ _) (hK _ _)
  have hc2 := normT_tensor hK hK hd
  have hlog : ((d : ℝ) + 1) * log (normT (tensor (Kt q B) (Kt q B)) d) =
      2 * (((d : ℝ) + 1) * log (normT (Kt q B) d)) := by
    rw [hc2, Real.log_mul hc.ne' hc.ne']; ring
  rw [← hlog, Phi_eq_max_iff hKK hd hQ]
  constructor
  · rintro ⟨α, β, h, rfl⟩
    obtain ⟨α₁, β₁, α₂, β₂, h₁, h₂, rfl, rfl⟩ := h.Kt_tensor_factor hq hB hd
    exact ⟨α₁, β₁, α₂, β₂, h₁, h₂, by rw [hc2, table_tensor]⟩
  · rintro ⟨α₁, β₁, α₂, β₂, h₁, h₂, rfl⟩
    exact ⟨_, _, h₁.vtensor hK hK hd h₂, by rw [hc2, table_tensor]⟩

/-- The two-replica upper bound `Φ_{K⊗K} ≤ 2M`. -/
theorem twoReplica_Phi_le (hB : 0 ≤ B) (hq : 2 ≤ q) (hd : 1 ≤ d)
    {Q : Fin q × Fin q → Fin q × Fin q → ℝ} (hQ : Allowed (tensor (Kt q B) (Kt q B)) Q) :
    Phi (tensor (Kt q B) (Kt q B)) Q d ≤ 2 * (((d : ℝ) + 1) * log (normT (Kt q B) d)) := by
  have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  have hK := Kt_nonneg (q := q) hB
  have hc := normT_Kt_pos (B := B) hq hd
  have hKK : ∀ i j, 0 ≤ tensor (Kt q B) (Kt q B) i j := fun i j => mul_nonneg (hK _ _) (hK _ _)
  calc Phi (tensor (Kt q B) (Kt q B)) Q d
      ≤ ((d : ℝ) + 1) * log (normT (tensor (Kt q B) (Kt q B)) d) := Phi_le hKK hQ d
    _ = _ := by rw [normT_tensor hK hK hd, Real.log_mul hc.ne' hc.ne']; ring

end

end Potts.Hardness.Ports
