import Potts.WSK.Defs
import Mathlib.Algebra.Order.Chebyshev

/-! # The component cube of the WSK pair update

For a pair of distinct colors `a, b < q` and a proper `q`-coloring `x`,
flipping any subfamily `T` of the components `comps G x a b` gives a proper
coloring with the same components; flips compose by symmetric difference and
are injective on subfamilies, so the `(a,b)` cube through `x` has exactly
`2^{#comps}` states. Consequently:

* `markovApply_pairKernel`: the pair kernel acts by the cube average `pairAvg`;
* `pairKernel_symm`: the pair kernel is symmetric;
* `sum_cube_comps`: double counting over cubes;
* `sum_mul_pairAvg`: `Σ_x g · A f = Σ_x A g · A f` over proper colorings, so the
  pair operator is a self-adjoint idempotent (an orthogonal projection) for the
  uniform law, and `Σ_x (A f)^2 ≤ Σ_x f^2`.
-/

open Finset ColoringFiveQuarters

set_option linter.unusedSectionVars false

namespace Potts.WSK

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {x y : V → ℕ} {a b q : ℕ} {D E : Finset V} {S T T₀ : Finset (Finset V)} {i j : V}

/-! ### Pointwise behaviour of flips of components -/

theorem exists_mem_iff_of_comps (hT : T ⊆ comps G x a b) (hD : D ∈ comps G x a b) (hi : i ∈ D) :
    (∃ E ∈ T, i ∈ E) ↔ D ∈ T := by
  refine ⟨?_, fun h => ⟨D, h, hi⟩⟩
  rintro ⟨E, hE, hiE⟩
  rwa [comps_unique hD (hT hE) hi hiE]

theorem flip_apply_of_mem_comps (hT : T ⊆ comps G x a b) (hD : D ∈ comps G x a b)
    (hi : i ∈ D) (y : V → ℕ) :
    Potts.flip y a b T i = if D ∈ T then Equiv.swap a b (y i) else y i := by
  rw [CubeCalc.flip_apply]
  by_cases h : D ∈ T
  · rw [if_pos ((exists_mem_iff_of_comps hT hD hi).mpr h), if_pos h]
  · rw [if_neg (mt (exists_mem_iff_of_comps hT hD hi).mp h), if_neg h]

theorem flip_apply_of_not_color (hT : T ⊆ comps G x a b) (hi : ¬(x i = a ∨ x i = b))
    (y : V → ℕ) : Potts.flip y a b T i = y i :=
  CubeCalc.flip_apply_of_forall (fun _ hD hiD => hi (comps_color (hT hD) hiD)) y

/-- Flipping components of a proper `q`-coloring gives a proper `q`-coloring. -/
theorem flip_mem_Ω (hx : x ∈ Ω G (unifList q)) (ha : a < q) (hb : b < q)
    (hT : T ⊆ comps G x a b) : Potts.flip x a b T ∈ Ω G (unifList q) := by
  rw [mem_Ω_iff] at hx ⊢
  obtain ⟨hl, hn⟩ := hx
  have key : ∀ i j, G.Adj i j → (∃ D ∈ T, i ∈ D) →
      Potts.flip x a b T i ≠ Potts.flip x a b T j := by
    rintro i j hij ⟨D, hDT, hiD⟩
    have hD := hT hDT
    by_cases hj : x j = a ∨ x j = b
    · have hjD : j ∈ D := comps_closed hD hiD hij hj
      rw [flip_apply_of_mem_comps hT hD hiD, flip_apply_of_mem_comps hT hD hjD, if_pos hDT,
        if_pos hDT]
      exact (Equiv.swap a b).injective.ne (hn i j hij)
    · intro h
      apply hj
      rw [← CubeCalc.flip_in_pair x a b T j, ← h]
      exact (CubeCalc.flip_in_pair x a b T i).mpr (comps_color hD hiD)
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · by_cases hi : ∃ D ∈ T, i ∈ D
    · obtain ⟨D, hDT, hiD⟩ := hi
      have hc := comps_color (hT hDT) hiD
      rw [CubeCalc.flip_apply, if_pos ⟨D, hDT, hiD⟩]
      simp only [unifList, mem_range]
      rcases hc with h | h <;> rw [h] <;> simp [ha, hb]
    · rw [CubeCalc.flip_apply, if_neg hi]
      exact hl i
  · by_cases hi : ∃ D ∈ T, i ∈ D
    · exact key i j hij hi
    by_cases hj : ∃ D ∈ T, j ∈ D
    · exact (key j i hij.symm hj).symm
    rw [CubeCalc.flip_apply, CubeCalc.flip_apply, if_neg hi, if_neg hj]
    exact hn i j hij

theorem flip_flip_comps (hT₀ : T₀ ⊆ comps G x a b) (hT : T ⊆ comps G x a b) :
    Potts.flip (Potts.flip x a b T₀) a b T = Potts.flip x a b (symmDiff T₀ T) := by
  funext i
  have hS := CubeCalc.symmDiff_subset_of hT₀ hT
  by_cases hi : ∃ D ∈ comps G x a b, i ∈ D
  · obtain ⟨D, hD, hiD⟩ := hi
    rw [flip_apply_of_mem_comps hT hD hiD, flip_apply_of_mem_comps hT₀ hD hiD,
      flip_apply_of_mem_comps hS hD hiD]
    by_cases h₀ : D ∈ T₀ <;> by_cases h₁ : D ∈ T <;>
      simp [h₀, h₁, mem_symmDiff, Equiv.swap_apply_self]
  · push Not at hi
    have h₀ : ∀ D ∈ T₀, i ∉ D := fun D hD => hi D (hT₀ hD)
    have h₁ : ∀ D ∈ T, i ∉ D := fun D hD => hi D (hT hD)
    have h₂ : ∀ D ∈ symmDiff T₀ T, i ∉ D := fun D hD => hi D (hS hD)
    rw [CubeCalc.flip_apply_of_forall h₁, CubeCalc.flip_apply_of_forall h₀,
      CubeCalc.flip_apply_of_forall h₂]

theorem flip_injOn_comps (hab : a ≠ b) :
    Set.InjOn (Potts.flip x a b) ↑(comps G x a b).powerset := by
  have key : ∀ T₁ T₂ : Finset (Finset V), T₁ ⊆ comps G x a b → T₂ ⊆ comps G x a b →
      Potts.flip x a b T₁ = Potts.flip x a b T₂ → T₁ ⊆ T₂ := by
    intro T₁ T₂ h₁ h₂ he D hD
    obtain ⟨i, hi⟩ := comps_nonempty (h₁ hD)
    have e := congrFun he i
    rw [flip_apply_of_mem_comps h₁ (h₁ hD) hi, flip_apply_of_mem_comps h₂ (h₁ hD) hi,
      if_pos hD] at e
    by_contra hD2
    rw [if_neg hD2] at e
    exact CubeCalc.swap_ne_self hab (comps_color (h₁ hD) hi) e
  intro T₁ h₁ T₂ h₂ he
  have h₁' := mem_powerset.mp (mem_coe.mp h₁)
  have h₂' := mem_powerset.mp (mem_coe.mp h₂)
  exact Subset.antisymm (key T₁ T₂ h₁' h₂' he) (key T₂ T₁ h₂' h₁' he.symm)

/-- Double counting over component cubes. -/
theorem sum_cube_comps (ha : a < q) (hb : b < q) (F : (V → ℕ) → ℝ) :
    ∑ y ∈ Ω G (unifList q), F y =
      ∑ y ∈ Ω G (unifList q), (∑ T ∈ (comps G y a b).powerset, F (Potts.flip y a b T)) /
        2 ^ (comps G y a b).card := by
  have hl : ∀ y ∈ Ω G (unifList q), F y =
      ∑ T ∈ (comps G y a b).powerset, F y / 2 ^ (comps G y a b).card := by
    intro y _
    rw [sum_const, card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
      mul_div_cancel₀]
    positivity
  rw [sum_congr rfl hl]
  simp_rw [sum_div]
  rw [sum_sigma', sum_sigma']
  refine sum_nbij' (fun p => ⟨Potts.flip p.1 a b p.2, p.2⟩)
    (fun p => ⟨Potts.flip p.1 a b p.2, p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨y, T⟩ hp
    obtain ⟨hy, hT⟩ := mem_sigma.mp hp
    have hT' := mem_powerset.mp hT
    exact mem_sigma.mpr ⟨flip_mem_Ω hy ha hb hT', by rw [comps_flip]; exact hT⟩
  · rintro ⟨y, T⟩ hp
    obtain ⟨hy, hT⟩ := mem_sigma.mp hp
    have hT' := mem_powerset.mp hT
    exact mem_sigma.mpr ⟨flip_mem_Ω hy ha hb hT', by rw [comps_flip]; exact hT⟩
  · rintro ⟨y, T⟩ hp
    have hT' := mem_powerset.mp (mem_sigma.mp hp).2
    simp only [flip_flip_comps hT' hT', symmDiff_self, bot_eq_empty, flip_empty]
  · rintro ⟨y, T⟩ hp
    have hT' := mem_powerset.mp (mem_sigma.mp hp).2
    simp only [flip_flip_comps hT' hT', symmDiff_self, bot_eq_empty, flip_empty]
  · rintro ⟨y, T⟩ hp
    have hT' := mem_powerset.mp (mem_sigma.mp hp).2
    simp only [flip_flip_comps hT' hT', symmDiff_self, bot_eq_empty, flip_empty, comps_flip]

/-! ### The cube and the pair kernel -/

theorem mem_cube : y ∈ cube G x a b ↔ ∃ T ⊆ comps G x a b, Potts.flip x a b T = y := by
  simp [cube]

theorem cube_card (hab : a ≠ b) : (cube G x a b).card = 2 ^ (comps G x a b).card := by
  rw [cube, card_image_of_injOn (flip_injOn_comps hab), card_powerset]

theorem cube_subset_Ω (hx : x ∈ Ω G (unifList q)) (ha : a < q) (hb : b < q) :
    cube G x a b ⊆ Ω G (unifList q) := by
  intro y hy
  obtain ⟨T, hT, rfl⟩ := mem_cube.mp hy
  exact flip_mem_Ω hx ha hb hT

theorem self_mem_cube (x : V → ℕ) (a b : ℕ) : x ∈ cube G x a b :=
  mem_cube.mpr ⟨∅, empty_subset _, flip_empty x a b⟩

/-- The cube relation is symmetric, and related states have the same components. -/
theorem mem_cube_comm (hy : y ∈ cube G x a b) :
    x ∈ cube G y a b ∧ comps G y a b = comps G x a b := by
  obtain ⟨T, hT, rfl⟩ := mem_cube.mp hy
  refine ⟨mem_cube.mpr ⟨T, by rwa [comps_flip], ?_⟩, comps_flip x a b T⟩
  rw [flip_flip_comps hT hT, symmDiff_self, bot_eq_empty, flip_empty]

theorem pairKernel_nonneg (x y : V → ℕ) : 0 ≤ pairKernel G a b x y := by
  unfold pairKernel
  split_ifs
  · positivity
  · exact le_rfl

/-- The pair kernel is symmetric (reversible for the uniform law). -/
theorem pairKernel_symm (x y : V → ℕ) : pairKernel G a b x y = pairKernel G a b y x := by
  unfold pairKernel
  by_cases hy : y ∈ cube G x a b
  · obtain ⟨hx, hc⟩ := mem_cube_comm hy
    rw [if_pos hy, if_pos hx, hc]
  · have hx : x ∉ cube G y a b := fun hx => hy (mem_cube_comm hx).1
    rw [if_neg hy, if_neg hx]

/-- The pair kernel acts on functions by the cube average. -/
theorem markovApply_pairKernel (hx : x ∈ Ω G (unifList q)) (hab : a ≠ b) (ha : a < q)
    (hb : b < q) (f : (V → ℕ) → ℝ) :
    markovApply (Ω G (unifList q)) (pairKernel G a b) f x = pairAvg G a b f x := by
  have e : ∀ y ∈ Ω G (unifList q), pairKernel G a b x y * f y =
      if y ∈ cube G x a b then f y / 2 ^ (comps G x a b).card else 0 := by
    intro y _
    unfold pairKernel
    split_ifs <;> ring
  unfold markovApply
  rw [sum_congr rfl e, sum_ite_mem, inter_eq_right.mpr (cube_subset_Ω hx ha hb), cube,
    sum_image (flip_injOn_comps hab), ← sum_div]
  rfl

theorem pairAvg_const (c : ℝ) (x : V → ℕ) : pairAvg G a b (fun _ => c) x = c := by
  unfold pairAvg
  rw [sum_const, card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
    mul_div_cancel_left₀]
  positivity

theorem pairKernel_row_sum (hx : x ∈ Ω G (unifList q)) (hab : a ≠ b) (ha : a < q)
    (hb : b < q) : ∑ y ∈ Ω G (unifList q), pairKernel G a b x y = 1 := by
  have h := markovApply_pairKernel hx hab ha hb (fun _ => 1)
  unfold markovApply at h
  simp only [mul_one] at h
  rw [h, pairAvg_const]

/-! ### The cube average is an orthogonal projection -/

/-- The cube average is constant on cubes. -/
theorem pairAvg_flip (hT₀ : T₀ ⊆ comps G x a b) (f : (V → ℕ) → ℝ) :
    pairAvg G a b f (Potts.flip x a b T₀) = pairAvg G a b f x := by
  unfold pairAvg
  rw [comps_flip]
  congr 1
  refine sum_nbij' (fun T => symmDiff T₀ T) (fun T => symmDiff T₀ T) ?_ ?_ ?_ ?_ ?_
  · intro T hT
    exact mem_powerset.mpr (CubeCalc.symmDiff_subset_of hT₀ (mem_powerset.mp hT))
  · intro T hT
    exact mem_powerset.mpr (CubeCalc.symmDiff_subset_of hT₀ (mem_powerset.mp hT))
  · intro T _
    exact symmDiff_symmDiff_cancel_left T₀ T
  · intro T _
    exact symmDiff_symmDiff_cancel_left T₀ T
  · intro T hT
    rw [flip_flip_comps hT₀ (mem_powerset.mp hT)]

theorem pairAvg_of_mem_cube (hy : y ∈ cube G x a b) (f : (V → ℕ) → ℝ) :
    pairAvg G a b f y = pairAvg G a b f x := by
  obtain ⟨T, hT, rfl⟩ := mem_cube.mp hy
  exact pairAvg_flip hT f

/-- Idempotence: `A (A f) = A f`. -/
theorem pairAvg_idem (f : (V → ℕ) → ℝ) (x : V → ℕ) :
    pairAvg G a b (pairAvg G a b f) x = pairAvg G a b f x := by
  have h : ∀ T ∈ (comps G x a b).powerset,
      pairAvg G a b f (Potts.flip x a b T) = pairAvg G a b f x :=
    fun T hT => pairAvg_flip (mem_powerset.mp hT) f
  show (∑ T ∈ (comps G x a b).powerset, pairAvg G a b f (Potts.flip x a b T)) /
      2 ^ (comps G x a b).card = _
  rw [sum_congr rfl h]
  exact pairAvg_const _ x

/-- Self-adjointness in counting measure: `Σ_x g · A f = Σ_x A g · A f`. -/
theorem sum_mul_pairAvg (ha : a < q) (hb : b < q) (f g : (V → ℕ) → ℝ) :
    ∑ x ∈ Ω G (unifList q), g x * pairAvg G a b f x =
      ∑ x ∈ Ω G (unifList q), pairAvg G a b g x * pairAvg G a b f x := by
  rw [sum_cube_comps ha hb (fun y => g y * pairAvg G a b f y)]
  refine sum_congr rfl fun x _ => ?_
  have h : ∀ T ∈ (comps G x a b).powerset,
      g (Potts.flip x a b T) * pairAvg G a b f (Potts.flip x a b T) =
        g (Potts.flip x a b T) * pairAvg G a b f x :=
    fun T hT => by rw [pairAvg_flip (mem_powerset.mp hT)]
  rw [sum_congr rfl h, ← sum_mul]
  unfold pairAvg
  ring

theorem pairAvg_sq_le (f : (V → ℕ) → ℝ) (x : V → ℕ) :
    pairAvg G a b f x ^ 2 ≤ pairAvg G a b (fun y => f y ^ 2) x := by
  unfold pairAvg
  have h := sq_sum_le_card_mul_sum_sq (s := (comps G x a b).powerset)
    (f := fun T => f (Potts.flip x a b T))
  rw [card_powerset] at h
  push_cast at h
  have hk : (0 : ℝ) < 2 ^ (comps G x a b).card := by positivity
  rw [div_pow, div_le_div_iff₀ (by positivity) hk]
  calc (∑ T ∈ (comps G x a b).powerset, f (Potts.flip x a b T)) ^ 2 * 2 ^ (comps G x a b).card
      ≤ (2 ^ (comps G x a b).card *
          ∑ T ∈ (comps G x a b).powerset, f (Potts.flip x a b T) ^ 2) *
          2 ^ (comps G x a b).card := mul_le_mul_of_nonneg_right h hk.le
    _ = _ := by ring

/-- Contraction: `Σ_x (A f)^2 ≤ Σ_x f^2`. -/
theorem sum_pairAvg_sq_le (ha : a < q) (hb : b < q) (f : (V → ℕ) → ℝ) :
    ∑ x ∈ Ω G (unifList q), pairAvg G a b f x ^ 2 ≤ ∑ x ∈ Ω G (unifList q), f x ^ 2 := by
  calc ∑ x ∈ Ω G (unifList q), pairAvg G a b f x ^ 2
      ≤ ∑ x ∈ Ω G (unifList q), pairAvg G a b (fun y => f y ^ 2) x :=
        sum_le_sum fun x _ => pairAvg_sq_le f x
    _ = ∑ x ∈ Ω G (unifList q), f x ^ 2 := (sum_cube_comps ha hb (fun y => f y ^ 2)).symm

/-- The Dirichlet form of one pair update: `Σ_x f (f - A f) = Σ_x f^2 - Σ_x (A f)^2`. -/
theorem pair_dirichlet_eq (ha : a < q) (hb : b < q) (f : (V → ℕ) → ℝ) :
    ∑ x ∈ Ω G (unifList q), f x * (f x - pairAvg G a b f x) =
      ∑ x ∈ Ω G (unifList q), f x ^ 2 - ∑ x ∈ Ω G (unifList q), pairAvg G a b f x ^ 2 := by
  have h := sum_mul_pairAvg (G := G) ha hb f f
  simp only [mul_sub, sum_sub_distrib, h, sq]

theorem pair_dirichlet_nonneg (ha : a < q) (hb : b < q) (f : (V → ℕ) → ℝ) :
    0 ≤ ∑ x ∈ Ω G (unifList q), f x * (f x - pairAvg G a b f x) := by
  rw [pair_dirichlet_eq ha hb]
  exact sub_nonneg.mpr (sum_pairAvg_sq_le ha hb f)

end

end Potts.WSK
