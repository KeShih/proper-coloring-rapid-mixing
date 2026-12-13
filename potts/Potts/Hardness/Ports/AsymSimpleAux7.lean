import Potts.Hardness.Ports.AsymSimpleAux6

/-! # Simplicity under the regular tilt, part 7: the lower type bound, assembled

`typeSum_ge`: for an allowed table `Q` and `η > 0`, eventually
`(nΔ)! · e^{n(Φ_T(Q) - η)} ≤ Σ_{σ,X,Y} ∏_s T(X s.1, Y (σ s).1)`.
-/

open Finset Filter Topology
open scoped Classical

namespace Potts.Hardness.Ports.AsymSimple

open Potts.Hardness Potts.Hardness.Ports

noncomputable section

variable {ι : Type*} [Fintype ι] {n d : ℕ}

theorem continuous_Phi' {κ : Type*} [Fintype κ] (T : ι → κ → ℝ) (d : ℕ) :
    Continuous fun Q : ι → κ → ℝ => Phi T Q d := by
  unfold Phi ent ent2 rowM colM
  fun_prop

/-- Lower count bound for the count table `Δ F` (`Σ F = n`). -/
theorem count_lower (F : ι → ι → ℕ) (hF : ∑ a, ∑ b, F a b = n) :
    ((n * (d + 1)).factorial : ℝ) * Real.exp (entExp n d (fun a b => (d + 1) * F a b)) ≤
      ((∏ a, (Real.exp 1 * (((∑ b, F a b : ℕ) : ℝ) + 1))) *
        (∏ b, (Real.exp 1 * (((∑ a, F a b : ℕ) : ℝ) + 1))) *
        ((Real.exp 1 * (((n * (d + 1) : ℕ) : ℝ) + 1)) *
          (∏ a, ∏ b, (Real.exp 1 * ((((d + 1) * F a b : ℕ) : ℝ) + 1))))) *
      ∑ X : Fin n → ι, ∑ Y : Fin n → ι,
        (#{σ : Cfg n (d + 1) | ∀ a b, Ncnt σ X Y a b = (d + 1) * F a b} : ℝ) := by
  set N : ι → ι → ℕ := fun a b => (d + 1) * F a b with hN
  set k : ι → ℕ := fun a => ∑ b, F a b with hk
  set l : ι → ℕ := fun b => ∑ a, F a b with hl
  have hksum : ∑ a, k a = n := hF
  have hlsum : ∑ b, l b = n := by rw [hl]; simp only; rw [Finset.sum_comm]; exact hF
  have hΔ : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hrowN : ∀ a, ∑ b, N a b = k a * (d + 1) := fun a => by
    simp only [hN, hk, ← Finset.mul_sum]; ring
  have hcolN : ∀ b, ∑ a, N a b = l b * (d + 1) := fun b => by
    simp only [hN, hl, ← Finset.mul_sum]; ring
  have hR : ∀ a, rowR N a / ((d : ℝ) + 1) = (k a : ℝ) := fun a => by
    unfold rowR; rw [← Nat.cast_sum, hrowN]; push_cast; field_simp
  have hC : ∀ b, colC N b / ((d : ℝ) + 1) = (l b : ℝ) := fun b => by
    unfold colC; rw [← Nat.cast_sum, hcolN]; push_cast; field_simp
  have hent : entExp n d N = -(∑ a, plog (k a) n) - ∑ b, plog (l b) n +
      (-∑ a, ∑ b, plog (N a b) (rowR N a) + ∑ b, plog (colC N b) ((n : ℝ) * ((d : ℝ) + 1))) := by
    unfold entExp; simp only [hR, hC]; ring
  have hX := card_X_ge k hksum
  have hY := card_X_ge l hlsum
  set Ak := univ.filter fun X : Fin n → ι => ∀ a, #{v | X v = a} = k a with hAk
  set Al := univ.filter fun Y : Fin n → ι => ∀ b, #{w | Y w = b} = l b with hAl
  set V := ((n * (d + 1)).factorial : ℝ) * Real.exp (-∑ a, ∑ b, plog (N a b) (rowR N a) +
    ∑ b, plog (colC N b) ((n : ℝ) * ((d : ℝ) + 1))) with hV
  set Pn := (Real.exp 1 * (((n * (d + 1) : ℕ) : ℝ) + 1)) *
    (∏ a, ∏ b, (Real.exp 1 * ((N a b : ℝ) + 1))) with hPn
  set S : (Fin n → ι) → (Fin n → ι) → ℝ := fun X Y =>
    (#{σ : Cfg n (d + 1) | ∀ a b, Ncnt σ X Y a b = N a b} : ℝ) with hS
  have hS0 : ∀ X Y, 0 ≤ S X Y := fun X Y => Nat.cast_nonneg _
  have hXY : (#Ak : ℝ) * ((#Al : ℝ) * V) ≤ Pn * ∑ X : Fin n → ι, ∑ Y : Fin n → ι, S X Y := by
    calc (#Ak : ℝ) * ((#Al : ℝ) * V) = ∑ X ∈ Ak, ∑ Y ∈ Al, V := by
          rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      _ ≤ ∑ X ∈ Ak, ∑ Y ∈ Al, Pn * S X Y := by
          refine Finset.sum_le_sum fun X hX => Finset.sum_le_sum fun Y hY => ?_
          have hX' := (Finset.mem_filter.1 hX).2
          have hY' := (Finset.mem_filter.1 hY).2
          exact card_sigma_ge X Y N (fun a => by rw [hrowN, hX' a])
            (fun b => by rw [hcolN, hY' b])
      _ ≤ ∑ X : Fin n → ι, ∑ Y : Fin n → ι, Pn * S X Y := by
          refine (Finset.sum_le_sum fun X _ => Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_univ Al) fun Y _ _ => by positivity).trans ?_
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Ak)
            fun X _ _ => Finset.sum_nonneg fun Y _ => by positivity
      _ = Pn * ∑ X : Fin n → ι, ∑ Y : Fin n → ι, S X Y := by
          rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]
  have hPk : 0 ≤ ∏ a, (Real.exp 1 * ((k a : ℝ) + 1)) := by positivity
  have hPl : 0 ≤ ∏ b, (Real.exp 1 * ((l b : ℝ) + 1)) := by positivity
  rw [hent, Real.exp_add, Real.exp_sub]
  calc ((n * (d + 1)).factorial : ℝ) * (Real.exp (-∑ a, plog (k a) n) /
        Real.exp (∑ b, plog (l b) n) * Real.exp (-∑ a, ∑ b, plog (N a b) (rowR N a) +
          ∑ b, plog (colC N b) ((n : ℝ) * ((d : ℝ) + 1))))
      = Real.exp (-∑ a, plog (k a) n) * (Real.exp (-∑ b, plog (l b) n) * V) := by
        rw [hV, Real.exp_neg (∑ b, plog (l b) n)]; ring
    _ ≤ ((∏ a, (Real.exp 1 * ((k a : ℝ) + 1))) * (#Ak : ℝ)) *
          (((∏ b, (Real.exp 1 * ((l b : ℝ) + 1))) * (#Al : ℝ)) * V) := by
        gcongr
    _ = (∏ a, (Real.exp 1 * ((k a : ℝ) + 1))) * (∏ b, (Real.exp 1 * ((l b : ℝ) + 1))) *
          ((#Ak : ℝ) * ((#Al : ℝ) * V)) := by ring
    _ ≤ (∏ a, (Real.exp 1 * ((k a : ℝ) + 1))) * (∏ b, (Real.exp 1 * ((l b : ℝ) + 1))) *
          (Pn * ∑ X : Fin n → ι, ∑ Y : Fin n → ι, S X Y) := by gcongr
    _ = _ := by rw [hPn]; ring

/-- The weight of the triples realizing `N`, summed over all triples, bounds the total. -/
theorem sum_weight_ge (T : ι → ι → ℝ) (hT : ∀ i j, 0 ≤ T i j) (N : ι → ι → ℕ) :
    (∑ X : Fin n → ι, ∑ Y : Fin n → ι,
      (#{σ : Cfg n (d + 1) | ∀ a b, Ncnt σ X Y a b = N a b} : ℝ)) * ∏ a, ∏ b, T a b ^ N a b ≤
      ∑ σ : Cfg n (d + 1), ∑ X : Fin n → ι, ∑ Y : Fin n → ι, ∏ s, T (X s.1) (Y (σ s).1) := by
  have hR : ∑ σ : Cfg n (d + 1), ∑ X : Fin n → ι, ∑ Y : Fin n → ι, ∏ s, T (X s.1) (Y (σ s).1) =
      ∑ X : Fin n → ι, ∑ Y : Fin n → ι, ∑ σ : Cfg n (d + 1), ∏ s, T (X s.1) (Y (σ s).1) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun X _ => Finset.sum_comm
  rw [hR, Finset.sum_mul]
  refine Finset.sum_le_sum fun X _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun Y _ => ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  calc ∑ σ ∈ univ.filter (fun σ : Cfg n (d + 1) => ∀ a b, Ncnt σ X Y a b = N a b),
        ∏ a, ∏ b, T a b ^ N a b
      = ∑ σ ∈ univ.filter (fun σ : Cfg n (d + 1) => ∀ a b, Ncnt σ X Y a b = N a b),
          ∏ s, T (X s.1) (Y (σ s).1) := by
        refine Finset.sum_congr rfl fun σ hσ => ?_
        rw [prod_T_eq]
        have h := (Finset.mem_filter.1 hσ).2
        simp only [h]
    _ ≤ ∑ σ : Cfg n (d + 1), ∏ s, T (X s.1) (Y (σ s).1) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun σ _ _ => Finset.prod_nonneg fun s _ => hT _ _

end

end Potts.Hardness.Ports.AsymSimple
