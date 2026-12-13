import Potts.Hardness.Ports.AsymSimpleAux5

/-! # Simplicity under the regular tilt, part 6: the lower type bound `typeSum_ge`

01 (3), lower half: rounding an allowed table `Q` to a count table `Δ F` with `Σ F = n`
(so that the vertex counts are integers), the triples with this joint count carry
`(nΔ)! · exp(n Φ_T(F/n))` up to polynomial factors; continuity of `Φ_T` then gives
`Σ_{σ,X,Y} ∏ T ≥ (nΔ)! · e^{n(Φ_T(Q) - η)}` for large `n`.
-/

open Finset Filter Topology
open scoped Classical

namespace Potts.Hardness.Ports.AsymSimple

open Potts.Hardness Potts.Hardness.Ports

noncomputable section

variable {ι : Type*} [Fintype ι] {n d : ℕ}

/-- Assignments with prescribed class sizes: `exp(-Σ plog(k_a, n)) ≤ ∏ e(k_a + 1) · #`. -/
theorem card_X_ge (k : ι → ℕ) (hk : ∑ a, k a = n) :
    Real.exp (-∑ a, plog (k a) (n : ℝ)) ≤
      (∏ a, (Real.exp 1 * ((k a : ℝ) + 1))) *
        (#{X : Fin n → ι | ∀ a, #{v | X v = a} = k a} : ℝ) := by
  obtain ⟨X₀, hX₀⟩ := exists_fun_card_fiber (α := Fin n) k (by rw [hk, Fintype.card_fin])
  have h1 := card_fiber_ge X₀
  have hc : ∀ a, Fintype.card {t // X₀ t = a} = k a := fun a => by
    rw [Fintype.card_subtype, hX₀]
  simp only [hc, Fintype.card_fin] at h1
  have hset : (univ.filter fun X : Fin n → ι => ∀ a, #{v | X v = a} = #{v | X₀ v = a}) =
      univ.filter fun X : Fin n → ι => ∀ a, #{v | X v = a} = k a := by
    ext X; simp [hX₀]
  rw [hset] at h1
  have h2 := multinom_lower k
  rw [hk] at h2
  have h1' : (n.factorial : ℝ) ≤ ((∏ a, (k a).factorial : ℕ) : ℝ) *
      (#{X : Fin n → ι | ∀ a, #{v | X v = a} = k a} : ℝ) := by exact_mod_cast h1
  have hf : (0 : ℝ) < n.factorial := by positivity
  have hE := Real.exp_pos (∑ a, plog (k a) (n : ℝ))
  have key : (n.factorial : ℝ) ≤ (n.factorial : ℝ) * (∏ a, (Real.exp 1 * ((k a : ℝ) + 1))) *
      Real.exp (∑ a, plog (k a) (n : ℝ)) *
        (#{X : Fin n → ι | ∀ a, #{v | X v = a} = k a} : ℝ) :=
    h1'.trans (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _))
  rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ hE]
  have : (n.factorial : ℝ) * 1 ≤ (n.factorial : ℝ) * ((∏ a, (Real.exp 1 * ((k a : ℝ) + 1))) *
      (#{X : Fin n → ι | ∀ a, #{v | X v = a} = k a} : ℝ) *
        Real.exp (∑ a, plog (k a) (n : ℝ))) := by
    rw [mul_one]; calc _ ≤ _ := key
      _ = _ := by ring
  exact le_of_mul_le_mul_left this hf

/-- Matchings realizing `N` for fixed `X`, `Y` with matching class sizes:
`(nΔ)! · exp(-Σ plog(N_ab, R_a) + Σ plog(C_b, nΔ)) ≤ e(nΔ + 1) ∏ e(N_ab + 1) · #`. -/
theorem card_sigma_ge (X Y : Fin n → ι) (N : ι → ι → ℕ)
    (hrow : ∀ a, ∑ b, N a b = #{v | X v = a} * (d + 1))
    (hcol : ∀ b, ∑ a, N a b = #{w | Y w = b} * (d + 1)) :
    ((n * (d + 1)).factorial : ℝ) * Real.exp (-∑ a, ∑ b, plog (N a b) (rowR N a) +
        ∑ b, plog (colC N b) ((n : ℝ) * ((d : ℝ) + 1))) ≤
      (Real.exp 1 * (((n * (d + 1) : ℕ) : ℝ) + 1)) * (∏ a, ∏ b, (Real.exp 1 * ((N a b : ℝ) + 1))) *
        (#{σ : Cfg n (d + 1) | ∀ a b, Ncnt σ X Y a b = N a b} : ℝ) := by
  set Xs : Fin n × Fin (d + 1) → ι := fun s => X s.1
  set Ys : Fin n × Fin (d + 1) → ι := fun r => Y r.1
  have hXs : ∀ a, #{s | Xs s = a} = #{v | X v = a} * (d + 1) := fun a => card_stub_class X a
  have hYs : ∀ b, #{s | Ys s = b} = #{w | Y w = b} * (d + 1) := fun b => card_stub_class Y b
  obtain ⟨σ₀, hσ₀⟩ := exists_perm_joint Xs Ys N (fun a => by rw [hrow, hXs])
    (fun b => by rw [hcol, hYs])
  have h1 := card_perm_joint_ge Xs Ys σ₀
  have hc1 : ∀ a, Fintype.card {t // Xs t = a} = ∑ b, N a b := fun a => by
    rw [Fintype.card_subtype, hXs, hrow]
  have hc2 : ∀ b, Fintype.card {t // Ys t = b} = ∑ a, N a b := fun b => by
    rw [Fintype.card_subtype, hYs, hcol]
  have hc3 : ∀ p : ι × ι, Fintype.card {t // (Xs t, Ys (σ₀ t)) = p} = N p.1 p.2 := by
    rintro ⟨a, b⟩
    rw [Fintype.card_subtype, ← hσ₀ a b]
    congr 1; ext s; simp [Prod.ext_iff]
  simp only [hc1, hc2, hc3] at h1
  have hset : (univ.filter fun σ : Equiv.Perm (Fin n × Fin (d + 1)) => ∀ a b,
      #{s | Xs s = a ∧ Ys (σ s) = b} = #{s | Xs s = a ∧ Ys (σ₀ s) = b}) =
      univ.filter fun σ : Cfg n (d + 1) => ∀ a b, Ncnt σ X Y a b = N a b := by
    ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact forall_congr' fun a => forall_congr' fun b => by rw [hσ₀ a b]; rfl
  rw [hset, Fintype.prod_prod_type] at h1
  -- `h1 : ∏ R_a! ∏ C_b! ≤ ∏ N_ab! · #`
  set S := (#{σ : Cfg n (d + 1) | ∀ a b, Ncnt σ X Y a b = N a b} : ℝ) with hSdef
  have h1' : (∏ a, ((∑ b, N a b).factorial : ℝ)) * (∏ b, ((∑ a, N a b).factorial : ℝ)) ≤
      (∏ a, ∏ b, ((N a b).factorial : ℝ)) * S := by
    have h1'' : (∏ a, (∑ b, N a b).factorial) * (∏ b, (∑ a, N a b).factorial) ≤
        (∏ a, ∏ b, (N a b).factorial) *
          #{σ : Cfg n (d + 1) | ∀ a b, Ncnt σ X Y a b = N a b} := h1
    rw [hSdef]; exact_mod_cast h1''
  -- row multinomials
  have hrowm : ∀ a, ∏ b, ((N a b).factorial : ℝ) ≤ ((∑ b, N a b).factorial : ℝ) *
      (∏ b, (Real.exp 1 * ((N a b : ℝ) + 1))) * Real.exp (∑ b, plog (N a b) (rowR N a)) := by
    intro a
    have h := multinom_lower (fun b => N a b)
    have hR : (((∑ b, N a b : ℕ)) : ℝ) = rowR N a := by unfold rowR; push_cast; rfl
    rw [hR] at h
    push_cast at h ⊢
    exact h
  have hprodN : ∏ a, ∏ b, ((N a b).factorial : ℝ) ≤
      (∏ a, ((∑ b, N a b).factorial : ℝ)) * (∏ a, ∏ b, (Real.exp 1 * ((N a b : ℝ) + 1))) *
        Real.exp (∑ a, ∑ b, plog (N a b) (rowR N a)) := by
    rw [Real.exp_sum, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod (fun a _ => by positivity) fun a _ => hrowm a
  -- column multinomial
  have hsumC : ∑ b, ∑ a, N a b = n * (d + 1) := by
    simp_rw [hcol, ← Finset.sum_mul, sum_card_fiber, Fintype.card_fin]
  have hcolm := multinom_upper (fun b => ∑ a, N a b)
  simp only [hsumC] at hcolm
  have hC : ∀ b, (((∑ a, N a b : ℕ)) : ℝ) = colC N b := fun b => by
    unfold colC; push_cast; rfl
  simp only [hC] at hcolm
  push_cast at hcolm
  -- combine
  have hRpos : (0 : ℝ) < ∏ a, ((∑ b, N a b).factorial : ℝ) := by positivity
  have hstep : (∏ b, ((∑ a, N a b).factorial : ℝ)) ≤
      (∏ a, ∏ b, (Real.exp 1 * ((N a b : ℝ) + 1))) *
        Real.exp (∑ a, ∑ b, plog (N a b) (rowR N a)) * S := by
    have := h1'.trans (mul_le_mul_of_nonneg_right hprodN (by positivity))
    have h2 : (∏ a, ((∑ b, N a b).factorial : ℝ)) * (∏ b, ((∑ a, N a b).factorial : ℝ)) ≤
        (∏ a, ((∑ b, N a b).factorial : ℝ)) * ((∏ a, ∏ b, (Real.exp 1 * ((N a b : ℝ) + 1))) *
          Real.exp (∑ a, ∑ b, plog (N a b) (rowR N a)) * S) := by
      calc _ ≤ _ := this
        _ = _ := by ring
    exact le_of_mul_le_mul_left h2 hRpos
  have hE1 := Real.exp_pos (∑ a, ∑ b, plog (N a b) (rowR N a))
  rw [Real.exp_add, Real.exp_neg]
  calc ((n * (d + 1)).factorial : ℝ) * ((Real.exp (∑ a, ∑ b, plog (N a b) (rowR N a)))⁻¹ *
        Real.exp (∑ b, plog (colC N b) ((n : ℝ) * ((d : ℝ) + 1))))
      ≤ (Real.exp 1 * (((n * (d + 1) : ℕ) : ℝ) + 1) * (∏ b, ((∑ a, N a b).factorial : ℝ)) *
          Real.exp (-∑ b, plog (colC N b) ((n : ℝ) * ((d : ℝ) + 1)))) *
          ((Real.exp (∑ a, ∑ b, plog (N a b) (rowR N a)))⁻¹ *
            Real.exp (∑ b, plog (colC N b) ((n : ℝ) * ((d : ℝ) + 1)))) := by
        gcongr
        push_cast
        exact hcolm
    _ = Real.exp 1 * (((n * (d + 1) : ℕ) : ℝ) + 1) * (∏ b, ((∑ a, N a b).factorial : ℝ)) *
          (Real.exp (∑ a, ∑ b, plog (N a b) (rowR N a)))⁻¹ := by
        rw [Real.exp_neg]
        field_simp
    _ ≤ Real.exp 1 * (((n * (d + 1) : ℕ) : ℝ) + 1) * ((∏ a, ∏ b, (Real.exp 1 * ((N a b : ℝ) + 1))) *
          Real.exp (∑ a, ∑ b, plog (N a b) (rowR N a)) * S) *
          (Real.exp (∑ a, ∑ b, plog (N a b) (rowR N a)))⁻¹ := by
        gcongr
    _ = _ := by
        field_simp

end

end Potts.Hardness.Ports.AsymSimple
