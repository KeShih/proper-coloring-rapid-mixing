import ReportFlow

/-!
# A polynomial loss along the reporting schedule

Combine the bound linear in the number of factors with the inverse-time
bound before applying a single polynomial integrating factor.
-/

open Set
noncomputable section
namespace Rising.Flow

theorem polynomial_bound {V L : ℝ → ℝ} {m C : ℝ} {k : ℕ}
    (hm : 0 ≤ m) (hk : 2*C ≤ (k:ℝ) + 1)
    (hc : ContinuousOn V (Icc 0 1))
    (hv : ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ V t)
    (hd : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt V (-L t) t)
    (h₁ : ∀ t ∈ Ioo (0:ℝ) 1, L t ≤ C*m*V t)
    (h₂ : ∀ t ∈ Ioo (0:ℝ) 1, t*L t ≤ C*V t) :
    V 0 ≤ (1+m)^(k+1)*V 1 := by
  let W := fun t : ℝ => (1+m*t)^(k+1)*V t
  have hw : ContinuousOn W (Icc 0 1) := by
    exact (show Continuous (fun t : ℝ => (1+m*t)^(k+1)) by fun_prop).continuousOn.mul hc
  have hpos (t : ℝ) (ht : t ∈ interior (Icc (0:ℝ) 1)) :
      ∃ d : ℝ, HasDerivAt W d t ∧ 0 ≤ d := by
    rw [interior_Icc] at ht
    have h₀ : HasDerivAt (fun u => 1+m*u) m t := by
      simpa using ((hasDerivAt_id' t).const_mul m).const_add 1
    have hh := (h₀.pow (k+1)).mul (hd t ht)
    refine ⟨_,hh,?_⟩
    simp only [Pi.pow_apply,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
    have hh₁ : 0 ≤ ((k:ℝ)+1)*m*V t-(1+m*t)*L t := by
      linarith only [h₁ t ht,mul_le_mul_of_nonneg_left (h₂ t ht) hm,
        mul_le_mul_of_nonneg_right hk (mul_nonneg hm (hv t ht))]
    have ht₀ := ht.1
    have hh₂ := mul_nonneg (by positivity : 0 ≤ (1+m*t)^k) hh₁
    rw [pow_succ]
    linarith only [hh₂]
  have hmono : MonotoneOn W (Icc (0:ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hw
    · intro t ht
      obtain ⟨d,hh,_⟩ := hpos t ht
      exact hh.differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨d,hh,hp⟩ := hpos t ht
      rwa [hh.deriv]
  simpa [W] using hmono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one

end Rising.Flow
end
