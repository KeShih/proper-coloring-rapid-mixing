import NoSpare.Basic

/-! # From exponential contraction to an explicit mixing budget -/

open Finset ColoringFiveQuarters

namespace NoSpare

/-- The warm-start prefactor is the reciprocal stationary mass of the
initial state. The exponent controls a squared error. -/
theorem weighted_exp_bound {Z W γ η x : ℝ} {t : ℕ}
    (hZ : 0 < Z) (hW : 0 < W) (hγ : 0 < γ) (hη : 0 < η)
    (ht : (Real.log (Z / W) + 2 * Real.log (1 / η)) / γ ≤ (t : ℝ))
    (hx : W * x^2 ≤ Real.exp (-(γ*t)) * Z) : |x| ≤ η := by
  have htime := (div_le_iff₀ hγ).mp ht
  rw [one_div, Real.log_inv] at htime
  have h : Real.exp (-(γ*t)) * (Z / W) ≤ η ^ 2 := by
    calc
      _ = Real.exp (-(γ*t) + Real.log (Z / W)) := by
        rw [Real.exp_add, Real.exp_log (div_pos hZ hW)]
      _ ≤ Real.exp (2 * Real.log η) := Real.exp_le_exp.mpr (by linarith)
      _ = η ^ 2 := by rw [two_mul, Real.exp_add, Real.exp_log hη, sq]
  have hx' : x ^ 2 ≤ η ^ 2 := by
    refine le_trans ?_ h
    rw [← mul_div_assoc, le_div_iff₀ hW, mul_comm]
    exact hx
  exact le_of_sq_le_sq (by simpa only [sq_abs] using hx') hη.le

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {A : V → Finset ℕ} {p : ℕ} {a : ℝ}

/-- The all-blank start has warm-start prefactor at most `((p+1)/a)^n`. -/
theorem log_Z_div_wt_le (hA : ∀ v, A v ⊆ range p) (ha : 0 < a) (ha' : a ≤ 1)
    (x : V → ℕ) :
    Real.log (Z G A p a / wt p a x) ≤
      (Fintype.card V : ℝ) * Real.log (((p : ℝ) + 1) / a) := by
  have hcard : (Ω G (fullList A p)).card ≤ (p + 1)^Fintype.card V := by
    have hsub : Ω G (fullList A p) ⊆ Fintype.piFinset (fullList A p) :=
      fun y hy => Fintype.mem_piFinset.mpr ((mem_Ω_iff ..).mp hy).1
    have hle : ∀ v, (fullList A p v).card ≤ p + 1 := fun v => by
      rw [card_fullList hA]
      have := card_le_card (hA v)
      simp only [card_range] at this
      omega
    calc
      _ ≤ (Fintype.piFinset (fullList A p)).card := card_le_card hsub
      _ = ∏ v, (fullList A p v).card := Fintype.card_piFinset _
      _ ≤ ∏ _v : V, (p + 1) := prod_le_prod' fun v _ => hle v
      _ = _ := by simp
  have hZ : Z G A p a ≤ ((p : ℝ) + 1)^Fintype.card V := by
    calc
      _ ≤ ∑ _y ∈ Ω G (fullList A p), (1 : ℝ) :=
        sum_le_sum fun _ _ => pow_le_one₀ ha.le ha'
      _ = ((Ω G (fullList A p)).card : ℝ) := by simp
      _ ≤ _ := by exact_mod_cast hcard
  have hwt : a ^ Fintype.card V ≤ wt p a x :=
    pow_le_pow_of_le_one ha.le ha' (card_le_univ _)
  rw [← Real.log_pow]
  refine Real.log_le_log (div_pos (Z_pos G A p ha) (wt_pos ha p x)) ?_
  rw [div_pow]
  exact div_le_div₀ (by positivity) hZ (by positivity) hwt

end NoSpare
