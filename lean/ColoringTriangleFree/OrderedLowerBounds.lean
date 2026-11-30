import ColoringTriangleFree.OrderedPressure

/-!
# Section 6 (general graphs): Lemma "Seven constraints and ten lower bounds"

For a vertex `v` of degree `Δ` and type `z`, `X ⊆ N_F(v)`, admissible `ε` and any `x₀`:

* `sum_Mvec_le`: every entry of `∑_{i ∈ X} 𝐌_{z,ε}(x, t_i, t̄_i, j_i)` is `≤ 0`;
* `sum_Vvec_le`: every entry of `∑_{i ∈ X} 𝐕_{z,ε,x₀}(x, t_i, t̄_i, j_i)` is `≤ |X| b*_v`;
* `sum_Lrow_le`: `∑_{i ∈ X} ℒ^{k/720}_{l,z,j_i}(x, t_i, t̄_i) ≤ |X| e₀ b*_v h_z(k/720)`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open scoped BigOperators ENNReal
open Finset
open ColoringFiveQuarters ColoringTriangleFree

namespace ColoringTriangleFree.OC

lemma tangY_nonneg (a : Fin 6) : 0 ≤ tangY a := by
  fin_cases a <;> simp [tangY] <;> norm_num

section Entries

variable (W : Witness) (z j : Fin 112) (ε x₀ x t tb : ℝ)

lemma Mvec_zero : W.Mvec z ε x t tb j 0 = W.PiLow x t tb j - W.p z.succ := by
  simp [Witness.Mvec]

lemma Mvec_succ (a : Fin 6) :
    W.Mvec z ε x t tb j a.succ = W.p z.castSucc - W.PiUp (tangY a) ε x t tb j := by
  simp [Witness.Mvec]

lemma Vvec_zero : W.Vvec z ε x₀ x t tb j 0 = W.B z.succ := by
  simp [Witness.Vvec]

lemma Vvec_left (a : Fin 6) :
    W.Vvec z ε x₀ x t tb j (Fin.succ (Fin.castAdd 3 a)) =
      W.B z.castSucc * (1 + (W.p z.castSucc - W.PiUp (tangY a) ε x t tb j) / QG) := by
  simp only [Witness.Vvec, Fin.cons_succ, Fin.append_left]

lemma Vvec_right (a : Fin 3) :
    W.Vvec z ε x₀ x t tb j (Fin.succ (Fin.natAdd 6 a)) =
      min (W.B z.castSucc)
        (Real.exp (-(x₀ * tangU a / (sG + x₀))) *
          ((1 + x₀ * tangU a / (sG + x₀)) * (sG + x) - x * psiFun (t / W.B j.succ))) := by
  simp only [Witness.Vvec, Fin.cons_succ, Fin.append_right]

end Entries

section LowerBounds

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {W : Witness} {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ}
  {b : V → ℝ} {typ : V → Fin 112}

/-- **Seven constraints**: every entry of `∑_{i ∈ X} 𝐌_{z,ε}` is at most `0`. -/
theorem sum_Mvec_le (hS : Setting W F Δ b typ) {v : V} (hv : F.degree v = Δ)
    {X : Finset V} (hX : X ⊆ F.neighborFinset v) {x : ℝ} (hx : x * (Δ : ℝ) = (X.card : ℝ))
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ (1 - x) * ellS) (a : Fin 7) :
    ∑ i ∈ X, W.Mvec (typ v) ε x (resDeg F Δ X i) (resDeg F Δ (F.neighborFinset v \ X) i)
      (typ i) a ≤ 0 := by
  have hcard : (0 : ℝ) ≤ (X.card : ℝ) := Nat.cast_nonneg _
  induction a using Fin.cases with
  | zero =>
    simp only [Mvec_zero]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have h1 := pressure_lower hS hv hX hx
    have h2 := mul_le_mul_of_nonneg_left (hS.htyp v).2 hcard
    linarith
  | succ a =>
    simp only [Mvec_succ]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have h1 := pressure_upper hS hv hX hx hε0 hε1 (tangY_nonneg a)
    have h2 := mul_le_mul_of_nonneg_left (hS.htyp v).1 hcard
    linarith

/-- The tangent of the convex function `u ↦ Q e^{-u/Q}` at `p`. -/
lemma B_tangent (p u : ℝ) :
    QG * Real.exp (-p / QG) * (1 + (p - u) / QG) ≤ QG * Real.exp (-u / QG) := by
  have hQ := QG_pos
  have h1 : Real.exp (-u / QG) = Real.exp (-p / QG) * Real.exp ((p - u) / QG) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h1]
  have h2 := Real.add_one_le_exp ((p - u) / QG)
  have h3 : 0 ≤ QG * Real.exp (-p / QG) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h2 h3]

/-- `D_v(X) ≥ e^{-λ}[(1 + λ)(s + x) - (x/|X|) ∑_{i ∈ X} ψ(t_i/b_i)]`, multiplied by `|X|`. -/
lemma subsetThreshold_ge (hS : Setting W F Δ b typ) (X : Finset V) {x : ℝ}
    (hx : x * (Δ : ℝ) = (X.card : ℝ)) (lam : ℝ) :
    Real.exp (-lam) * ((X.card : ℝ) * ((1 + lam) * (sG + x)) -
        x * ∑ i ∈ X, psiFun (resDeg F Δ X i / b i)) ≤
      (X.card : ℝ) * subsetThreshold sG F Δ b X := by
  have hΔ := hS.Δpos
  have hs := sG_pos
  have hx0 : 0 ≤ x := by
    have h : 0 ≤ x * (Δ : ℝ) := by rw [hx]; positivity
    exact nonneg_of_mul_nonneg_left h hΔ
  have hcard : (0 : ℝ) ≤ (X.card : ℝ) := Nat.cast_nonneg _
  have hsum : ∑ i ∈ X, psiFun (((F.neighborFinset i ∩ X).card : ℝ) / ((Δ : ℝ) * b i)) =
      ∑ i ∈ X, psiFun (resDeg F Δ X i / b i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold resDeg
    rw [div_div]
  unfold subsetThreshold
  rw [hsum]
  set P : ℝ := ∑ i ∈ X, psiFun (resDeg F Δ X i / b i) with hP
  have hden : sG * (Δ : ℝ) + (X.card : ℝ) = (Δ : ℝ) * (sG + x) := by rw [← hx]; ring
  have hsx : 0 < sG + x := by linarith
  set u : ℝ := 1 / (sG * (Δ : ℝ) + (X.card : ℝ)) * P with hu
  have hexp : Real.exp (-lam) * (1 + lam - u) ≤ Real.exp (-u) := by
    have h1 : Real.exp (-u) = Real.exp (-lam) * Real.exp (lam - u) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have := Real.add_one_le_exp (lam - u)
    linarith
  have e1 : -(1 / (sG * (Δ : ℝ) + (X.card : ℝ))) * P = -u := by rw [hu]; ring
  rw [e1, ← hx]
  have e2 : x * (Δ : ℝ) / (Δ : ℝ) = x := by field_simp
  rw [e2]
  have hu2 : (sG + x) * u * (Δ : ℝ) = P := by
    rw [hu, hden]; field_simp
  have h3 : x * (Δ : ℝ) * ((sG + x) * (Real.exp (-lam) * (1 + lam - u))) ≤
      x * (Δ : ℝ) * ((sG + x) * Real.exp (-u)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp hsx.le) (by positivity)
  have e3 : x * (Δ : ℝ) * ((sG + x) * (Real.exp (-lam) * (1 + lam - u))) =
      Real.exp (-lam) * (x * (Δ : ℝ) * ((1 + lam) * (sG + x)) - x * ((sG + x) * u * (Δ : ℝ))) := by
    ring
  rw [e3, hu2] at h3
  exact h3

/-- **Ten lower bounds**: every entry of `∑_{i ∈ X} 𝐕_{z,ε,x₀}` is at most `|X| b*_v`. -/
theorem sum_Vvec_le (hS : Setting W F Δ b typ) {v : V} (hv : F.degree v = Δ)
    {X : Finset V} (hX : X ⊆ F.neighborFinset v) {x : ℝ} (hx : x * (Δ : ℝ) = (X.card : ℝ))
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ (1 - x) * ellS) (x₀ : ℝ)
    (a : Fin 10) :
    ∑ i ∈ X, W.Vvec (typ v) ε x₀ x (resDeg F Δ X i) (resDeg F Δ (F.neighborFinset v \ X) i)
      (typ i) a ≤ (X.card : ℝ) * bStar W F Δ b typ v := by
  have hΔ := hS.Δpos
  have hcard : (0 : ℝ) ≤ (X.card : ℝ) := Nat.cast_nonneg _
  have hx0 : 0 ≤ x := by
    have h : 0 ≤ x * (Δ : ℝ) := by rw [hx]; positivity
    exact nonneg_of_mul_nonneg_left h hΔ
  have hQ := QG_pos
  induction a using Fin.cases with
  | zero =>
    simp only [Vvec_zero]
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hS.B_succ_le_bStar v) hcard
  | succ a' =>
    refine Fin.addCases (m := 6) (n := 3) (fun a => ?_) (fun a => ?_) a'
    · -- the tangent bounds
      simp only [Vvec_left]
      have h1 := pressure_upper hS hv hX hx hε0 hε1 (tangY_nonneg a)
      have hBpos := B_pos W (typ v).castSucc
      have hsum : ∑ i ∈ X, W.B (typ v).castSucc * (1 + (W.p (typ v).castSucc -
          W.PiUp (tangY a) ε x (resDeg F Δ X i) (resDeg F Δ (F.neighborFinset v \ X) i) (typ i)) /
            QG) =
          W.B (typ v).castSucc * ((X.card : ℝ) + ((X.card : ℝ) * W.p (typ v).castSucc -
            ∑ i ∈ X, W.PiUp (tangY a) ε x (resDeg F Δ X i)
              (resDeg F Δ (F.neighborFinset v \ X) i) (typ i)) / QG) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib,
          Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one]
      rw [hsum]
      have h2 : W.B (typ v).castSucc * ((X.card : ℝ) + ((X.card : ℝ) * W.p (typ v).castSucc -
            ∑ i ∈ X, W.PiUp (tangY a) ε x (resDeg F Δ X i)
              (resDeg F Δ (F.neighborFinset v \ X) i) (typ i)) / QG) ≤
          W.B (typ v).castSucc * ((X.card : ℝ) + ((X.card : ℝ) * W.p (typ v).castSucc -
            (X.card : ℝ) * PiMap F Δ b v) / QG) := by
        refine mul_le_mul_of_nonneg_left ?_ hBpos.le
        have := div_le_div_of_nonneg_right
          (show (X.card : ℝ) * W.p (typ v).castSucc -
            ∑ i ∈ X, W.PiUp (tangY a) ε x (resDeg F Δ X i)
              (resDeg F Δ (F.neighborFinset v \ X) i) (typ i) ≤
            (X.card : ℝ) * W.p (typ v).castSucc - (X.card : ℝ) * PiMap F Δ b v by linarith) hQ.le
        linarith
      have h3 : W.B (typ v).castSucc * (1 + (W.p (typ v).castSucc - PiMap F Δ b v) / QG) ≤ b v := by
        rw [hS.b_eq v]
        unfold Witness.B
        exact B_tangent _ _
      have h4 := mul_le_mul_of_nonneg_left (h3.trans (hS.b_le_bStar v)) hcard
      have e : W.B (typ v).castSucc * ((X.card : ℝ) + ((X.card : ℝ) * W.p (typ v).castSucc -
            (X.card : ℝ) * PiMap F Δ b v) / QG) =
          (X.card : ℝ) * (W.B (typ v).castSucc *
            (1 + (W.p (typ v).castSucc - PiMap F Δ b v) / QG)) := by ring
      linarith
    · -- the subset bounds
      simp only [Vvec_right]
      set lam : ℝ := x₀ * tangU a / (sG + x₀) with hlam
      have hmin := hS.min_subsetThreshold_le_bStar hv hX
      -- each term is at most `B_z`
      have hA : ∑ i ∈ X, min (W.B (typ v).castSucc)
          (Real.exp (-lam) * ((1 + lam) * (sG + x) -
            x * psiFun (resDeg F Δ X i / W.B (typ i).succ))) ≤
          (X.card : ℝ) * W.B (typ v).castSucc := by
        have := Finset.sum_le_sum (s := X) (fun i _ => min_le_left (W.B (typ v).castSucc)
          (Real.exp (-lam) * ((1 + lam) * (sG + x) -
            x * psiFun (resDeg F Δ X i / W.B (typ i).succ))))
        rw [Finset.sum_const, nsmul_eq_mul] at this
        exact this
      -- the sum is at most `|X| D_v(X)`
      have hB : ∑ i ∈ X, min (W.B (typ v).castSucc)
          (Real.exp (-lam) * ((1 + lam) * (sG + x) -
            x * psiFun (resDeg F Δ X i / W.B (typ i).succ))) ≤
          (X.card : ℝ) * subsetThreshold sG F Δ b X := by
        have h1 : ∑ i ∈ X, min (W.B (typ v).castSucc)
            (Real.exp (-lam) * ((1 + lam) * (sG + x) -
              x * psiFun (resDeg F Δ X i / W.B (typ i).succ))) ≤
            ∑ i ∈ X, Real.exp (-lam) * ((1 + lam) * (sG + x) -
              x * psiFun (resDeg F Δ X i / b i)) := by
          refine Finset.sum_le_sum fun i _ => (min_le_right _ _).trans ?_
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          have hmono : psiFun (resDeg F Δ X i / b i) ≤
              psiFun (resDeg F Δ X i / W.B (typ i).succ) := by
            refine psiFun_mono (div_nonneg (resDeg_nonneg F Δ X i) (hS.b_pos i).le) ?_
            exact div_le_div_of_nonneg_left (resDeg_nonneg F Δ X i) (B_pos W _)
              (hS.B_succ_le_b i)
          have := mul_le_mul_of_nonneg_left hmono hx0
          linarith
        have h2 : ∑ i ∈ X, Real.exp (-lam) * ((1 + lam) * (sG + x) -
              x * psiFun (resDeg F Δ X i / b i)) =
            Real.exp (-lam) * ((X.card : ℝ) * ((1 + lam) * (sG + x)) -
              x * ∑ i ∈ X, psiFun (resDeg F Δ X i / b i)) := by
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
            ← Finset.mul_sum]
        rw [h2] at h1
        exact h1.trans (subsetThreshold_ge hS X hx lam)
      have hC : ∑ i ∈ X, min (W.B (typ v).castSucc)
          (Real.exp (-lam) * ((1 + lam) * (sG + x) -
            x * psiFun (resDeg F Δ X i / W.B (typ i).succ))) ≤
          (X.card : ℝ) * min (W.B (typ v).castSucc) (subsetThreshold sG F Δ b X) := by
        rcases le_total (W.B (typ v).castSucc) (subsetThreshold sG F Δ b X) with h | h
        · rw [min_eq_left h]; exact hA
        · rw [min_eq_right h]; exact hB
      exact hC.trans (mul_le_mul_of_nonneg_left hmin hcard)

/-- `ε_l` is admissible for every `x ≤ (l+1)/720`. -/
lemma epsSlab_admissible (l : Fin 720) {x : ℝ} (hx : x ≤ ((l : ℝ) + 1) / 720) :
    0 ≤ epsSlab l ∧ epsSlab l ≤ (1 - x) * ellS := by
  have hl := ellS_pos
  have hl1 : ((l : ℝ) + 1) / 720 ≤ 1 := by
    rw [div_le_one (by norm_num)]
    have : (l : ℕ) + 1 ≤ 720 := l.2
    exact_mod_cast this
  unfold epsSlab
  refine ⟨mul_nonneg (by linarith) hl.le, ?_⟩
  exact mul_le_mul_of_nonneg_right (by linarith) hl.le

/-- The sum over `X` of the row `ℒ^{k/720}_{l,z,j_i}` is at most `|X| e₀ b*_v h_z(k/720)`. -/
theorem sum_Lrow_le (hS : Setting W F Δ b typ) {v : V} (hv : F.degree v = Δ)
    {X : Finset V} (hX : X ⊆ F.neighborFinset v) {x : ℝ} (hx : x * (Δ : ℝ) = (X.card : ℝ))
    (l : Fin 720) (hxl : x ≤ ((l : ℝ) + 1) / 720) (k : Fin 721) :
    ∑ i ∈ X, W.Lrow l (typ v) (typ i) k x (resDeg F Δ X i)
      (resDeg F Δ (F.neighborFinset v \ X) i) ≤
      (X.card : ℝ) * (e0G * bStar W F Δ b typ v * W.h (typ v) ((k : ℝ) / 720)) := by
  obtain ⟨hε0, hε1⟩ := epsSlab_admissible l hxl
  have he0 := e0G_pos
  unfold Witness.Lrow
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm,
    Finset.sum_comm (s := X) (t := (Finset.univ : Finset (Fin 7)))]
  simp_rw [← Finset.mul_sum]
  have hV : ∑ a : Fin 10, W.w (typ v) k a * ∑ i ∈ X, W.Vvec (typ v) (epsSlab l) ((k : ℝ) / 720) x
        (resDeg F Δ X i) (resDeg F Δ (F.neighborFinset v \ X) i) (typ i) a ≤
      ∑ a : Fin 10, W.w (typ v) k a * ((X.card : ℝ) * bStar W F Δ b typ v) :=
    Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
      (sum_Vvec_le hS hv hX hx hε0 hε1 _ a) (W.w_nonneg _ _ _)
  have hM : ∑ a : Fin 7, W.m (typ v) k a * ∑ i ∈ X, W.Mvec (typ v) (epsSlab l) x
        (resDeg F Δ X i) (resDeg F Δ (F.neighborFinset v \ X) i) (typ i) a ≤ 0 :=
    Finset.sum_nonpos fun a _ => mul_nonpos_of_nonneg_of_nonpos (W.m_nonneg _ _ _)
      (sum_Mvec_le hS hv hX hx hε0 hε1 a)
  rw [← Finset.sum_mul, W.w_sum] at hV
  have h1 := mul_le_mul_of_nonneg_left hV he0.le
  have e : e0G * (W.h (typ v) ((k : ℝ) / 720) * ((X.card : ℝ) * bStar W F Δ b typ v)) =
      (X.card : ℝ) * (e0G * bStar W F Δ b typ v * W.h (typ v) ((k : ℝ) / 720)) := by ring
  linarith

end LowerBounds

end ColoringTriangleFree.OC
