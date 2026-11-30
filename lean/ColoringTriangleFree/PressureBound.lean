import ColoringTriangleFree.PressureCutoff

/-!
# Theorem P (pressure bound)

`pressure_bound : PressureBound` — the statement of `GeneralDefs.lean`.

The proof follows Steps 0-5 of the paper (Theorem "Pressure bound"):

* `PressureCalculus`: the functions `u, w, z` of `r` and the integration lemma;
* `PressureTilt`: the tilted sums and the centring estimate (Step 1);
* `PressureCov`, `PressureVar`: covariance and variance estimates, near convexity
  (Steps 2 and 3);
* `PressureEnds`, `PressureCore`: derivatives in `r`, endpoint estimates and the logarithmic
  estimate (Step 4);
* `PressureCutoff` and this file: the selection `Γ`, the choice of constants, the Lipschitz
  cutoff and the conclusion (Step 5).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open scoped BigOperators
open Finset
open ColoringFiveQuarters

namespace ColoringTriangleFree

section Arith

/-- The contradiction between the logarithmic estimate and the support condition. -/
private lemma supp_arith {M Z P E δ Δr : ℝ} (hM : 0 < M) (hZ : 0 < Z) (hP : 0 ≤ P)
    (hδ : 0 < δ) (hΔ : 0 < Δr) (hE : E ≤ δ ^ 2 / 8) (hMs : M < 2 * Δr / δ)
    (h : M * Z * Real.exp (-(P / M + E)) ≤ (M * Real.exp (-(1 / M) * P) - δ * Δr / 2) * Z) :
    False := by
  set x : ℝ := Real.exp (-(P / M)) with hx
  have hx0 : 0 < x := Real.exp_pos _
  have hx1 : x ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg hP hM.le))
  have hexp : Real.exp (-(P / M + E)) = x * Real.exp (-E) := by
    rw [hx, ← Real.exp_add]; congr 1; ring
  have hexp2 : Real.exp (-(1 / M) * P) = x := by
    rw [hx]; congr 1; ring
  have hE1 : 1 - δ ^ 2 / 8 ≤ Real.exp (-E) := by linarith [Real.add_one_le_exp (-E)]
  rw [hexp, hexp2] at h
  have h1 : M * (x * Real.exp (-E)) ≤ M * x - δ * Δr / 2 := by
    have h' : (M * (x * Real.exp (-E))) * Z ≤ (M * x - δ * Δr / 2) * Z := by
      have e : (M * (x * Real.exp (-E))) * Z = M * Z * (x * Real.exp (-E)) := by ring
      rw [e]; exact h
    exact le_of_mul_le_mul_right h' hZ
  have h2 : M * x * (1 - δ ^ 2 / 8) ≤ M * (x * Real.exp (-E)) := by
    have := mul_le_mul_of_nonneg_left hE1 (mul_nonneg hM.le hx0.le)
    linarith
  have h3 : M * x * (δ ^ 2 / 8) ≤ M * (δ ^ 2 / 8) :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hM.le hx1) (by positivity)
  have h4 : M * (δ ^ 2 / 8) < δ * Δr / 4 := by
    have h5 : M * δ < 2 * Δr := by rwa [lt_div_iff₀ hδ] at hMs
    nlinarith [mul_lt_mul_of_pos_right h5 hδ]
  have h6 := mul_pos hδ hΔ
  nlinarith

/-- For large `M` the output threshold is below the deterministic bound `M - k`. -/
private lemma large_M_arith {M k P δ Δr : ℝ} (hk0 : 0 ≤ k) (hkΔ : k ≤ Δr) (hkM : k ≤ M)
    (hkP : k ≤ P) (hδ : 0 < δ) (hΔ : 0 < Δr) (hM : 2 * Δr / δ ≤ M) :
    M * Real.exp (-(1 / M) * P) ≤ M - k + δ * Δr / 2 := by
  have hMpos : 0 < M := lt_of_lt_of_le (by positivity) hM
  have hδM : 2 * Δr ≤ δ * M := by
    rw [div_le_iff₀ hδ] at hM; linarith
  set t : ℝ := k / M with ht
  have ht0 : 0 ≤ t := div_nonneg hk0 hMpos.le
  have h1 : Real.exp (-(1 / M) * P) ≤ Real.exp (-t) := by
    refine Real.exp_le_exp.mpr ?_
    have e : -(1 / M) * P = -(P / M) := by ring
    rw [e, ht]
    exact neg_le_neg (div_le_div_of_nonneg_right hkP hMpos.le)
  have h2 : Real.exp (-t) * (1 + t) ≤ 1 := by
    have h3 : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    have h4 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
    exact (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le).trans_eq h4
  set c : ℝ := δ * Δr / 2 with hc
  have hcM : k ^ 2 ≤ c * M := by
    have h5 : Δr ^ 2 ≤ c * M := by rw [hc]; nlinarith
    have h6 : k ^ 2 ≤ Δr ^ 2 := pow_le_pow_left₀ hk0 hkΔ 2
    linarith
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hpos : 0 ≤ M - k + c := by linarith
  have h7 : M ≤ (M - k + c) * (1 + t) := by
    have e : (M - k + c) * (1 + t) = ((M - k + c) * (M + k)) / M := by
      rw [ht]; field_simp
    rw [e, le_div_iff₀ hMpos]
    nlinarith [mul_nonneg hc0 hk0]
  have hexp0 : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
  calc M * Real.exp (-(1 / M) * P) ≤ M * Real.exp (-t) :=
        mul_le_mul_of_nonneg_left h1 hMpos.le
    _ ≤ (M - k + c) * (1 + t) * Real.exp (-t) := mul_le_mul_of_nonneg_right h7 hexp0
    _ = (M - k + c) * (Real.exp (-t) * (1 + t)) := by ring
    _ ≤ (M - k + c) * 1 := mul_le_mul_of_nonneg_left h2 hpos
    _ = M - k + c := mul_one _

end Arith

section Final

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma pressureY_eq (F : SimpleGraph V) [DecidableRel F.Adj] (Δ : ℕ) (X : Finset V)
    (b : V → ℝ) (ℓ : V → V → ℝ) (i : V) :
    pressureY F Δ X b ℓ i =
      ∑ j ∈ X, if F.Adj i j then ℓ i j / ((Δ : ℝ) * b j) else 0 := by
  unfold pressureY
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp only [Finset.mem_inter, Finset.mem_filter, SimpleGraph.mem_neighborFinset]

lemma pressureY_nonneg {K bmin : ℝ} (hK : 0 < K) (hbmin : 0 < bmin)
    (F : SimpleGraph V) [DecidableRel F.Adj] (Δ : ℕ) (X : Finset V)
    (b : V → ℝ) (ℓ : V → V → ℝ) (hb : ∀ j ∈ X, bmin ≤ b j)
    (hℓ : ∀ i ∈ X, ∀ j ∈ X, F.Adj i j → K⁻¹ ≤ ℓ i j ∧ ℓ i j ≤ K ∧ ℓ i j * ℓ j i = 1)
    {i : V} (hi : i ∈ X) : 0 ≤ pressureY F Δ X b ℓ i := by
  rw [pressureY_eq]
  refine Finset.sum_nonneg fun j hj => ?_
  split_ifs with hij
  · have h1 : 0 < ℓ i j := lt_of_lt_of_le (inv_pos.mpr hK) (hℓ i hi j hj hij).1
    have h2 : 0 ≤ b j := le_trans hbmin.le (hb j hj)
    exact div_nonneg h1.le (mul_nonneg (Nat.cast_nonneg _) h2)
  · exact le_rfl

lemma pressureY_le {K bmin : ℝ} (hK : 0 < K) (hbmin : 0 < bmin)
    (F : SimpleGraph V) [DecidableRel F.Adj] (Δ : ℕ) (hΔ : (0 : ℝ) < (Δ : ℝ))
    (hdeg : ∀ v, F.degree v ≤ Δ) (X : Finset V)
    (b : V → ℝ) (ℓ : V → V → ℝ) (hb : ∀ j ∈ X, bmin ≤ b j)
    (hℓ : ∀ i ∈ X, ∀ j ∈ X, F.Adj i j → K⁻¹ ≤ ℓ i j ∧ ℓ i j ≤ K ∧ ℓ i j * ℓ j i = 1)
    {i : V} (hi : i ∈ X) : pressureY F Δ X b ℓ i ≤ K / bmin := by
  unfold pressureY
  have hΔb : 0 < (Δ : ℝ) * bmin := mul_pos hΔ hbmin
  have hterm : ∀ j ∈ X ∩ F.neighborFinset i,
      ℓ i j / ((Δ : ℝ) * b j) ≤ K / ((Δ : ℝ) * bmin) := by
    intro j hj
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hj
    have h1 := (hℓ i hi j hj.1 hj.2).2.1
    have h2 : (Δ : ℝ) * bmin ≤ (Δ : ℝ) * b j := mul_le_mul_of_nonneg_left (hb j hj.1) hΔ.le
    calc ℓ i j / ((Δ : ℝ) * b j) ≤ K / ((Δ : ℝ) * b j) :=
          div_le_div_of_nonneg_right h1 (le_trans hΔb.le h2)
      _ ≤ K / ((Δ : ℝ) * bmin) := div_le_div_of_nonneg_left hK.le hΔb h2
  have hcard : ((X ∩ F.neighborFinset i).card : ℝ) ≤ (Δ : ℝ) := by
    have h1 : (X ∩ F.neighborFinset i).card ≤ (F.neighborFinset i).card :=
      Finset.card_le_card Finset.inter_subset_right
    rw [SimpleGraph.card_neighborFinset_eq_degree] at h1
    exact_mod_cast h1.trans (hdeg i)
  calc ∑ j ∈ X ∩ F.neighborFinset i, ℓ i j / ((Δ : ℝ) * b j)
      ≤ ∑ _j ∈ X ∩ F.neighborFinset i, K / ((Δ : ℝ) * bmin) := Finset.sum_le_sum hterm
    _ = ((X ∩ F.neighborFinset i).card : ℝ) * (K / ((Δ : ℝ) * bmin)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Δ : ℝ) * (K / ((Δ : ℝ) * bmin)) :=
        mul_le_mul_of_nonneg_right hcard (div_nonneg hK.le hΔb.le)
    _ = K / bmin := by
        field_simp

/-- **Supported functions have large energy** (Steps 0-4 and the first half of Step 5):
if `M < 2Δ/δ` and `f` vanishes where `a_v ≥ B - δΔ/2`, then `ϰ₀ Δ ‖f‖² ≤ D(f)`. -/
theorem pressure_supported {s bmin C₀ K δ : ℝ} (hs : 0 < s) (hbmin : 0 < bmin)
    (hC₀ : 0 ≤ C₀) (hK : 1 ≤ K) (hδ : 0 < δ) {ε α ϰ₀ : ℝ} (hε : 0 < ε)
    (hεY : ε * (1 + K / bmin) ≤ 1 / 4) (hα : 0 < α) (hϰ₀ : 0 < ϰ₀)
    (F : SimpleGraph V) [DecidableRel F.Adj] (Δ q : ℕ) (hΔs : 2 ≤ s * (Δ : ℝ))
    (hsmall : ε * (4 * (1 + K / bmin) ^ 2 + 2 * (1 + K / bmin) + 1 / s) +
      etaErr s ε ((1 + K / bmin) / ε) (K / bmin) K C₀ ϰ₀ α Δ / 2 ≤ δ ^ 2 / 8)
    (hdeg : ∀ v, F.degree v ≤ Δ) (hq : (1 + s) * (Δ : ℝ) ≤ (q : ℝ))
    (v : V) (X : Finset V) (hX : X ⊆ F.neighborFinset v) (b : V → ℝ) (ℓ : V → V → ℝ)
    (hb : ∀ j ∈ X, bmin ≤ b j ∧ Admissible F (unifList q) Δ j (b j) C₀)
    (hℓ : ∀ i ∈ X, ∀ j ∈ X, F.Adj i j → K⁻¹ ≤ ℓ i j ∧ ℓ i j ≤ K ∧ ℓ i j * ℓ j i = 1)
    (hM : pressureM F q v X < 2 * (Δ : ℝ) / δ)
    (f : (V → ℕ) → ℝ)
    (hf : ∀ σ ∈ Ω F (unifList q),
      pressureM F q v X * Real.exp (-(1 / pressureM F q v X) *
        ∑ i ∈ X, psiFun (pressureY F Δ X b ℓ i)) - δ * (Δ : ℝ) / 2 ≤
        (availCard F (unifList q) σ v : ℝ) → f σ = 0) :
    ϰ₀ * (Δ : ℝ) * finNormSq (Ω F (unifList q)) f ≤
      finInner (Ω F (unifList q)) f (Lop F (unifList q) f) := by
  classical
  by_contra hcon
  push Not at hcon
  have hK0 : 0 < K := by linarith
  have hΔpos : (0 : ℝ) < (Δ : ℝ) := by
    by_contra hc
    push Not at hc
    nlinarith
  have hD0 : 0 ≤ finInner (Ω F (unifList q)) f (Lop F (unifList q) f) := by
    rw [finInner_Lop_eq_sum_normSq]
    exact Finset.sum_nonneg fun i _ => finNormSq_nonneg _ _
  have hZ0 : 0 ≤ finNormSq (Ω F (unifList q)) f := finNormSq_nonneg _ _
  have hZpos : 0 < finNormSq (Ω F (unifList q)) f := by
    rcases hZ0.eq_or_lt with h0 | h0
    · rw [← h0, mul_zero] at hcon
      linarith
    · exact h0
  have hdegr : (F.degree v : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hdeg v
  have hΔq : (Δ : ℝ) ≤ (q : ℝ) := by nlinarith
  have hdegq : F.degree v ≤ q := by exact_mod_cast hdegr.trans hΔq
  obtain ⟨Γ, hΓinv, hΓcard, hΓfree⟩ := exists_Gamma F q v X hX hdegq
  have hMnreal : ((q - F.degree v + X.card : ℕ) : ℝ) = pressureM F q v X := by
    unfold pressureM
    push_cast [Nat.cast_sub hdegq]
    ring
  have hk : X.card ≤ Δ := by
    have h1 := Finset.card_le_card hX
    rw [SimpleGraph.card_neighborFinset_eq_degree] at h1
    exact h1.trans (hdeg v)
  have hY₀ : 0 ≤ K / bmin := div_nonneg hK0.le hbmin.le
  have hLcard : ∀ w : V, (F.degree w : ℝ) + s * (Δ : ℝ) ≤ ((unifList q w).card : ℝ) := by
    intro w
    have h1 : (F.degree w : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hdeg w
    show _ ≤ ((Finset.range q).card : ℝ)
    rw [Finset.card_range]
    nlinarith
  have hbj : ∀ j ∈ X, bmin ≤ b j := fun j hj => (hb j hj).1
  have hDX : ∑ i ∈ X, finNormSq (Ω F (unifList q)) (Qv F (unifList q) i f) ≤
      finInner (Ω F (unifList q)) f (Lop F (unifList q) f) := by
    rw [finInner_Lop_eq_sum_normSq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ X)
      (fun i _ _ => finNormSq_nonneg _ _)
  have hPS : PSetup F (unifList q) Δ v X Γ f (pressureY F Δ X b ℓ) b ℓ s (K / bmin) K C₀ ϰ₀
      (q - F.degree v + X.card) :=
    { hs := hs
      hY₀ := hY₀
      hK := hK0.le
      hC₀ := hC₀
      hϰ := hϰ₀.le
      hΔ := hΔs
      hk := hk
      hav := fun σ _ i _ => availCard_ge_s0 (mul_nonneg hs.le hΔpos.le) hLcard σ i
      hΓinv := fun σ _ i hi b' _ => hΓinv σ i hi b'
      hΓcard := fun σ _ => hΓcard σ
      hΓfree := fun σ _ c hc habs => hΓfree σ c hc habs
      hMk := by
        rw [hMnreal]
        unfold pressureM
        nlinarith
      hy0 := fun i hi => pressureY_nonneg hK0 hbmin F Δ X b ℓ hbj hℓ hi
      hyY := fun i hi => pressureY_le hK0 hbmin F Δ hΔpos hdeg X b ℓ hbj hℓ hi
      hydef := fun i _ => pressureY_eq F Δ X b ℓ i
      hb := fun j hj => lt_of_lt_of_le hbmin (hbj j hj)
      hℓ := fun i hi j hj hij =>
        ⟨lt_of_lt_of_le (inv_pos.mpr hK0) (hℓ i hi j hj hij).1, (hℓ i hi j hj hij).2.1,
          (hℓ i hi j hj hij).2.2⟩
      hadm := fun j hj => by
        have h1 := (hb j hj).2 f
        have h2 : finInner (Ω F (unifList q)) f (Lop F (unifList q) f) / (Δ : ℝ) ≤
            ϰ₀ * finNormSq (Ω F (unifList q)) f := by
          rw [div_le_iff₀ hΔpos]
          linarith
        have h3 : C₀ * (finInner (Ω F (unifList q)) f (Lop F (unifList q) f) / (Δ : ℝ) +
            finNormSq (Ω F (unifList q)) f / (Δ : ℝ) ^ 2) ≤
            C₀ * (ϰ₀ * finNormSq (Ω F (unifList q)) f +
              finNormSq (Ω F (unifList q)) f / (Δ : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) hC₀
        have e : C₀ * (ϰ₀ * finNormSq (Ω F (unifList q)) f +
              finNormSq (Ω F (unifList q)) f / (Δ : ℝ) ^ 2) =
            C₀ * (ϰ₀ + 1 / (Δ : ℝ) ^ 2) * finNormSq (Ω F (unifList q)) f := by ring
        exact (h1.trans h3).trans_eq e
      hD := hDX.trans hcon.le
      hZ := hZpos }
  have hcore := hPS.core hε hεY hα
  rw [hMnreal] at hcore
  -- upper bound from the support
  have hub : finE (Ω F (unifList q)) (fun σ => (availCard F (unifList q) σ v : ℝ) * f σ ^ 2) ≤
      (pressureM F q v X * Real.exp (-(1 / pressureM F q v X) *
        ∑ i ∈ X, psiFun (pressureY F Δ X b ℓ i)) - δ * (Δ : ℝ) / 2) *
        finNormSq (Ω F (unifList q)) f := by
    rw [finNormSq_eq_finE_sq, ← finE_smul]
    refine finE_mono _ fun σ hσ => ?_
    by_cases hfσ : f σ = 0
    · rw [hfσ]; simp
    · have h1 : (availCard F (unifList q) σ v : ℝ) <
          pressureM F q v X * Real.exp (-(1 / pressureM F q v X) *
            ∑ i ∈ X, psiFun (pressureY F Δ X b ℓ i)) - δ * (Δ : ℝ) / 2 := by
        by_contra hge
        push Not at hge
        exact hfσ (hf σ hσ hge)
      exact mul_le_mul_of_nonneg_right h1.le (sq_nonneg _)
  have hMpos : 0 < pressureM F q v X := by
    rw [← hMnreal]
    have h1 := hPS.hMk
    have h2 : (0 : ℝ) ≤ (X.card : ℝ) := Nat.cast_nonneg _
    linarith
  have hPnn : 0 ≤ ∑ i ∈ X, psiFun (pressureY F Δ X b ℓ i) :=
    Finset.sum_nonneg fun i hi =>
      le_trans zero_le_one (psiFun_ge_one (pressureY_nonneg hK0 hbmin F Δ X b ℓ hbj hℓ hi))
  refine supp_arith hMpos hZpos hPnn hδ hΔpos hsmall hM ?_
  have e : -((∑ i ∈ X, psiFun (pressureY F Δ X b ℓ i)) / pressureM F q v X +
        (ε * (4 * (1 + K / bmin) ^ 2 + 2 * (1 + K / bmin) + 1 / s) +
          etaErr s ε ((1 + K / bmin) / ε) (K / bmin) K C₀ ϰ₀ α Δ / 2)) =
      -((∑ i ∈ X, psiFun (pressureY F Δ X b ℓ i)) / pressureM F q v X +
        ε * (4 * (1 + K / bmin) ^ 2 + 2 * (1 + K / bmin) + 1 / s) +
          etaErr s ε ((1 + K / bmin) / ε) (K / bmin) K C₀ ϰ₀ α Δ / 2) := by ring
  rw [e]
  exact hcore.trans hub

end Final

/-- **Theorem P (pressure bound).** -/
theorem pressure_bound.{u} : PressureBound.{u} := by
  intro s bmin C₀ K δ hs hs1 hbmin hC₀ hK hδ
  have hK0 : 0 < K := by linarith
  have hY₀ : 0 ≤ K / bmin := div_nonneg hK0.le hbmin.le
  obtain ⟨ε, α, ϰ₀, N, hε, hεY, hα, hϰ₀, hsmall⟩ :=
    exists_params (tol := δ ^ 2 / 8) hs hY₀ hK0.le hC₀ (by positivity)
  refine ⟨max N (max ⌈2 / s⌉₊ ⌈4 / δ⌉₊), 2 / ϰ₀ + 32 / (δ ^ 2 * ϰ₀), ?_⟩
  intro V _ _ F _ Δ q hΔ hdeg hq v X hX b ℓ hb hℓ
  have hN : N ≤ Δ := le_trans (le_max_left _ _) hΔ
  have h2s : 2 ≤ s * (Δ : ℝ) := by
    have h1 : ⌈2 / s⌉₊ ≤ Δ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hΔ
    have h2 : 2 / s ≤ (Δ : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast h1)
    rw [div_le_iff₀ hs] at h2
    linarith
  have h4δ : 4 ≤ δ * (Δ : ℝ) := by
    have h1 : ⌈4 / δ⌉₊ ≤ Δ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hΔ
    have h2 : 4 / δ ≤ (Δ : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast h1)
    rw [div_le_iff₀ hδ] at h2
    linarith
  have hΔpos : (0 : ℝ) < (Δ : ℝ) := by
    by_contra hc
    push Not at hc
    nlinarith
  unfold Admissible
  intro g
  have hthr : 1 + pressureOut F Δ q v X b ℓ δ * (Δ : ℝ) =
      1 + pressureM F q v X * Real.exp (-(1 / pressureM F q v X) *
        ∑ i ∈ X, psiFun (pressureY F Δ X b ℓ i)) - δ * (Δ : ℝ) := by
    unfold pressureOut
    field_simp
    ring
  rw [hthr]
  have hD0 : 0 ≤ finInner (Ω F (unifList q)) g (Lop F (unifList q) g) := by
    rw [finInner_Lop_eq_sum_normSq]
    exact Finset.sum_nonneg fun i _ => finNormSq_nonneg _ _
  have hZ0 : 0 ≤ finNormSq (Ω F (unifList q)) g := finNormSq_nonneg _ _
  have hDΔ : 0 ≤ finInner (Ω F (unifList q)) g (Lop F (unifList q) g) / (Δ : ℝ) :=
    div_nonneg hD0 hΔpos.le
  have hZΔ : 0 ≤ finNormSq (Ω F (unifList q)) g / (Δ : ℝ) ^ 2 :=
    div_nonneg hZ0 (sq_nonneg _)
  have hc1 : 0 ≤ 2 / ϰ₀ := by positivity
  have hc2 : 0 ≤ 32 / (δ ^ 2 * ϰ₀) := by positivity
  by_cases hM : pressureM F q v X < 2 * (Δ : ℝ) / δ
  · -- the main case
    have hw : 0 < δ * (Δ : ℝ) / 2 - 1 := by linarith
    have hcut := cutoff_admissible F (unifList q) Δ v
      (T := 1 + pressureM F q v X * Real.exp (-(1 / pressureM F q v X) *
        ∑ i ∈ X, psiFun (pressureY F Δ X b ℓ i)) - δ * (Δ : ℝ))
      (w := δ * (Δ : ℝ) / 2 - 1) (κ := ϰ₀) hw hϰ₀ hΔpos (hdeg v)
      (fun f hf => pressure_supported hs hbmin hC₀ hK hδ hε hεY hα hϰ₀ F Δ q h2s
        (hsmall Δ hN) hdeg hq v X hX b ℓ hb hℓ hM f
        (fun σ hσ hle => hf σ hσ (by linarith))) g
    refine hcut.trans ?_
    -- constants
    have hw4 : δ * (Δ : ℝ) / 4 ≤ δ * (Δ : ℝ) / 2 - 1 := by linarith
    have hδΔ4 : 0 < δ * (Δ : ℝ) / 4 := by positivity
    have hwsq : (δ * (Δ : ℝ) / 4) ^ 2 ≤ (δ * (Δ : ℝ) / 2 - 1) ^ 2 :=
      pow_le_pow_left₀ hδΔ4.le hw4 2
    have h2w : 2 / (δ * (Δ : ℝ) / 2 - 1) ^ 2 ≤ 2 / (δ * (Δ : ℝ) / 4) ^ 2 :=
      div_le_div_of_nonneg_left zero_le_two (by positivity) hwsq
    have h3 : (Δ : ℝ) * (2 / (δ * (Δ : ℝ) / 2 - 1) ^ 2) * finNormSq (Ω F (unifList q)) g ≤
        (Δ : ℝ) * (2 / (δ * (Δ : ℝ) / 4) ^ 2) * finNormSq (Ω F (unifList q)) g :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2w hΔpos.le) hZ0
    have h4 : (1 / (ϰ₀ * (Δ : ℝ))) *
          (2 * finInner (Ω F (unifList q)) g (Lop F (unifList q) g) +
            (Δ : ℝ) * (2 / (δ * (Δ : ℝ) / 2 - 1) ^ 2) * finNormSq (Ω F (unifList q)) g) ≤
        (1 / (ϰ₀ * (Δ : ℝ))) *
          (2 * finInner (Ω F (unifList q)) g (Lop F (unifList q) g) +
            (Δ : ℝ) * (2 / (δ * (Δ : ℝ) / 4) ^ 2) * finNormSq (Ω F (unifList q)) g) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h5 : (1 / (ϰ₀ * (Δ : ℝ))) *
          (2 * finInner (Ω F (unifList q)) g (Lop F (unifList q) g) +
            (Δ : ℝ) * (2 / (δ * (Δ : ℝ) / 4) ^ 2) * finNormSq (Ω F (unifList q)) g) =
        (2 / ϰ₀) * (finInner (Ω F (unifList q)) g (Lop F (unifList q) g) / (Δ : ℝ)) +
          (32 / (δ ^ 2 * ϰ₀)) * (finNormSq (Ω F (unifList q)) g / (Δ : ℝ) ^ 2) := by
      field_simp
      ring
    have h6 := mul_nonneg hc1 hZΔ
    have h7 := mul_nonneg hc2 hDΔ
    have h8 : (2 / ϰ₀ + 32 / (δ ^ 2 * ϰ₀)) *
          (finInner (Ω F (unifList q)) g (Lop F (unifList q) g) / (Δ : ℝ) +
            finNormSq (Ω F (unifList q)) g / (Δ : ℝ) ^ 2) =
        (2 / ϰ₀) * (finInner (Ω F (unifList q)) g (Lop F (unifList q) g) / (Δ : ℝ)) +
          (32 / (δ ^ 2 * ϰ₀)) * (finNormSq (Ω F (unifList q)) g / (Δ : ℝ) ^ 2) +
          ((2 / ϰ₀) * (finNormSq (Ω F (unifList q)) g / (Δ : ℝ) ^ 2) +
            (32 / (δ ^ 2 * ϰ₀)) *
              (finInner (Ω F (unifList q)) g (Lop F (unifList q) g) / (Δ : ℝ))) := by ring
    rw [h8]
    linarith
  · -- large `M`: the event is empty
    push Not at hM
    have hdegr : (F.degree v : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hdeg v
    have hΔq : (Δ : ℝ) ≤ (q : ℝ) := by nlinarith
    have hdegq : F.degree v ≤ q := by exact_mod_cast hdegr.trans hΔq
    have hkdeg : X.card ≤ F.degree v := by
      have h1 := Finset.card_le_card hX
      rwa [SimpleGraph.card_neighborFinset_eq_degree] at h1
    have hkΔ : (X.card : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hkdeg.trans (hdeg v)
    have hbj : ∀ j ∈ X, bmin ≤ b j := fun j hj => (hb j hj).1
    have hkP : (X.card : ℝ) ≤ ∑ i ∈ X, psiFun (pressureY F Δ X b ℓ i) := by
      calc (X.card : ℝ) = ∑ _i ∈ X, (1 : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ _ := Finset.sum_le_sum fun i hi =>
            psiFun_ge_one (pressureY_nonneg hK0 hbmin F Δ X b ℓ hbj hℓ hi)
    have hMk : pressureM F q v X - (X.card : ℝ) = (q : ℝ) - (F.degree v : ℝ) := by
      unfold pressureM; ring
    have hkM : (X.card : ℝ) ≤ pressureM F q v X := by
      have : (F.degree v : ℝ) ≤ (q : ℝ) := hdegr.trans hΔq
      linarith
    have hB := large_M_arith (M := pressureM F q v X) (k := (X.card : ℝ))
      (P := ∑ i ∈ X, psiFun (pressureY F Δ X b ℓ i)) (Nat.cast_nonneg _) hkΔ hkM hkP hδ
      hΔpos hM
    have hav : ∀ σ : V → ℕ, (q : ℝ) - (F.degree v : ℝ) ≤
        (availCard F (unifList q) σ v : ℝ) := by
      intro σ
      have h1 := availCard_ge_sub_degree F (unifList q) σ v
      have h2 : (unifList q v).card = q := Finset.card_range q
      rw [h2] at h1
      have h3 : ((q - F.degree v : ℕ) : ℝ) ≤ (availCard F (unifList q) σ v : ℝ) := by
        exact_mod_cast h1
      rw [Nat.cast_sub hdegq] at h3
      exact h3
    have hzero : finE (Ω F (unifList q)) (fun σ =>
        if (availCard F (unifList q) σ v : ℝ) <
          1 + pressureM F q v X * Real.exp (-(1 / pressureM F q v X) *
            ∑ i ∈ X, psiFun (pressureY F Δ X b ℓ i)) - δ * (Δ : ℝ) then (g σ) ^ 2 else 0) ≤
        finE (Ω F (unifList q)) (fun _ => (0 : ℝ)) := by
      refine finE_mono _ fun σ _ => ?_
      have hnot : ¬ ((availCard F (unifList q) σ v : ℝ) <
          1 + pressureM F q v X * Real.exp (-(1 / pressureM F q v X) *
            ∑ i ∈ X, psiFun (pressureY F Δ X b ℓ i)) - δ * (Δ : ℝ)) := by
        have := hav σ
        intro hlt
        linarith
      rw [if_neg hnot]
    have hzero' : finE (Ω F (unifList q)) (fun _ => (0 : ℝ)) = 0 := by
      unfold finE; simp
    rw [hzero'] at hzero
    exact hzero.trans (mul_nonneg (add_nonneg hc1 hc2) (add_nonneg hDΔ hZΔ))

end ColoringTriangleFree
