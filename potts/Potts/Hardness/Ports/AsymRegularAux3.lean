import Potts.Hardness.Ports.AsymRegularAux2

/-!
# Layer (ii), §4: the regular port estimate from the diagonal terminal ratios

`regular_port_estimate_of_diag` derives the conclusion of `regular_port_estimate`
(PORTS.md §4; 02 (4)–(5)) from the diagonal instances `s = t` of the terminal-ratio
statement 02 (3) (`deficient_terminal_ratios`), taken as a hypothesis, together with the
repeated-endpoint bound `prob_repeatedEnds_le`.

Proof outline (all sums over configurations `σ` and tuples `e`):
* `Y / Den → 0`, where `Y = Σ_{D_m} Σ_{s,τ} E(s,τ)²` and `Den = Σ_{D_m} Z_H²` (`tendsto_Y`,
  by `dErr_sq` and linearity);
* the bad mass is at most `Y/δ² + Σ_{¬D_m} Z_G²` (`bad_le`), the second term is at most
  `2 C(m,2)/n` times the total `(nΔ)^m Σ_σ Z_G²` (`prob_repeatedEnds_le`), and the total is
  at least `(b/2)² (Den - Y/δ²) ≥ (b²/8) Den` once `Y ≤ δ² Den / 2` (`good_ge`);
* so the ratio is at most `8/(b²δ²) · Y/Den + 2 C(m,2)/n → 0` (`ratio_le`).
-/

open Finset Filter Topology
open scoped Classical

namespace Potts.Hardness.Ports.AsymRegular

noncomputable section

variable {q d m : ℕ} {B : ℝ}

theorem den_pos (hq : 2 ≤ q) (hB0 : 0 ≤ B) {n : ℕ} (hmn : m ≤ n) :
    0 < ∑ σ : Cfg n (d + 1), ∑ e : Fin m → Fin n × Fin (d + 1),
      (if DistinctEnds σ e then defZ q B σ e ^ 2 else 0) := by
  set e0 : Fin m → Fin n × Fin (d + 1) := fun u => (Fin.castLE hmn u, 0) with he0
  have hD : DistinctEnds (1 : Cfg n (d + 1)) e0 := by
    constructor
    · intro u u' huu
      simpa [portL, he0, Fin.ext_iff] using huu
    · intro u u' huu
      simpa [portR, he0, Fin.ext_iff] using huu
  have hnn : ∀ (σ : Cfg n (d + 1)) (e : Fin m → Fin n × Fin (d + 1)),
      0 ≤ (if DistinctEnds σ e then defZ q B σ e ^ 2 else 0 : ℝ) := by
    intro σ e; split_ifs <;> positivity
  calc (0 : ℝ) < (if DistinctEnds (1 : Cfg n (d + 1)) e0 then defZ q B 1 e0 ^ 2 else 0) := by
        rw [if_pos hD]; exact pow_pos (defZ_pos hq hB0 _ _) 2
    _ ≤ ∑ e : Fin m → Fin n × Fin (d + 1),
          (if DistinctEnds (1 : Cfg n (d + 1)) e then defZ q B 1 e ^ 2 else 0) :=
        Finset.single_le_sum (f := fun e => (if DistinctEnds (1 : Cfg n (d + 1)) e then
          defZ q B 1 e ^ 2 else 0)) (fun e _ => hnn 1 e) (mem_univ e0)
    _ ≤ _ := Finset.single_le_sum (f := fun σ : Cfg n (d + 1) =>
          ∑ e : Fin m → Fin n × Fin (d + 1), (if DistinctEnds σ e then defZ q B σ e ^ 2 else 0))
          (fun σ _ => Finset.sum_nonneg fun e _ => hnn σ e) (mem_univ (1 : Cfg n (d + 1)))

theorem Y_eq (F : FinitePhases q) (n : ℕ) :
    (∑ σ : Cfg n (d + 1), ∑ e : Fin m → Fin n × Fin (d + 1),
      if DistinctEnds σ e then
        ∑ s, ∑ τ : Fin m → Fin q × Fin q, dErr F B σ e s τ ^ 2 else 0) =
    ∑ s, ∑ τ : Fin m → Fin q × Fin q,
      ((∑ σ : Cfg n (d + 1), ∑ e : Fin m → Fin n × Fin (d + 1),
          if DistinctEnds σ e then tF F B σ e s s τ τ else 0) -
        2 * F.rTerm s τ * ∑ τ' : Fin m → Fin q × Fin q,
          (∑ σ : Cfg n (d + 1), ∑ e : Fin m → Fin n × Fin (d + 1),
            if DistinctEnds σ e then tF F B σ e s s τ τ' else 0)) := by
  rw [sum_ite_finsum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [sum_ite_finsum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp_rw [dErr_sq F _ _ s τ]
  rw [sum_ite_sub_const_mul, sum_ite_finsum_comm]

/-- 02 (3) on the diagonal gives `Σ_{D_m} Σ E² / Σ_{D_m} Z_H² → 0`. -/
theorem tendsto_Y (F : FinitePhases q)
    (hT : ∀ (s : Fin F.N) (τ τ' : Fin m → Fin q × Fin q),
      Tendsto (fun n : ℕ =>
        (∑ σ : Cfg n (d + 1), ∑ e : Fin m → Fin n × Fin (d + 1),
          if DistinctEnds σ e then tF F B σ e s s τ τ' else 0) /
        (∑ σ : Cfg n (d + 1), ∑ e : Fin m → Fin n × Fin (d + 1),
          if DistinctEnds σ e then defZ q B σ e ^ 2 else 0)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ =>
      (∑ σ : Cfg n (d + 1), ∑ e : Fin m → Fin n × Fin (d + 1),
        if DistinctEnds σ e then
          ∑ s, ∑ τ : Fin m → Fin q × Fin q, dErr F B σ e s τ ^ 2 else 0) /
      (∑ σ : Cfg n (d + 1), ∑ e : Fin m → Fin n × Fin (d + 1),
          if DistinctEnds σ e then defZ q B σ e ^ 2 else 0)) atTop (𝓝 0) := by
  have hlim := tendsto_finsetSum (univ : Finset (Fin F.N)) fun s _ =>
    tendsto_finsetSum (univ : Finset (Fin m → Fin q × Fin q)) fun τ _ =>
      (hT s τ τ).sub ((tendsto_finsetSum (univ : Finset (Fin m → Fin q × Fin q))
        fun τ' _ => hT s τ τ').const_mul (2 * F.rTerm s τ))
  simp only [Finset.sum_const_zero, mul_zero, sub_zero] at hlim
  refine hlim.congr fun n => ?_
  rw [Y_eq F n]
  simp only [sub_div, mul_div_assoc, Finset.sum_div]

/-- The finite-`n` bound: ratio `≤ 8/(b²δ²) · Y/Den + 2 C(m,2)/n` once `Y/Den ≤ δ²/2`. -/
theorem ratio_le (F : FinitePhases q) (hq : 2 ≤ q) (hB0 : 0 ≤ B) (hB1 : B ≤ 1)
    (hN : 0 < F.N) {b δ ε : ℝ} (hb : 0 < b) (hbc : ∀ s, b ≤ F.c B s ^ m) (hδ : 0 < δ)
    (hδ1 : (F.N : ℝ) * ((q : ℝ) * q) ^ m * δ ≤ b / 2)
    (hδ2 : 2 * δ * F.N * (1 + ((q : ℝ) * q) ^ m / b) / b ≤ ε)
    {n : ℕ} (hn : 1 ≤ n) (hmn : m ≤ n)
    (hYD : (∑ σ : Cfg n (d + 1), ∑ e : Fin m → Fin n × Fin (d + 1),
        if DistinctEnds σ e then
          ∑ s, ∑ τ : Fin m → Fin q × Fin q, dErr F B σ e s τ ^ 2 else 0) /
      (∑ σ : Cfg n (d + 1), ∑ e : Fin m → Fin n × Fin (d + 1),
          if DistinctEnds σ e then defZ q B σ e ^ 2 else 0) ≤ δ ^ 2 / 2) :
    (∑ σ : Cfg n (d + 1), ∑ e : Fin m → Fin n × Fin (d + 1),
        if PortGood F B ε σ e then 0 else cfgZ q B σ ^ 2) /
      (((n : ℝ) * (d + 1)) ^ m * tilt2 q B (fun _ : Cfg n (d + 1) => True)) ≤
    8 / (b ^ 2 * δ ^ 2) *
      ((∑ σ : Cfg n (d + 1), ∑ e : Fin m → Fin n × Fin (d + 1),
        if DistinctEnds σ e then
          ∑ s, ∑ τ : Fin m → Fin q × Fin q, dErr F B σ e s τ ^ 2 else 0) /
      (∑ σ : Cfg n (d + 1), ∑ e : Fin m → Fin n × Fin (d + 1),
          if DistinctEnds σ e then defZ q B σ e ^ 2 else 0)) + 2 * (m.choose 2 : ℝ) / n := by
  set Y := ∑ σ : Cfg n (d + 1), ∑ e : Fin m → Fin n × Fin (d + 1),
        if DistinctEnds σ e then
          ∑ s, ∑ τ : Fin m → Fin q × Fin q, dErr F B σ e s τ ^ 2 else 0 with hY
  set Den := ∑ σ : Cfg n (d + 1), ∑ e : Fin m → Fin n × Fin (d + 1),
          if DistinctEnds σ e then defZ q B σ e ^ 2 else 0 with hDen
  set Bad := ∑ σ : Cfg n (d + 1), ∑ e : Fin m → Fin n × Fin (d + 1),
        if PortGood F B ε σ e then 0 else cfgZ q B σ ^ 2 with hBad
  set ND := ∑ σ : Cfg n (d + 1), ∑ e : Fin m → Fin n × Fin (d + 1),
        if DistinctEnds σ e then 0 else cfgZ q B σ ^ 2 with hND
  set Tot := ((n : ℝ) * (d + 1)) ^ m * tilt2 q B (fun _ : Cfg n (d + 1) => True) with hTot
  set C := 2 * (m.choose 2 : ℝ) / n with hC
  clear_value Y Den Bad ND Tot C
  have hDen0 : 0 < Den := hDen ▸ den_pos hq hB0 hmn
  have hY0 : 0 ≤ Y := hY ▸ Finset.sum_nonneg fun σ _ => Finset.sum_nonneg fun e _ => by
    split_ifs <;> positivity
  have hYle : Y ≤ δ ^ 2 / 2 * Den := by rwa [div_le_iff₀ hDen0] at hYD
  have hTot_eq : Tot =
      ∑ σ : Cfg n (d + 1), ∑ e : Fin m → Fin n × Fin (d + 1), cfgZ q B σ ^ 2 := by
    rw [hTot]
    unfold tilt2
    simp only [if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp
  -- upper bound on the bad mass
  have hBad_le : Bad ≤ Y / δ ^ 2 + ND := by
    rw [hBad]
    have h1 := Finset.sum_le_sum fun (σ : Cfg n (d + 1)) (_ : σ ∈ univ) =>
      Finset.sum_le_sum fun (e : Fin m → Fin n × Fin (d + 1)) (_ : e ∈ univ) =>
        bad_le F hq hB0 hB1 hN hb hbc hδ hδ1 hδ2 σ e
    refine h1.trans (le_of_eq ?_)
    rw [hY, hND, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> simp
  -- repeated endpoints
  have hND_le : ND ≤ C * Tot := by
    rw [hTot_eq, Finset.mul_sum, hND]
    refine Finset.sum_le_sum fun σ _ => ?_
    have hcnt := prob_repeatedEnds_le σ m (by omega) (Nat.succ_pos d)
    have hpow : (0 : ℝ) < ((n : ℝ) * ((d + 1 : ℕ) : ℝ)) ^ m := by positivity
    rw [div_le_iff₀ hpow] at hcnt
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hc : ((Fintype.card (Fin m → Fin n × Fin (d + 1)) : ℕ) : ℝ) =
        ((n : ℝ) * ((d + 1 : ℕ) : ℝ)) ^ m := by simp
    rw [hc]
    have hZ2 : 0 ≤ cfgZ q B σ ^ 2 := sq_nonneg _
    have hfilt :
        (#(univ.filter fun e : Fin m → Fin n × Fin (d + 1) => ¬ DistinctEnds σ e) : ℝ)
          ≤ C * ((n : ℝ) * ((d + 1 : ℕ) : ℝ)) ^ m := by rw [hC]; exact hcnt
    calc (#(univ.filter fun e : Fin m → Fin n × Fin (d + 1) => ¬ DistinctEnds σ e) : ℝ) *
          cfgZ q B σ ^ 2 ≤ C * ((n : ℝ) * ((d + 1 : ℕ) : ℝ)) ^ m * cfgZ q B σ ^ 2 :=
          mul_le_mul_of_nonneg_right hfilt hZ2
      _ = _ := by ring
  -- lower bound on the total mass
  have hTot_ge : (b / 2) ^ 2 * (Den - Y / δ ^ 2) ≤ Tot := by
    rw [hTot_eq, hDen, hY, Finset.sum_div, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun σ _ => ?_
    rw [Finset.sum_div, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    by_cases hD : DistinctEnds σ e
    · simp only [if_pos hD]
      exact good_ge F hq hB0 hB1 hN hb hbc hδ hδ1 hδ2 hD
    · simp only [if_neg hD, zero_div, sub_zero, mul_zero]
      positivity
  have hTot_ge' : b ^ 2 / 8 * Den ≤ Tot := by
    have : Y / δ ^ 2 ≤ Den / 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    nlinarith
  have hTotpos : 0 < Tot := lt_of_lt_of_le (by positivity) hTot_ge'
  rw [div_le_iff₀ hTotpos]
  have h1 : Y / δ ^ 2 ≤ 8 / (b ^ 2 * δ ^ 2) * (Y / Den) * Tot := by
    have e1 : 8 / (b ^ 2 * δ ^ 2) * (Y / Den) * (b ^ 2 / 8 * Den) = Y / δ ^ 2 := by
      field_simp
    rw [← e1]
    exact mul_le_mul_of_nonneg_left hTot_ge'
      (mul_nonneg (by positivity) (div_nonneg hY0 hDen0.le))
  calc Bad ≤ Y / δ ^ 2 + ND := hBad_le
    _ ≤ 8 / (b ^ 2 * δ ^ 2) * (Y / Den) * Tot + C * Tot := add_le_add h1 hND_le
    _ = _ := by ring

/-- **Reduction of `regular_port_estimate` to the diagonal terminal ratios.** -/
theorem regular_port_estimate_of_diag (h : ParamRange q d B) (m : ℕ) (ε : ℝ) (hε : 0 < ε)
    (hT : ∀ (s : Fin (phases h).N) (τ τ' : Fin m → Fin q × Fin q),
      Tendsto (fun n : ℕ =>
        (∑ σ : Cfg n (d + 1), ∑ e : Fin m → Fin n × Fin (d + 1),
          if DistinctEnds σ e then tF (phases h) B σ e s s τ τ' else 0) /
        (∑ σ : Cfg n (d + 1), ∑ e : Fin m → Fin n × Fin (d + 1),
          if DistinctEnds σ e then defZ q B σ e ^ 2 else 0)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ =>
      (∑ σ : Cfg n (d + 1), ∑ e : Fin m → Fin n × Fin (d + 1),
        if PortGood (phases h) B ε σ e then 0 else cfgZ q B σ ^ 2) /
      (((n : ℝ) * (d + 1)) ^ m * tilt2 q B (fun _ : Cfg n (d + 1) => True))) atTop (𝓝 0) := by
  set F := phases h with hF
  have hq := h.hq2
  have hB0 := h.hB0
  have hB1 : B ≤ 1 := h.hB1.le
  have hN : 0 < F.N := by
    obtain ⟨z, hz⟩ := phaseSet_nonempty h
    obtain ⟨s, -⟩ := phases_complete h (mem_phaseSet.1 hz)
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) s.isLt
  have hne : (univ : Finset (Fin F.N)).Nonempty := ⟨⟨0, hN⟩, mem_univ _⟩
  set b := univ.inf' hne (fun s => F.c B s ^ m) with hb_def
  have hb : 0 < b := by
    obtain ⟨s, -, hs⟩ := Finset.exists_mem_eq_inf' hne (fun s => F.c B s ^ m)
    rw [hb_def, hs]; exact pow_pos (F.c_pos hq hB0 s) m
  have hbc : ∀ s, b ≤ F.c B s ^ m := fun s => Finset.inf'_le _ (mem_univ s)
  set A1 : ℝ := (F.N : ℝ) * ((q : ℝ) * q) ^ m with hA1_def
  set A2 : ℝ := 2 * F.N * (1 + ((q : ℝ) * q) ^ m / b) / b with hA2_def
  have hA1 : 0 ≤ A1 := by positivity
  have hA2 : 0 ≤ A2 := by positivity
  set δ := min (b / 2 / (A1 + 1)) (ε / (A2 + 1)) with hδ_def
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ1 : (F.N : ℝ) * ((q : ℝ) * q) ^ m * δ ≤ b / 2 := by
    calc A1 * δ ≤ (A1 + 1) * (b / 2 / (A1 + 1)) :=
          mul_le_mul (by linarith) (min_le_left _ _) hδ.le (by linarith)
      _ = b / 2 := by field_simp
  have hδ2 : 2 * δ * F.N * (1 + ((q : ℝ) * q) ^ m / b) / b ≤ ε := by
    have e1 : 2 * δ * F.N * (1 + ((q : ℝ) * q) ^ m / b) / b = A2 * δ := by
      rw [hA2_def]; ring
    rw [e1]
    calc A2 * δ ≤ (A2 + 1) * (ε / (A2 + 1)) :=
          mul_le_mul (by linarith) (min_le_right _ _) hδ.le (by linarith)
      _ = ε := by field_simp
  have hYlim := tendsto_Y F hT
  have hev1 := hYlim.eventually (ge_mem_nhds (show (0 : ℝ) < δ ^ 2 / 2 by positivity))
  have hev2 : ∀ᶠ n : ℕ in atTop, max m 1 ≤ n := eventually_ge_atTop _
  have hg := (hYlim.const_mul (8 / (b ^ 2 * δ ^ 2))).add
    (tendsto_const_div_atTop_nhds_zero_nat (2 * (m.choose 2 : ℝ)))
  rw [mul_zero, add_zero] at hg
  refine squeeze_zero' (Eventually.of_forall fun n => ?_) ?_ hg
  · apply div_nonneg
    · exact Finset.sum_nonneg fun σ _ => Finset.sum_nonneg fun e _ => by
        split_ifs <;> positivity
    · unfold tilt2
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun σ _ => by positivity)
  · filter_upwards [hev1, hev2] with n hn1 hn2
    exact ratio_le F hq hB0 hB1 hN hb hbc hδ hδ1 hδ2 (le_of_max_le_right hn2)
      (le_of_max_le_left hn2) hn1

end

end Potts.Hardness.Ports.AsymRegular
