import Endpoint.Conclusion
import Potts.Jerrum.Hard

/-! # Polynomial worst-start mixing of Jerrum's chain at `k ≥ Δ + 2`

Combines the comparison `gap(P_M) ≥ ((k - Δ)/k) gap(P_H)` of `Potts.Jerrum.Hard`
with the heat-bath gap `1/B`, `B = (n+1)^C`, of `Endpoint.theoremA`. Both kernels
use the random-site normalization `(1/n) Σ_v`, so no factor `n` enters. Since
`k/(k - Δ) ≤ 1 + Δ/2`, Jerrum's chain has gap at least `1/((1 + Δ/2) B)`, and
`d_TV(t) ≤ ε` as soon as `t ≥ (1 + Δ/2) B (n log k / 2 + log(1/(2ε)))`.
-/

open Finset ColoringFiveQuarters

set_option linter.unusedSectionVars false

namespace Potts.Jerrum

universe u

noncomputable section

variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (k : ℕ)

theorem Ω_nonempty_of_le (hk : G.maxDegree + 2 ≤ k) : (Ω G (unifList k)).Nonempty :=
  Ω_nonempty fun v => by
    rw [unifList, Finset.card_range]
    exact (Nat.add_le_add_right (G.degree_le_maxDegree v) 2).trans hk

/-- Worst-start total variation distance of Jerrum's chain at time `t`. -/
def jerrumWorstDistance (hk : G.maxDegree + 2 ≤ k) (t : ℕ) : ℝ :=
  (Ω G (unifList k)).sup' (Ω_nonempty_of_le G k hk) fun x =>
    tvDist (Ω G (unifList k)) (fun y => markovPow (Ω G (unifList k)) (jerrumKernel G k) t x y)

/-- The least time with worst-start distance at most `ε`. -/
def jerrumMixingTime (hk : G.maxDegree + 2 ≤ k) (ε : ℝ)
    (hex : ∃ t, jerrumWorstDistance G k hk t ≤ ε) : ℕ :=
  Nat.find hex

theorem hasChainGap_mono {α : Type*} [DecidableEq α] {X : Finset α} {M : α → α → ℝ}
    {γ γ' : ℝ} (h : HasChainGap X M γ) (hle : γ' ≤ γ) : HasChainGap X M γ' := fun f =>
  (mul_le_mul_of_nonneg_right hle (finVar_nonneg X f)).trans (h f)

/-- **Polynomial worst-start TV mixing of Jerrum's chain** for every finite simple
graph and `k ≥ Δ + 2` colors, with the exponent `C` of `Endpoint.theoremA`:
with `B = (n+1)^C` and `γ = ((k - Δ)/k) / B`,

* the endpoint heat-bath kernel has gap `1/B` (input);
* Jerrum's kernel is uniform-reversible with nonnegative spectrum and gap `γ ≥ 1/((1 + Δ/2) B)`;
* `d_TV(t) ≤ ½ √(k^n - 1) exp(-γ t)` from every proper start;
* the worst-start mixing time is at most `⌈(1 + Δ/2) B (n log k / 2 + log(1/(2ε)))⌉`,
  and at most `(n+1)^(C+1) (n log k + log(1/ε)) + 1`. -/
theorem jerrum_polynomial_mixing :
    ∃ C : ℕ, 2 ≤ C ∧
      ∀ (W : Type u) [Fintype W] [DecidableEq W] [Nonempty W]
        (F : SimpleGraph W) [DecidableRel F.Adj] (k : ℕ) (hk : F.maxDegree + 2 ≤ k),
        let n : ℝ := Fintype.card W
        let B : ℝ := (n + 1) ^ C
        let γ : ℝ := ((k : ℝ) - F.maxDegree) / k * (1 / B)
        HasChainGap (Ω F (unifList k)) (heatBathKernel F (unifList k)) (1 / B) ∧
        IsRevPSDChain (Ω F (unifList k)) (jerrumKernel F k) ∧
        HasChainGap (Ω F (unifList k)) (jerrumKernel F k) γ ∧
        1 / ((1 + (F.maxDegree : ℝ) / 2) * B) ≤ γ ∧
        (∀ σ ∈ Ω F (unifList k), ∀ t : ℕ,
          tvDist (Ω F (unifList k))
              (fun y => markovPow (Ω F (unifList k)) (jerrumKernel F k) t σ y) ≤
            (1 / 2 : ℝ) * Real.sqrt ((k : ℝ) ^ Fintype.card W - 1) * Real.exp (-γ * t)) ∧
        ∀ ε : ℝ, 0 < ε → ε < 1 →
          ∃ hex : ∃ t, jerrumWorstDistance F k hk t ≤ ε,
            IsLeast {t | jerrumWorstDistance F k hk t ≤ ε} (jerrumMixingTime F k hk ε hex) ∧
            jerrumMixingTime F k hk ε hex ≤
              ⌈(1 + (F.maxDegree : ℝ) / 2) * B *
                (n * Real.log k / 2 + Real.log (1 / (2 * ε)))⌉₊ ∧
            (jerrumMixingTime F k hk ε hex : ℝ) ≤
              (n + 1) ^ (C + 1) * (n * Real.log k + Real.log (1 / ε)) + 1 := by
  obtain ⟨C, hC2, hC⟩ := Endpoint.theoremA.{u}
  refine ⟨C, hC2, ?_⟩
  intro W _ _ _ F _ k hk n B γ
  have hA := hC W F k hk
  have hgapH : HasChainGap (Ω F (unifList k)) (heatBathKernel F (unifList k)) (1 / B) := hA.2.1
  have hk0 : 0 < k := by omega
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk0
  have hΔk : F.maxDegree ≤ k := by omega
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hB : 1 ≤ B := one_le_pow₀ (by linarith)
  have hB0 : 0 < B := by linarith
  have hΔ0 : (0 : ℝ) ≤ F.maxDegree := Nat.cast_nonneg _
  have hgapM : HasChainGap (Ω F (unifList k)) (jerrumKernel F k) γ := jerrum_gap hk0 hΔk hgapH
  have hfac := comparison_factor_ge hk
  have hγ'le : 1 / ((1 + (F.maxDegree : ℝ) / 2) * B) ≤ γ := by
    show _ ≤ ((k : ℝ) - F.maxDegree) / k * (1 / B)
    rw [← one_div_mul_one_div]
    exact mul_le_mul_of_nonneg_right hfac (by positivity)
  have hPSD := jerrum_isRevPSD (G := F) hk0
  refine ⟨hgapH, hPSD, hgapM, hγ'le, fun σ hσ t => jerrum_tv_le_pow hk0 hΔk hgapH hσ t, ?_⟩
  intro ε hε hε1
  set T : ℝ := (1 + (F.maxDegree : ℝ) / 2) * B * (n * Real.log k / 2 + Real.log (1 / (2 * ε)))
    with hT
  have hgap' := hasChainGap_mono hgapM hγ'le
  have hγ'pos : 0 < 1 / ((1 + (F.maxDegree : ℝ) / 2) * B) := by positivity
  have hmix : ∀ t : ℕ, T ≤ t → jerrumWorstDistance F k hk t ≤ ε := by
    intro t ht
    unfold jerrumWorstDistance
    rw [Finset.sup'_le_iff]
    intro σ hσ
    refine mixing_of_chain_gap_list hγ'pos hε hPSD hgap' hσ ?_
    have hsum : ∑ v : W, Real.log ((unifList (V := W) k v).card : ℝ) = n * Real.log k := by
      simp [unifList, n]
    rw [hsum, one_div_one_div]
    convert ht using 2
    ring
  have hex : ∃ t, jerrumWorstDistance F k hk t ≤ ε := ⟨⌈T⌉₊, hmix _ (Nat.le_ceil T)⟩
  have hleast : IsLeast {t | jerrumWorstDistance F k hk t ≤ ε} (jerrumMixingTime F k hk ε hex) :=
    ⟨Nat.find_spec hex, fun _ ht => Nat.find_min' hex ht⟩
  have hle : jerrumMixingTime F k hk ε hex ≤ ⌈T⌉₊ := hleast.2 (hmix _ (Nat.le_ceil T))
  refine ⟨hex, hleast, hle, ?_⟩
  -- Simplified polynomial bound.
  have hlogk : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast hk0)
  have hlogε : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).mpr hε1.le)
  have hlog2 : Real.log (1 / (2 * ε)) ≤ Real.log (1 / ε) := by
    apply Real.log_le_log (by positivity)
    rw [div_le_div_iff₀ (by positivity) hε]
    linarith
  have hY : 0 ≤ n * Real.log k + Real.log (1 / ε) := by positivity
  have hXY : n * Real.log k / 2 + Real.log (1 / (2 * ε)) ≤ n * Real.log k + Real.log (1 / ε) := by
    nlinarith [mul_nonneg hn0 hlogk]
  have hΔn : (F.maxDegree : ℝ) ≤ n := by
    show (F.maxDegree : ℝ) ≤ (Fintype.card W : ℝ)
    exact_mod_cast (F.maxDegree_lt_card_verts).le
  have ha : (1 + (F.maxDegree : ℝ) / 2) * B ≤ (n + 1) ^ (C + 1) := by
    rw [pow_succ]
    show (1 + (F.maxDegree : ℝ) / 2) * (n + 1) ^ C ≤ (n + 1) ^ C * (n + 1)
    nlinarith
  have hTle : T ≤ (n + 1) ^ (C + 1) * (n * Real.log k + Real.log (1 / ε)) := by
    calc T ≤ (1 + (F.maxDegree : ℝ) / 2) * B * (n * Real.log k + Real.log (1 / ε)) :=
          mul_le_mul_of_nonneg_left hXY (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right ha hY
  have hR : 0 ≤ (n + 1) ^ (C + 1) * (n * Real.log k + Real.log (1 / ε)) := by positivity
  calc (jerrumMixingTime F k hk ε hex : ℝ) ≤ ⌈T⌉₊ := by exact_mod_cast hle
    _ ≤ ⌈(n + 1) ^ (C + 1) * (n * Real.log k + Real.log (1 / ε))⌉₊ := by
        exact_mod_cast Nat.ceil_le_ceil hTle
    _ ≤ _ := (Nat.ceil_lt_add_one hR).le

end

end Potts.Jerrum
