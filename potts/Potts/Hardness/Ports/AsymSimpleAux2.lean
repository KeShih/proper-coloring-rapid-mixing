import Potts.Hardness.Ports.AsymSimpleAux1

/-! # Simplicity under the regular tilt, part 2: Markov step and the per-assignment bound

* `pp_mean_le`: under a colour-invariant weight with linear right classes, the mean number of
  parallel pairs is at most `2Δ²/ξ` (exchangeability of right partners inside one right
  colour class: a co-located pair of left stubs hits one vertex with probability at most
  `(Δ - 1)/(Δ ξ n - 1)`).
* `simple_fraction`: Markov plus the switching step give a uniform positive lower bound on
  the simple fraction (PORTS §5).
-/

open Finset Filter Topology
open scoped Classical

namespace Potts.Hardness.Ports.AsymSimple

open Potts.Hardness Potts.Hardness.Ports

noncomputable section

variable {n Δ q : ℕ} {B : ℝ}

/-- Mass of the configurations sending `s ↦ r` and `s' ↦ r'`. -/
def pf (W : Cfg n Δ → ℝ) (s s' r r' : Fin n × Fin Δ) : ℝ :=
  ∑ σ, if σ s = r ∧ σ s' = r' then W σ else 0

theorem pf_nonneg {W : Cfg n Δ → ℝ} (hW : ∀ σ, 0 ≤ W σ) (s s' r r' : Fin n × Fin Δ) :
    0 ≤ pf W s s' r r' :=
  Finset.sum_nonneg fun σ _ => by split_ifs <;> simp [hW σ]

theorem sum_pf_mul (W : Cfg n Δ → ℝ) (s s' : Fin n × Fin Δ)
    (g : Fin n × Fin Δ → Fin n × Fin Δ → ℝ) :
    ∑ r, ∑ r', g r r' * pf W s s' r r' = ∑ σ, g (σ s) (σ s') * W σ := by
  unfold pf
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun r _ => Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h : ∀ r r', g r r' * (if σ s = r ∧ σ s' = r' then W σ else 0) =
      if σ s = r then (if σ s' = r' then g r r' * W σ else 0) else 0 := by
    intro r r'
    by_cases h1 : σ s = r <;> by_cases h2 : σ s' = r' <;> simp [h1, h2]
  simp_rw [h, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp

/-- **Exchangeability of right partners**: two candidate partners of `s'` in the same right
colour class as `r` (both different from `r`) carry the same mass. -/
theorem pf_eq {χ χ' : Type*} {X : Fin n → χ} {Y : Fin n → χ'} {W : Cfg n Δ → ℝ}
    (hW : ColourInv X Y W) (s s' r : Fin n × Fin Δ) {r₁ r₂ : Fin n × Fin Δ}
    (h₁ : r₁ ≠ r) (h₂ : r₂ ≠ r) (hc : Y r₁.1 = Y r₂.1) :
    pf W s s' r r₁ = pf W s s' r r₂ := by
  set τ := Equiv.swap r₁ r₂ with hτ
  have hτY : ∀ x, Y (τ x).1 = Y x.1 := by
    intro x
    rw [hτ, Equiv.swap_apply_def]
    split_ifs with e1 e2
    · rw [e1, hc]
    · rw [e2, hc]
    · rfl
  unfold pf
  rw [← Equiv.sum_comp (Equiv.mulLeft τ)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hr : τ r = r := Equiv.swap_apply_of_ne_of_ne h₁.symm h₂.symm
  have e1 : (Equiv.mulLeft τ σ) s = r ↔ σ s = r := by
    simp only [Equiv.coe_mulLeft, Equiv.Perm.mul_apply]
    rw [hτ, Equiv.swap_apply_eq_iff, ← hτ, hr]
  have e2 : (Equiv.mulLeft τ σ) s' = r₁ ↔ σ s' = r₂ := by
    simp only [Equiv.coe_mulLeft, Equiv.Perm.mul_apply]
    rw [hτ, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
  have hWτ : W (Equiv.mulLeft τ σ) = W σ := hW.right σ τ hτY
  split_ifs with hA hB hB
  · exact hWτ
  · exact absurd ⟨e1.1 hA.1, e2.1 hA.2⟩ hB
  · exact absurd ⟨e1.2 hB.1, e2.2 hB.2⟩ hA
  · rfl

/-- For a fixed first partner `r`, the mass of second partners at the vertex of `r` is at
most `(Δ - 1)/(Δ ξ n - 1)` of the total. -/
theorem row_bound {χ χ' : Type*} {ξ : ℝ} {X : Fin n → χ} {Y : Fin n → χ'} {W : Cfg n Δ → ℝ}
    (hW : ColourInv X Y W) (hY : ∀ w, ξ * n ≤ (#{w' | Y w' = Y w} : ℝ))
    (hpos : 0 < (Δ : ℝ) * (ξ * n) - 1) (s s' r : Fin n × Fin Δ) :
    ∑ r', (if r'.1 = r.1 ∧ r' ≠ r then pf W s s' r r' else 0) ≤
      ((Δ : ℝ) - 1) / ((Δ : ℝ) * (ξ * n) - 1) * ∑ r', pf W s s' r r' := by
  set C := (univ.filter fun r' : Fin n × Fin Δ => Y r'.1 = Y r.1).erase r with hCdef
  set V := (univ.filter fun r' : Fin n × Fin Δ => r'.1 = r.1).erase r with hVdef
  have hVC : V ⊆ C := by
    intro r' hr'
    rw [hVdef, Finset.mem_erase, Finset.mem_filter] at hr'
    rw [hCdef, Finset.mem_erase, Finset.mem_filter]
    exact ⟨hr'.1, mem_univ _, by rw [hr'.2.2]⟩
  have hCcard : (Δ : ℝ) * (ξ * n) - 1 ≤ #C := by
    have hmem : r ∈ univ.filter (fun r' : Fin n × Fin Δ => Y r'.1 = Y r.1) := by simp
    have h1 : #C + 1 = #{w | Y w = Y r.1} * Δ := by
      rw [hCdef, Finset.card_erase_add_one hmem]
      exact card_stub_class Y (Y r.1)
    have h2 : (#C : ℝ) + 1 = (#{w | Y w = Y r.1} : ℝ) * Δ := by exact_mod_cast h1
    have h3 := hY r.1
    have hΔ : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
    nlinarith
  have hVcard : (#V : ℝ) = (Δ : ℝ) - 1 := by
    have hmem : r ∈ univ.filter (fun r' : Fin n × Fin Δ => r'.1 = r.1) := by simp
    have h1 : #V + 1 = Δ := by
      rw [hVdef, Finset.card_erase_add_one hmem]
      have := card_stub_class (Δ := Δ) (fun v : Fin n => v) r.1
      try simp only at this
      rw [show #{r' : Fin n × Fin Δ | r'.1 = r.1} = #{v : Fin n | v = r.1} * Δ by
        convert this]
      have h0 : (univ.filter fun v : Fin n => v = r.1) = {r.1} := by ext; simp
      rw [h0, Finset.card_singleton, one_mul]
    have h2 : (#V : ℝ) + 1 = Δ := by exact_mod_cast h1
    linarith
  have hCne : C.Nonempty := by
    rw [← Finset.card_pos]
    have : (0 : ℝ) < #C := lt_of_lt_of_le hpos hCcard
    exact_mod_cast this
  obtain ⟨r₀, hr₀⟩ := hCne
  have hmemC : ∀ r' ∈ C, r' ≠ r ∧ Y r'.1 = Y r.1 := by
    intro r' hr'
    rw [hCdef, Finset.mem_erase, Finset.mem_filter] at hr'
    exact ⟨hr'.1, hr'.2.2⟩
  have hconst : ∀ r' ∈ C, pf W s s' r r' = pf W s s' r r₀ := by
    intro r' hr'
    obtain ⟨h1, h2⟩ := hmemC r' hr'
    obtain ⟨h3, h4⟩ := hmemC r₀ hr₀
    exact pf_eq hW s s' r h1 h3 (by rw [h2, h4])
  set c₀ := pf W s s' r r₀
  have hc₀ : 0 ≤ c₀ := pf_nonneg hW.nonneg _ _ _ _
  have hlhs : ∑ r', (if r'.1 = r.1 ∧ r' ≠ r then pf W s s' r r' else 0) = #V * c₀ := by
    rw [← Finset.sum_filter]
    have : (univ.filter fun r' : Fin n × Fin Δ => r'.1 = r.1 ∧ r' ≠ r) = V := by
      rw [hVdef]; ext r'; simp [Finset.mem_erase, and_comm]
    rw [this, Finset.sum_congr rfl fun r' hr' => hconst r' (hVC hr'), Finset.sum_const,
      nsmul_eq_mul]
  have hC : (#C : ℝ) * c₀ ≤ ∑ r', pf W s s' r r' := by
    calc (#C : ℝ) * c₀ = ∑ r' ∈ C, pf W s s' r r' := by
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ r', pf W s s' r r' := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun r' _ _ => pf_nonneg hW.nonneg _ _ _ _)
  rw [hlhs, hVcard]
  have hc₀le : c₀ ≤ (∑ r', pf W s s' r r') / ((Δ : ℝ) * (ξ * n) - 1) := by
    rw [le_div_iff₀ hpos]
    nlinarith
  have hΔ1 : (0 : ℝ) ≤ (Δ : ℝ) - 1 := by rw [← hVcard]; positivity
  calc ((Δ : ℝ) - 1) * c₀ ≤ ((Δ : ℝ) - 1) * ((∑ r', pf W s s' r r') /
        ((Δ : ℝ) * (ξ * n) - 1)) := mul_le_mul_of_nonneg_left hc₀le hΔ1
    _ = _ := by ring

/-- Two distinct left stubs hit the same right vertex with mass at most
`(Δ - 1)/(Δ ξ n - 1)` of the total. -/
theorem pair_same_vertex_le {χ χ' : Type*} {ξ : ℝ} {X : Fin n → χ} {Y : Fin n → χ'}
    {W : Cfg n Δ → ℝ} (hW : ColourInv X Y W) (hY : ∀ w, ξ * n ≤ (#{w' | Y w' = Y w} : ℝ))
    (hpos : 0 < (Δ : ℝ) * (ξ * n) - 1) {s s' : Fin n × Fin Δ} (hss : s ≠ s') :
    ∑ σ : Cfg n Δ, (if (σ s).1 = (σ s').1 then W σ else 0) ≤
      ((Δ : ℝ) - 1) / ((Δ : ℝ) * (ξ * n) - 1) * ∑ σ, W σ := by
  set R := ((Δ : ℝ) - 1) / ((Δ : ℝ) * (ξ * n) - 1)
  have h1 : ∑ σ : Cfg n Δ, (if (σ s).1 = (σ s').1 then W σ else 0) =
      ∑ r, ∑ r', (if r'.1 = r.1 ∧ r' ≠ r then (1 : ℝ) else 0) * pf W s s' r r' := by
    rw [sum_pf_mul W s s' (fun r r' => if r'.1 = r.1 ∧ r' ≠ r then (1 : ℝ) else 0)]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hne : σ s' ≠ σ s := fun h => hss (σ.injective h).symm
    by_cases h : (σ s).1 = (σ s').1
    · rw [if_pos h, if_pos ⟨h.symm, hne⟩, one_mul]
    · rw [if_neg h, if_neg (fun h' => h h'.1.symm), zero_mul]
  have h2 : ∑ σ : Cfg n Δ, W σ = ∑ r, ∑ r', (1 : ℝ) * pf W s s' r r' := by
    rw [sum_pf_mul W s s' (fun _ _ => (1 : ℝ))]
    simp
  rw [h1, h2, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  simp only [one_mul, ite_mul, zero_mul]
  exact row_bound hW hY hpos s s' r

/-- **Markov input**: under a colour-invariant weight with linear right classes, the mean
number of parallel pairs is at most `2Δ²/ξ`. -/
theorem pp_mean_le {χ χ' : Type*} {ξ : ℝ} (hξ : 0 < ξ) (Δ : ℕ) (hΔ : 0 < Δ) :
    ∀ᶠ n : ℕ in atTop, ∀ (X : Fin n → χ) (Y : Fin n → χ') (W : Cfg n Δ → ℝ),
      VGood ξ X Y → ColourInv X Y W →
      ∑ σ, W σ * (ppCount σ : ℝ) ≤ (2 * (Δ : ℝ) ^ 2 / ξ) * ∑ σ, W σ := by
  filter_upwards [eventually_ge_atTop ⌈2 / ξ⌉₊, eventually_gt_atTop 0] with n hn hn0
  intro X Y W hg hW
  have hΔR : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hn2 : 2 / ξ ≤ n := (Nat.ceil_le).1 hn
  have hξn : 2 ≤ ξ * n := by rw [div_le_iff₀ hξ] at hn2; linarith
  have hpos : 0 < (Δ : ℝ) * (ξ * n) - 1 := by nlinarith
  set R := ((Δ : ℝ) - 1) / ((Δ : ℝ) * (ξ * n) - 1) with hRdef
  have hR0 : 0 ≤ R := div_nonneg (by linarith) hpos.le
  have hR : R ≤ 2 / (ξ * n) := by
    rw [hRdef, div_le_div_iff₀ hpos (by positivity)]
    nlinarith
  set tot := ∑ σ : Cfg n Δ, W σ
  have htot : 0 ≤ tot := Finset.sum_nonneg fun σ _ => hW.nonneg σ
  have hexp : ∑ σ, W σ * (ppCount σ : ℝ) = ∑ p : Fin n × Fin Δ × Fin Δ, ∑ σ : Cfg n Δ,
      (if p.2.1 < p.2.2 ∧ (σ (p.1, p.2.1)).1 = (σ (p.1, p.2.2)).1 then W σ else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    unfold ppCount
    rw [Finset.natCast_card_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs <;> simp
  have hterm : ∀ p : Fin n × Fin Δ × Fin Δ, ∑ σ : Cfg n Δ,
      (if p.2.1 < p.2.2 ∧ (σ (p.1, p.2.1)).1 = (σ (p.1, p.2.2)).1 then W σ else 0) ≤
        R * tot := by
    rintro ⟨v, k, k'⟩
    by_cases hkk : k < k'
    · have hss : ((v, k) : Fin n × Fin Δ) ≠ (v, k') := fun h =>
        (ne_of_lt hkk) (Prod.mk.inj h).2
      simp only [hkk, true_and]
      exact pair_same_vertex_le hW hg.2 hpos hss
    · simp only [hkk, false_and, if_false, Finset.sum_const_zero]
      exact mul_nonneg hR0 htot
  rw [hexp]
  calc ∑ p : Fin n × Fin Δ × Fin Δ, ∑ σ : Cfg n Δ,
        (if p.2.1 < p.2.2 ∧ (σ (p.1, p.2.1)).1 = (σ (p.1, p.2.2)).1 then W σ else 0)
      ≤ ∑ _p : Fin n × Fin Δ × Fin Δ, R * tot := Finset.sum_le_sum fun p _ => hterm p
    _ = (n * Δ * Δ : ℝ) * (R * tot) := by
        simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, mul_assoc]
    _ ≤ (n * Δ * Δ : ℝ) * (2 / (ξ * n) * tot) := by gcongr
    _ = 2 * (Δ : ℝ) ^ 2 / ξ * tot := by field_simp

/-! ### Switching ratio bound (local copy; `Combinatorics.lean` is downstream) -/

theorem switching_partial_sum_le' {U : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C) (J : ℕ)
    (h : ∀ j, 1 ≤ j → j ≤ J → U j ≤ C * ∑ k ∈ range j, U k) :
    ∑ j ∈ range (J + 1), U j ≤ (1 + C) ^ J * U 0 := by
  induction J with
  | zero => simp
  | succ J ih =>
    have ih' := ih fun j h1 h2 => h j h1 (by omega)
    have hJ := h (J + 1) (by omega) le_rfl
    rw [Finset.sum_range_succ, pow_succ]
    calc ∑ j ∈ range (J + 1), U j + U (J + 1)
        ≤ ∑ j ∈ range (J + 1), U j + C * ∑ j ∈ range (J + 1), U j := by linarith
      _ = (1 + C) * ∑ j ∈ range (J + 1), U j := by ring
      _ ≤ (1 + C) * ((1 + C) ^ J * U 0) := mul_le_mul_of_nonneg_left ih' (by linarith)
      _ = (1 + C) ^ J * (1 + C) * U 0 := by ring

theorem switching_ratio_bound' {U : ℕ → ℝ} {C total : ℝ} (hC : 0 ≤ C) (J : ℕ)
    (h : ∀ j, 1 ≤ j → j ≤ J → U j ≤ C * ∑ k ∈ range j, U k)
    (hhalf : total ≤ 2 * ∑ j ∈ range (J + 1), U j) (htot : 0 < total) :
    1 / (2 * (1 + C) ^ J) ≤ U 0 / total := by
  have h1 := switching_partial_sum_le' hC J h
  have hp : 0 < (1 + C) ^ J := pow_pos (by linarith) J
  rw [div_le_div_iff₀ (by positivity) htot]
  nlinarith

/-- **Per-assignment lower bound** (Markov plus switching): under any colour-invariant weight
with linear classes, the simple configurations carry a fixed positive fraction of the mass. -/
theorem simple_fraction {χ χ' : Type*} {ξ : ℝ} (hξ : 0 < ξ) (Δ : ℕ) (hΔ : 0 < Δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ (X : Fin n → χ) (Y : Fin n → χ')
      (W : Cfg n Δ → ℝ), VGood ξ X Y → ColourInv X Y W →
      c * ∑ σ, W σ ≤ ∑ σ, if IsSimpleCfg σ then W σ else 0 := by
  set C₀ : ℝ := 2 * (Δ : ℝ) ^ 2 / ξ with hC₀
  set C : ℝ := 2 * (Δ : ℝ) ^ 2 / ξ with hCdef
  set J : ℕ := ⌈2 * C₀⌉₊ with hJ
  have hC : 0 ≤ C := by positivity
  have hC₀0 : 0 ≤ C₀ := by positivity
  refine ⟨1 / (2 * (1 + C) ^ J), by positivity, ?_⟩
  filter_upwards [pp_mean_le (χ := χ) (χ' := χ') hξ Δ hΔ,
    switching_step (χ := χ) (χ' := χ') hξ Δ hΔ] with n hM hS
  intro X Y W hg hW
  set U : ℕ → ℝ := fun k => ∑ σ, if ppCount σ = k then W σ else 0 with hUdef
  set tot := ∑ σ, W σ with htotdef
  have htot0 : 0 ≤ tot := Finset.sum_nonneg fun σ _ => hW.nonneg σ
  have hU0 : U 0 = ∑ σ, if IsSimpleCfg σ then W σ else 0 := by
    simp only [U, isSimpleCfg_iff]
  have hsum : ∑ j ∈ range (J + 1), U j = ∑ σ, if ppCount σ ≤ J then W σ else 0 := by
    simp only [U]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_range, Nat.lt_succ_iff]
  have hsplit : tot = (∑ σ, if ppCount σ ≤ J then W σ else 0) +
      ∑ σ, if J < ppCount σ then W σ else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases hle : ppCount σ ≤ J
    · rw [if_pos hle, if_neg (not_lt.2 hle), add_zero]
    · rw [if_neg hle, if_pos (not_le.1 hle), zero_add]
  have hJC : 2 * C₀ ≤ (J : ℝ) := Nat.le_ceil _
  have hmarkov : (∑ σ, if J < ppCount σ then W σ else 0) ≤ tot / 2 := by
    have hterm : ∀ σ : Cfg n Δ, (if J < ppCount σ then W σ else 0) ≤
        W σ * (ppCount σ : ℝ) / ((J : ℝ) + 1) := by
      intro σ
      have hWσ := hW.nonneg σ
      split_ifs with hlt
      · rw [le_div_iff₀ (by positivity)]
        have : (J : ℝ) + 1 ≤ ppCount σ := by exact_mod_cast hlt
        nlinarith
      · positivity
    calc (∑ σ, if J < ppCount σ then W σ else 0)
        ≤ ∑ σ, W σ * (ppCount σ : ℝ) / ((J : ℝ) + 1) := Finset.sum_le_sum fun σ _ => hterm σ
      _ = (∑ σ, W σ * (ppCount σ : ℝ)) / ((J : ℝ) + 1) := by rw [Finset.sum_div]
      _ ≤ (C₀ * tot) / ((J : ℝ) + 1) := by
          gcongr
          exact hM X Y W hg hW
      _ ≤ tot / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
  have hhalf : tot ≤ 2 * ∑ j ∈ range (J + 1), U j := by
    rw [hsum]; linarith
  rcases htot0.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero, ← hU0]
    exact Finset.sum_nonneg fun σ _ => by split_ifs; exacts [hW.nonneg σ, le_rfl]
  · have hS' : ∀ j, 1 ≤ j → j ≤ J → U j ≤ C * ∑ k ∈ range j, U k :=
      fun j h1 _ => hS X Y W hg hW j h1
    have hr := switching_ratio_bound' hC J hS' hhalf hpos
    rw [le_div_iff₀ hpos] at hr
    rw [← hU0]
    linarith

end

end Potts.Hardness.Ports.AsymSimple
