import Potts.Hardness.Ports.AsymTerminalAuxSetup

/-!
# Layer (ii), §3 helpers: concentration of the deficient model, reductions

The bad mass of the deficient `Z_H²`-tilt (two replicas whose joint edge table is at
distance `≥ δ` from all products `Q_s ⊗ Q_t`) and the deficient normaliser are compared with
sums over the intact two-replica model, grouped by type:

* `BadD_le`: `Bad ≤ (nΔ)^m B^{-2m} Σ_{X,Y,σ} gU(type)` (marked edges add at most `m`
  defects, `defProd_le`);
* `Zd_ge`: `Z_d ≥ (nΔ)^m/2 · Σ_{X,Y,σ} gL(type) = (nΔ)^m/2 · Σ_σ cfgZ(σ)²` for `n ≥ 2m²`;
* `exists_round`: rounding a probability vector to counts with total `n`;
* `Pst_allowed`, `Phi_Pst`: the products `Q_s ⊗ Q_t` are allowed optimal tables.
-/

open Finset Filter Topology
open scoped Classical

namespace Potts.Hardness.Ports.AsymTerminal

open Potts.Hardness.Ports

noncomputable section

variable {q d m : ℕ} {B : ℝ}

/-- Two-replica deficient mass of `(σ, e)` at distance `≥ δ` from the products. -/
def badW (q d : ℕ) (B δ : ℝ) {n m : ℕ} (σ : Cfg n (d + 1)) (e : Fin m → Fin n × Fin (d + 1)) :
    ℝ :=
  ∑ x₁ : Fin n → Fin q, ∑ y₁ : Fin n → Fin q, ∑ x₂ : Fin n → Fin q, ∑ y₂ : Fin n → Fin q,
    if δ ≤ Metric.infDist (edgeTable σ (pairSpin x₁ x₂) (pairSpin y₁ y₂)) (prodTables q d B)
    then defWeight B σ e x₁ y₁ * defWeight B σ e x₂ y₂ else 0

/-- The bad mass of the deficient tilt with `D_m`. -/
def BadD (q d m : ℕ) (B δ : ℝ) (n : ℕ) : ℝ :=
  ∑ σ : Cfg n (d + 1), ∑ e : Fin m → Fin n × Fin (d + 1),
    if DistinctEnds σ e then badW q d B δ σ e else 0

/-- The deficient normaliser (the denominator of `deficient_terminal_ratios`). -/
def Zd (q d m : ℕ) (B : ℝ) (n : ℕ) : ℝ :=
  ∑ σ : Cfg n (d + 1), ∑ e : Fin m → Fin n × Fin (d + 1),
    if DistinctEnds σ e then defZ q B σ e ^ 2 else 0

/-- Upper type function: far from the products, at most `m` defects. -/
def gU (q d m : ℕ) (B δ : ℝ) (n : ℕ) (N : Fin q × Fin q → Fin q × Fin q → ℕ) : ℝ :=
  if δ ≤ Metric.infDist (typeTable n d N) (prodTables q d B) ∧ forbCount q B N ≤ m then
    Real.exp (logInt q B N) else 0

/-- Lower type function: the intact weight. -/
def gL (q : ℕ) (B : ℝ) (N : Fin q × Fin q → Fin q × Fin q → ℕ) : ℝ :=
  if forbCount q B N = 0 then Real.exp (logInt q B N) else 0

theorem gU_nonneg (δ : ℝ) (n : ℕ) (N : Fin q × Fin q → Fin q × Fin q → ℕ) :
    0 ≤ gU q d m B δ n N := by
  unfold gU; split_ifs <;> positivity

theorem gL_nonneg (N : Fin q × Fin q → Fin q × Fin q → ℕ) : 0 ≤ gL q B N := by
  unfold gL; split_ifs <;> positivity

theorem defWeight_nonneg (hB : 0 ≤ B) {n : ℕ} (σ : Cfg n (d + 1))
    (e : Fin m → Fin n × Fin (d + 1)) (x y : Fin n → Fin q) : 0 ≤ defWeight B σ e x y :=
  prod_nonneg fun _ _ => K_nonneg hB _ _

theorem badW_nonneg (hB : 0 ≤ B) (δ : ℝ) {n : ℕ} (σ : Cfg n (d + 1))
    (e : Fin m → Fin n × Fin (d + 1)) : 0 ≤ badW q d B δ σ e := by
  unfold badW
  refine sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => ?_
  split_ifs
  · exact mul_nonneg (defWeight_nonneg hB _ _ _ _) (defWeight_nonneg hB _ _ _ _)
  · exact le_rfl

theorem badW_le (hB : 0 ≤ B) (hB1 : B ≤ 1) (δ : ℝ) {n : ℕ} (σ : Cfg n (d + 1))
    (e : Fin m → Fin n × Fin (d + 1)) :
    badW q d B δ σ e ≤ Real.exp (-(2 * m) * Real.log B) *
      ∑ X : Fin n → Fin q × Fin q, ∑ Y : Fin n → Fin q × Fin q,
        gU q d m B δ n (typ X Y σ) := by
  set F : (Fin n → Fin q × Fin q) → (Fin n → Fin q × Fin q) → ℝ := fun X Y =>
    if δ ≤ Metric.infDist (edgeTable σ X Y) (prodTables q d B) then
      ∏ s ∈ univ.filter (fun s => s ∉ Set.range e), TT q B (X s.1) (Y (σ s).1) else 0 with hF
  have h1 : badW q d B δ σ e = ∑ X, ∑ Y, F X Y := by
    rw [← sum_four_eq F]
    unfold badW
    refine sum_congr rfl fun x₁ _ => sum_congr rfl fun y₁ _ => sum_congr rfl fun x₂ _ =>
      sum_congr rfl fun y₂ _ => ?_
    simp only [hF]
    rw [defWeight_mul]
  rw [h1, mul_sum]
  refine sum_le_sum fun X _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun Y _ => ?_
  simp only [hF]
  rw [edgeTable_eq_typeTable]
  split_ifs with hbad
  · refine (defProd_le hB hB1 X Y σ e).trans (le_of_eq ?_)
    congr 1
    unfold gU
    by_cases hc : forbCount q B (typ X Y σ) ≤ m
    · rw [if_pos hc, if_pos ⟨hbad, hc⟩]
    · rw [if_neg hc, if_neg (fun h => hc h.2)]
  · exact mul_nonneg (Real.exp_pos _).le (gU_nonneg _ _ _)

theorem card_tuples (n : ℕ) :
    (Fintype.card (Fin m → Fin n × Fin (d + 1)) : ℝ) = ((n : ℝ) * ((d : ℝ) + 1)) ^ m := by
  rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  push_cast; ring

/-- **Upper reduction.** -/
theorem BadD_le (hB : 0 ≤ B) (hB1 : B ≤ 1) (δ : ℝ) (n : ℕ) :
    BadD q d m B δ n ≤ ((n : ℝ) * ((d : ℝ) + 1)) ^ m * Real.exp (-(2 * m) * Real.log B) *
      ∑ X : Fin n → Fin q × Fin q, ∑ Y : Fin n → Fin q × Fin q, ∑ σ : Cfg n (d + 1),
        gU q d m B δ n (typ X Y σ) := by
  unfold BadD
  calc ∑ σ : Cfg n (d + 1), ∑ e : Fin m → Fin n × Fin (d + 1),
        (if DistinctEnds σ e then badW q d B δ σ e else 0)
      ≤ ∑ σ : Cfg n (d + 1), ∑ _e : Fin m → Fin n × Fin (d + 1),
          Real.exp (-(2 * m) * Real.log B) *
            ∑ X : Fin n → Fin q × Fin q, ∑ Y : Fin n → Fin q × Fin q,
              gU q d m B δ n (typ X Y σ) := by
        refine sum_le_sum fun σ _ => sum_le_sum fun e _ => ?_
        split_ifs
        · exact badW_le hB hB1 δ σ e
        · exact mul_nonneg (Real.exp_pos _).le (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
            gU_nonneg _ _ _)
    _ = ((n : ℝ) * ((d : ℝ) + 1)) ^ m * Real.exp (-(2 * m) * Real.log B) *
          ∑ σ : Cfg n (d + 1), ∑ X : Fin n → Fin q × Fin q, ∑ Y : Fin n → Fin q × Fin q,
            gU q d m B δ n (typ X Y σ) := by
        rw [mul_sum]
        refine sum_congr rfl fun σ _ => ?_
        rw [sum_const, card_univ, nsmul_eq_mul, card_tuples, mul_assoc]
    _ = _ := by
        congr 1
        rw [sum_comm]
        exact sum_congr rfl fun X _ => sum_comm

/-- **Lower reduction.** -/
theorem Zd_ge (hB : 0 ≤ B) (hB1 : B ≤ 1) {n : ℕ} (hn : 2 * m ^ 2 ≤ n) :
    ((n : ℝ) * ((d : ℝ) + 1)) ^ m / 2 *
      ∑ X : Fin n → Fin q × Fin q, ∑ Y : Fin n → Fin q × Fin q, ∑ σ : Cfg n (d + 1),
        gL q B (typ X Y σ) ≤ Zd q d m B n := by
  have hL : ∑ X : Fin n → Fin q × Fin q, ∑ Y : Fin n → Fin q × Fin q, ∑ σ : Cfg n (d + 1),
      gL q B (typ X Y σ) = ∑ σ : Cfg n (d + 1), cfgZ q B σ ^ 2 := by
    calc ∑ X : Fin n → Fin q × Fin q, ∑ Y : Fin n → Fin q × Fin q, ∑ σ : Cfg n (d + 1),
          gL q B (typ X Y σ)
        = ∑ X : Fin n → Fin q × Fin q, ∑ σ : Cfg n (d + 1), ∑ Y : Fin n → Fin q × Fin q,
          gL q B (typ X Y σ) := sum_congr rfl fun X _ => sum_comm
      _ = ∑ σ : Cfg n (d + 1), ∑ X : Fin n → Fin q × Fin q, ∑ Y : Fin n → Fin q × Fin q,
          gL q B (typ X Y σ) := sum_comm
      _ = ∑ σ : Cfg n (d + 1), cfgZ q B σ ^ 2 := by
          refine sum_congr rfl fun σ _ => ?_
          rw [cfgZ_sq]
          refine sum_congr rfl fun X _ => sum_congr rfl fun Y _ => ?_
          rw [prod_TT_eq hB]; rfl
  rw [hL, mul_sum]
  unfold Zd
  refine sum_le_sum fun σ _ => ?_
  calc ((n : ℝ) * ((d : ℝ) + 1)) ^ m / 2 * cfgZ q B σ ^ 2
      ≤ (#{e : Fin m → Fin n × Fin (d + 1) | DistinctEnds σ e} : ℝ) * cfgZ q B σ ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have := card_distinctEnds_ge (Nat.succ_pos d) σ m hn
        push_cast at this
        exact this
    _ = ∑ e : Fin m → Fin n × Fin (d + 1), if DistinctEnds σ e then cfgZ q B σ ^ 2 else 0 := by
        rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ _ := by
        refine sum_le_sum fun e _ => ?_
        split_ifs
        · exact pow_le_pow_left₀ (cfgZ_nonneg hB σ) (cfgZ_le_defZ hB hB1 σ e) 2
        · exact le_rfl

/-! ### Rounding and the product tables -/

theorem exists_round {ι : Type*} [Fintype ι] (p : ι → ℝ) (hp0 : ∀ c, 0 ≤ p c)
    (hp1 : ∑ c, p c = 1) (n : ℕ) :
    ∃ M : ι → ℕ, ∑ c, M c = n ∧ (∀ c, 0 < M c → 0 < p c) ∧
      ∀ c, |(M c : ℝ) - n * p c| ≤ Fintype.card ι := by
  obtain ⟨c₀, hc₀⟩ : ∃ c, 0 < p c := by
    by_contra hcon
    push Not at hcon
    have : ∑ c, p c = 0 := sum_eq_zero fun c _ => le_antisymm (hcon c) (hp0 c)
    linarith
  set F : ι → ℕ := fun c => ⌊(n : ℝ) * p c⌋₊ with hF
  have hFle : ∀ c, (F c : ℝ) ≤ n * p c := fun c => Nat.floor_le (by have := hp0 c; positivity)
  have hFgt : ∀ c, (n : ℝ) * p c < F c + 1 := fun c => Nat.lt_floor_add_one _
  set S : ℕ := ∑ c ∈ univ.erase c₀, F c with hS
  have hsum_erase : ∑ c ∈ univ.erase c₀, p c = 1 - p c₀ := by
    rw [← hp1, ← add_sum_erase _ _ (mem_univ c₀)]; ring
  have hSR : (S : ℝ) = ∑ c ∈ univ.erase c₀, (F c : ℝ) := by rw [hS]; push_cast; rfl
  have hSle : (S : ℝ) ≤ n * (1 - p c₀) := by
    rw [hSR, ← hsum_erase, mul_sum]
    exact sum_le_sum fun c _ => hFle c
  have hSn : S ≤ n := by
    have : (S : ℝ) ≤ n := by nlinarith [hp0 c₀, hc₀]
    exact_mod_cast this
  have hcard : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.2 ⟨c₀⟩
  refine ⟨fun c => if c = c₀ then n - S else F c, ?_, ?_, ?_⟩
  · show ∑ c, (if c = c₀ then n - S else F c) = n
    have h1 : ∑ c ∈ univ.erase c₀, (if c = c₀ then n - S else F c) = S := by
      rw [hS]; exact sum_congr rfl fun c hc => if_neg (ne_of_mem_erase hc)
    rw [← add_sum_erase _ _ (mem_univ c₀), h1, if_pos rfl]
    omega
  · intro c hc
    dsimp only at hc
    by_cases h : c = c₀
    · rw [h]; exact hc₀
    · rw [if_neg h] at hc
      have h1 : (1 : ℝ) ≤ n * p c := Nat.floor_pos.1 hc
      by_contra hpc
      push Not at hpc
      have : (n : ℝ) * p c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hpc
      linarith
  · intro c
    dsimp only
    by_cases h : c = c₀
    · rw [if_pos h, h, Nat.cast_sub hSn]
      have hdiff : (n : ℝ) - S - n * p c₀ = ∑ c ∈ univ.erase c₀, ((n : ℝ) * p c - F c) := by
        rw [sum_sub_distrib, ← mul_sum, hsum_erase, ← hSR]; ring
      have h0 : 0 ≤ (n : ℝ) - S - n * p c₀ := by
        rw [hdiff]; exact sum_nonneg fun c _ => by linarith [hFle c]
      have h1 : (n : ℝ) - S - n * p c₀ ≤ Fintype.card ι := by
        rw [hdiff]
        calc ∑ c ∈ univ.erase c₀, ((n : ℝ) * p c - F c) ≤ ∑ _c ∈ univ.erase c₀, (1 : ℝ) :=
              sum_le_sum fun c _ => by linarith [hFgt c]
          _ ≤ Fintype.card ι := by
              rw [sum_const, nsmul_eq_mul, mul_one, card_erase_of_mem (mem_univ _), card_univ]
              exact_mod_cast Nat.sub_le _ _
      rw [abs_le]; constructor <;> linarith
    · rw [if_neg h, abs_le]
      have : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hcard
      constructor <;> linarith [hFle c, hFgt c]

theorem Qtab_pos_K_pos (hB : 0 ≤ B) (F : FinitePhases q) {s : Fin F.N} {a b : Fin q}
    (h : 0 < F.Qtab B s a b) : 0 < K B a b := by
  rcases (K_nonneg hB a b).eq_or_lt with h0 | h0
  · unfold FinitePhases.Qtab at h
    rw [← h0, mul_zero, zero_mul, zero_div] at h
    exact absurd h (lt_irrefl 0)
  · exact h0

theorem Pst_nonneg (h : ParamRange q d B) (s t : Fin (phases h).N) (i j : Fin q × Fin q) :
    0 ≤ Pst (phases h) B s t i j :=
  mul_nonneg (Qtab_nonneg _ h.hB0 h.hq2 _ _ _) (Qtab_nonneg _ h.hB0 h.hq2 _ _ _)

theorem sum_Pst (h : ParamRange q d B) (s t : Fin (phases h).N) :
    ∑ i, ∑ j, Pst (phases h) B s t i j = 1 := by
  have e : ∑ i : Fin q × Fin q, ∑ j : Fin q × Fin q, Pst (phases h) B s t i j =
      ∑ i, ∑ j, proj1 (Pst (phases h) B s t) i j := by
    simp only [proj1, Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
  rw [e, proj1_Pst, sum_Qtab _ h.hq2 h.hB0]

theorem Pst_allowed (h : ParamRange q d B) (s t : Fin (phases h).N) :
    Allowed (TT q B) (Pst (phases h) B s t) where
  nonneg := Pst_nonneg h s t
  sum_one := sum_Pst h s t
  supp i j hij := by
    have h1 := Pst_nonneg h s t i j
    unfold Pst at hij
    have ha := Qtab_nonneg (phases h) h.hB0 h.hq2 s i.1 j.1
    have hb := Qtab_nonneg (phases h) h.hB0 h.hq2 t i.2 j.2
    have hpa : 0 < (phases h).Qtab B s i.1 j.1 := by
      rcases ha.eq_or_lt with h0 | h0
      · rw [← h0, zero_mul] at hij; exact absurd hij (lt_irrefl 0)
      · exact h0
    have hpb : 0 < (phases h).Qtab B t i.2 j.2 := by
      rcases hb.eq_or_lt with h0 | h0
      · rw [← h0, mul_zero] at hij; exact absurd hij (lt_irrefl 0)
      · exact h0
    exact mul_pos (Qtab_pos_K_pos h.hB0 _ hpa) (Qtab_pos_K_pos h.hB0 _ hpb)

theorem Phi_Pst (h : ParamRange q d B) (s t : Fin (phases h).N) :
    Phi (TT q B) (Pst (phases h) B s t) d = 2 * Mexp q d B := by
  obtain ⟨α, β, hαβ, hx, hy⟩ := phases_spec h s
  obtain ⟨α', β', hαβ', hx', hy'⟩ := phases_spec h t
  have ht := phases_table h hαβ s hx hy
  have ht' := phases_table h hαβ' t hx' hy'
  exact (twoReplica_Phi_eq_max_iff h.hq h.hB0 h.hd1 (Pst_allowed h s t)).2
    ⟨α, β, α', β', hαβ, hαβ', by funext i j; simp only [Pst, ht, ht']⟩

end

end Potts.Hardness.Ports.AsymTerminal
