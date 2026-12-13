import Potts.Hardness.Ports.AsymTerminalAuxConc1

/-!
# Layer (ii), §3 helpers: concentration of the deficient model

`deficient_concentration`: for every `δ > 0`, the deficient `Z_H²`-tilted two-replica mass
whose joint edge table is at distance `≥ δ` from all products `Q_s ⊗ Q_t` is `o(1)` relative
to the deficient normaliser (02 §1, "Compactness therefore implies convergence of the
normalized joint edge table in probability to the finite set of product optimizers").

Proof: by `BadD_le`, `Zd_ge` and `typeSum_eq`, the ratio is at most
`2 B^{-2m} Σ_{bad types} W e^{Σ N log T} / (W* e^{Σ N* log T})`. Every bad type with at most
`m` defects has exponent `≤ n(2M - γ) + O(log n)` (`phi_gap`, `typeWeight_mul_exp_le`), and
the rounded product type `N* ≈ nΔ (Q_s ⊗ Q_s)` has exponent `≥ n(2M - γ/2) - O(log n)`
(`exists_round`, continuity of `Φ`, `typeWeight_mul_exp_ge`); there are polynomially many
types.
-/

open Finset Filter Topology
open scoped Classical

namespace Potts.Hardness.Ports.AsymTerminal

open Potts.Hardness.Ports

noncomputable section

variable {q d m : ℕ} {B : ℝ}

/-- The constant of the type exponent. -/
abbrev Cst (q : ℕ) : ℝ := ((Fintype.card (Fin q × Fin q) : ℝ) + 2) ^ 2

theorem typeTable_nonneg (n d : ℕ) (N : Fin q × Fin q → Fin q × Fin q → ℕ) (i j : Fin q × Fin q) :
    0 ≤ typeTable n d N i j := by
  unfold typeTable; positivity

theorem sum_typeTable {n : ℕ} (hn : 0 < n) {A D : Fin q × Fin q → ℕ}
    {N : Fin q × Fin q → Fin q × Fin q → ℕ} (hc : TypeCons n d A D N) :
    ∑ i, ∑ j, typeTable n d N i j = 1 := by
  obtain ⟨hA, -, hrow, -⟩ := hc
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsum : ∑ i, ∑ j, (N i j : ℝ) = (n : ℝ) * ((d + 1 : ℕ) : ℝ) := by
    have : ∑ i, ∑ j, N i j = n * (d + 1) := by
      simp_rw [hrow]; rw [← mul_sum, hA, mul_comm]
    exact_mod_cast this
  simp only [typeTable]
  simp_rw [← sum_div]
  rw [hsum, div_self (by positivity)]

theorem forbMass_typeTable (n d : ℕ) (N : Fin q × Fin q → Fin q × Fin q → ℕ) :
    forbMass q B (typeTable n d N) = forbCount q B N / ((n : ℝ) * ((d + 1 : ℕ) : ℝ)) := by
  unfold forbMass forbCount typeTable
  rw [sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_div]
  refine sum_congr rfl fun j _ => ?_
  ring

/-- **Upper bound** for the bad intact type sum. -/
theorem U_le (h : ParamRange q d B) (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ γ > 0, ∀ᶠ n : ℕ in atTop,
      ∑ X : Fin n → Fin q × Fin q, ∑ Y : Fin n → Fin q × Fin q, ∑ σ : Cfg n (d + 1),
          gU q d m B δ n (typ X Y σ) ≤
        ((#(NC (Fin q × Fin q) (n * (d + 1))) : ℕ) : ℝ) * ((#(AC (Fin q × Fin q) n) : ℕ) : ℝ) *
          ((#(AC (Fin q × Fin q) n) : ℕ) : ℝ) *
          (((n * (d + 1)).factorial : ℝ) * Real.exp (n * (2 * Mexp q d B - γ) +
            Cst q * (1 + Real.log ((n * (d + 1) : ℕ) + 1)))) := by
  obtain ⟨γ, hγ, hgap⟩ := phi_gap h hδ
  refine ⟨γ, hγ, ?_⟩
  filter_upwards [eventually_ge_atTop (⌈(m : ℝ) / γ⌉₊ + 1)] with n hn
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hmn : (m : ℝ) / n ≤ γ := by
    have h1 : (m : ℝ) / γ < n := by
      have := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hn
      calc (m : ℝ) / γ ≤ ⌈(m : ℝ) / γ⌉₊ := Nat.le_ceil _
        _ < n := by exact_mod_cast this
    rw [div_le_iff₀ hn']
    rw [div_lt_iff₀ hγ] at h1
    linarith
  set Bnd : ℝ := ((n * (d + 1)).factorial : ℝ) * Real.exp (n * (2 * Mexp q d B - γ) +
    Cst q * (1 + Real.log ((n * (d + 1) : ℕ) + 1))) with hBnd
  have hBnd0 : 0 ≤ Bnd := by positivity
  have hterm : ∀ N A D, (if TypeCons n d A D N then typeWeight n d A D N *
      gU q d m B δ n N else 0) ≤ Bnd := by
    intro N A D
    split_ifs with hc
    · obtain ⟨hA, hD, hrow, hcol⟩ := hc
      unfold gU
      split_ifs with hg
      · have hle := typeWeight_mul_exp_le (d := d) hn0 hA hrow hcol (TT q B)
        have hforb : forbMass q B (typeTable n d N) ≤ γ := by
          rw [forbMass_typeTable]
          have hF0 : 0 ≤ forbCount q B N := sum_nonneg fun i _ => sum_nonneg fun j _ =>
            mul_nonneg (by split_ifs <;> norm_num) (Nat.cast_nonneg _)
          have hd1 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by
            exact_mod_cast Nat.succ_pos d
          calc forbCount q B N / ((n : ℝ) * ((d + 1 : ℕ) : ℝ)) ≤ (m : ℝ) / n := by
                rw [div_le_div_iff₀ (by positivity) hn']
                calc forbCount q B N * n ≤ (m : ℝ) * n :=
                      mul_le_mul_of_nonneg_right hg.2 hn'.le
                  _ ≤ (m : ℝ) * ((n : ℝ) * ((d + 1 : ℕ) : ℝ)) := by
                      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg m)
                      nlinarith
            _ ≤ γ := hmn
        have hPhi := hgap (typeTable n d N) (typeTable_nonneg n d N)
          (sum_typeTable hn0 ⟨hA, hD, hrow, hcol⟩) hg.1 hforb
        refine hle.trans ?_
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        have := mul_le_mul_of_nonneg_left hPhi hn'.le
        linarith
      · rw [mul_zero]; exact hBnd0
    · exact hBnd0
  rw [typeSum_eq]
  calc ∑ N ∈ NC (Fin q × Fin q) (n * (d + 1)), ∑ A ∈ AC (Fin q × Fin q) n,
        ∑ D ∈ AC (Fin q × Fin q) n,
          (if TypeCons n d A D N then typeWeight n d A D N * gU q d m B δ n N else 0)
      ≤ ∑ _N ∈ NC (Fin q × Fin q) (n * (d + 1)), ∑ _A ∈ AC (Fin q × Fin q) n,
          ∑ _D ∈ AC (Fin q × Fin q) n, Bnd :=
        sum_le_sum fun N _ => sum_le_sum fun A _ => sum_le_sum fun D _ => hterm N A D
    _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring

theorem le_triple_sum {α β γ' : Type*} (s : Finset α) (t : Finset β) (u : Finset γ')
    (f : α → β → γ' → ℝ) (hf : ∀ a b c, 0 ≤ f a b c) {a : α} {b : β} {c : γ'} (ha : a ∈ s)
    (hb : b ∈ t) (hc : c ∈ u) : f a b c ≤ ∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, f a b c := by
  calc f a b c ≤ ∑ c ∈ u, f a b c := single_le_sum (fun c _ => hf a b c) hc
    _ ≤ ∑ b ∈ t, ∑ c ∈ u, f a b c :=
        single_le_sum (f := fun b => ∑ c ∈ u, f a b c)
          (fun b _ => sum_nonneg fun c _ => hf a b c) hb
    _ ≤ ∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, f a b c :=
        single_le_sum (f := fun a => ∑ b ∈ t, ∑ c ∈ u, f a b c)
          (fun a _ => sum_nonneg fun b _ => sum_nonneg fun c _ => hf a b c) ha

theorem typeWeight_nonneg (n d : ℕ) (A D : Fin q × Fin q → ℕ)
    (N : Fin q × Fin q → Fin q × Fin q → ℕ) : 0 ≤ typeWeight n d A D N := by
  unfold typeWeight; positivity

/-- **Lower bound** for the intact type sum (first moment at a product saddle). -/
theorem L_ge (h : ParamRange q d B) (s₀ : Fin (phases h).N) {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ n : ℕ in atTop,
      ((n * (d + 1)).factorial : ℝ) * Real.exp (n * (2 * Mexp q d B - γ) -
          Cst q * (1 + Real.log ((n * (d + 1) : ℕ) + 1))) ≤
        ∑ X : Fin n → Fin q × Fin q, ∑ Y : Fin n → Fin q × Fin q, ∑ σ : Cfg n (d + 1),
          gL q B (typ X Y σ) := by
  set P := Pst (phases h) B s₀ s₀ with hP
  have hPhiP := Phi_Pst h s₀ s₀
  obtain ⟨ρ, hρ, hcont⟩ := Metric.continuousAt_iff.1
    (continuous_Phi (TT q B) d).continuousAt γ hγ
  set r : ℕ := Fintype.card ((Fin q × Fin q) × (Fin q × Fin q)) with hr
  filter_upwards [eventually_ge_atTop (⌈(r : ℝ) / ρ⌉₊ + 1)] with n hn
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hrn : (r : ℝ) / n < ρ := by
    have h1 : (r : ℝ) / ρ < n := by
      have := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hn
      calc (r : ℝ) / ρ ≤ ⌈(r : ℝ) / ρ⌉₊ := Nat.le_ceil _
        _ < n := by exact_mod_cast this
    rw [div_lt_iff₀ hn']
    rw [div_lt_iff₀ hρ] at h1
    linarith
  have hPal := Pst_allowed h s₀ s₀
  obtain ⟨M, hMsum, hMsupp, hMerr⟩ := exists_round
    (fun c : (Fin q × Fin q) × (Fin q × Fin q) => P c.1 c.2) (fun c => hPal.nonneg _ _)
    (by rw [Fintype.sum_prod_type]; exact hPal.sum_one) n
  set N : Fin q × Fin q → Fin q × Fin q → ℕ := fun i j => (d + 1) * M (i, j) with hN
  set A : Fin q × Fin q → ℕ := fun i => ∑ j, M (i, j) with hAdef
  set D : Fin q × Fin q → ℕ := fun j => ∑ i, M (i, j) with hDdef
  have hA : ∑ i, A i = n := by
    calc ∑ i, A i = ∑ i, ∑ j, M (i, j) := rfl
      _ = ∑ c, M c := (Fintype.sum_prod_type M).symm
      _ = n := hMsum
  have hD : ∑ j, D j = n := by
    calc ∑ j, D j = ∑ j, ∑ i, M (i, j) := rfl
      _ = ∑ i, ∑ j, M (i, j) := sum_comm
      _ = ∑ c, M c := (Fintype.sum_prod_type M).symm
      _ = n := hMsum
  have hrow : ∀ i, ∑ j, N i j = (d + 1) * A i := fun i => by simp only [hN, hAdef, mul_sum]
  have hcol : ∀ j, ∑ i, N i j = (d + 1) * D j := fun j => by simp only [hN, hDdef, mul_sum]
  have hcons : TypeCons n d A D N := ⟨hA, hD, hrow, hcol⟩
  have hMle : ∀ c, M c ≤ n := fun c => by
    rw [← hMsum]; exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ c)
  have hNmem : N ∈ NC (Fin q × Fin q) (n * (d + 1)) := by
    simp only [NC, Fintype.mem_piFinset, mem_range]
    intro i j
    have := Nat.mul_le_mul_left (d + 1) (hMle (i, j))
    simp only [hN]; rw [mul_comm n]; omega
  have hAmem : A ∈ AC (Fin q × Fin q) n := by
    simp only [AC, Fintype.mem_piFinset, mem_range]
    intro i
    have : A i ≤ n := by
      rw [← hA]; exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
    omega
  have hDmem : D ∈ AC (Fin q × Fin q) n := by
    simp only [AC, Fintype.mem_piFinset, mem_range]
    intro j
    have : D j ≤ n := by
      rw [← hD]; exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j)
    omega
  have hforb : forbCount q B N = 0 := by
    unfold forbCount
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
    split_ifs with hT
    · rcases Nat.eq_zero_or_pos (M (i, j)) with h0 | h0
      · simp [hN, h0]
      · exfalso
        have := hPal.supp i j (hMsupp (i, j) h0)
        rw [hT] at this; exact lt_irrefl 0 this
    · ring
  have hdist : dist (typeTable n d N) P < ρ := by
    refine lt_of_le_of_lt (dist_le_of_entry (by positivity) fun i j => ?_) hrn
    have e : typeTable n d N i j - P i j = ((M (i, j) : ℝ) - n * P i j) / n := by
      simp only [typeTable, hN]; push_cast; field_simp
    rw [e, abs_div, abs_of_pos hn', div_le_div_iff_of_pos_right hn']
    exact hMerr (i, j)
  have hPhi : 2 * Mexp q d B - γ ≤ Phi (TT q B) (typeTable n d N) d := by
    have := hcont hdist
    rw [Real.dist_eq, hPhiP, abs_lt] at this
    linarith
  calc ((n * (d + 1)).factorial : ℝ) * Real.exp (n * (2 * Mexp q d B - γ) -
          Cst q * (1 + Real.log ((n * (d + 1) : ℕ) + 1)))
      ≤ ((n * (d + 1)).factorial : ℝ) * Real.exp (n * Phi (TT q B) (typeTable n d N) d -
          Cst q * (1 + Real.log ((n * (d + 1) : ℕ) + 1))) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        have := mul_le_mul_of_nonneg_left hPhi hn'.le
        linarith
    _ ≤ typeWeight n d A D N * Real.exp (logInt q B N) :=
        typeWeight_mul_exp_ge (d := d) hn0 hA hrow hcol (TT q B)
    _ = (if TypeCons n d A D N then typeWeight n d A D N * gL q B N else 0) := by
        rw [if_pos hcons]; unfold gL; rw [if_pos hforb]
    _ ≤ ∑ N' ∈ NC (Fin q × Fin q) (n * (d + 1)), ∑ A' ∈ AC (Fin q × Fin q) n,
          ∑ D' ∈ AC (Fin q × Fin q) n,
            (if TypeCons n d A' D' N' then typeWeight n d A' D' N' * gL q B N' else 0) :=
        le_triple_sum _ _ _ (fun N' A' D' =>
          if TypeCons n d A' D' N' then typeWeight n d A' D' N' * gL q B N' else 0)
          (fun N' A' D' => by
            split_ifs
            · exact mul_nonneg (typeWeight_nonneg _ _ _ _ _) (gL_nonneg _)
            · exact le_rfl) hNmem hAmem hDmem
    _ = _ := (typeSum_eq _).symm

/-- `K (n+1)^k e^{-cn} → 0`. -/
theorem tendsto_poly_mul_exp (K : ℝ) (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => K * ((n : ℝ) + 1) ^ k * Real.exp (-(c * n))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => x ^ k * Real.exp (-(c * x))) atTop (𝓝 0) := by
    have := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp (tendsto_id.const_mul_atTop hc)
    have h2 := this.const_mul ((c ^ k)⁻¹)
    rw [mul_zero] at h2
    refine h2.congr fun x => ?_
    simp only [Function.comp, id, mul_pow]
    field_simp
  have h3 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have h4 := (h1.comp h3).const_mul (K * Real.exp c)
  rw [mul_zero] at h4
  refine h4.congr fun n => ?_
  simp only [Function.comp]
  have : Real.exp (-(c * n)) = Real.exp c * Real.exp (-(c * ((n : ℝ) + 1))) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [this]; ring

theorem ratio_bound_abstract {Bad Z P lam cp F a b U L : ℝ} (hBad : Bad ≤ P * lam * U)
    (hU : U ≤ cp * (F * Real.exp a)) (hZ : P / 2 * L ≤ Z) (hL : F * Real.exp b ≤ L)
    (hP : 0 < P) (hF : 0 < F) (hlam : 0 ≤ lam) (hcp : 0 ≤ cp) :
    Bad / Z ≤ 2 * lam * cp * Real.exp (a - b) := by
  have hLpos : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hZpos : 0 < Z := lt_of_lt_of_le (by positivity) hZ
  rw [div_le_iff₀ hZpos]
  have e1 : Bad ≤ P * lam * (cp * (F * Real.exp a)) :=
    hBad.trans (mul_le_mul_of_nonneg_left hU (by positivity))
  have e2 : P / 2 * (F * Real.exp b) ≤ Z :=
    (mul_le_mul_of_nonneg_left hL (by positivity)).trans hZ
  have e3 : P * lam * (cp * (F * Real.exp a)) =
      2 * lam * cp * Real.exp (a - b) * (P / 2 * (F * Real.exp b)) := by
    have : Real.exp a = Real.exp (a - b) * Real.exp b := by rw [← Real.exp_add]; ring_nf
    rw [this]; ring
  rw [e3] at e1
  exact e1.trans (mul_le_mul_of_nonneg_left e2 (by positivity))

theorem cp_le (n d r : ℕ) :
    ((((n * (d + 1) + 1) ^ r) ^ r : ℕ) : ℝ) * (((n + 1) ^ r : ℕ) : ℝ) * (((n + 1) ^ r : ℕ) : ℝ) ≤
      ((d : ℝ) + 1) ^ (r * r) * ((n : ℝ) + 1) ^ (r * r + r + r) := by
  push_cast
  have hx : (n : ℝ) * ((d : ℝ) + 1) + 1 ≤ ((d : ℝ) + 1) * ((n : ℝ) + 1) := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    nlinarith
  rw [← pow_mul]
  calc ((n : ℝ) * ((d : ℝ) + 1) + 1) ^ (r * r) * ((n : ℝ) + 1) ^ r * ((n : ℝ) + 1) ^ r
      ≤ (((d : ℝ) + 1) * ((n : ℝ) + 1)) ^ (r * r) * ((n : ℝ) + 1) ^ r * ((n : ℝ) + 1) ^ r := by
        gcongr
    _ = ((d : ℝ) + 1) ^ (r * r) * ((n : ℝ) + 1) ^ (r * r + r + r) := by
        rw [mul_pow, pow_add, pow_add]; ring

theorem exp_Lg_le (n d r : ℕ) :
    Real.exp (2 * (((r : ℝ) + 2) ^ 2 * (1 + Real.log ((n * (d + 1) : ℕ) + 1)))) ≤
      Real.exp (2 * ((r : ℝ) + 2) ^ 2) * ((d : ℝ) + 1) ^ (2 * (r + 2) ^ 2) *
        ((n : ℝ) + 1) ^ (2 * (r + 2) ^ 2) := by
  have hx0 : (0 : ℝ) < ((n * (d + 1) : ℕ) : ℝ) + 1 := by positivity
  have hx : ((n * (d + 1) : ℕ) : ℝ) + 1 ≤ ((d : ℝ) + 1) * ((n : ℝ) + 1) := by
    push_cast
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    nlinarith
  have e : 2 * (((r : ℝ) + 2) ^ 2 * (1 + Real.log ((n * (d + 1) : ℕ) + 1))) =
      2 * ((r : ℝ) + 2) ^ 2 +
        ((2 * (r + 2) ^ 2 : ℕ) : ℝ) * Real.log ((n * (d + 1) : ℕ) + 1) := by
    push_cast; ring
  rw [e, Real.exp_add, Real.exp_nat_mul, Real.exp_log hx0, mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0.le hx _) (Real.exp_pos _).le

/-- **Concentration of the deficient model** (02 §1). -/
theorem deficient_concentration (h : ParamRange q d B) (m : ℕ) (s₀ : Fin (phases h).N)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => BadD q d m B δ n / Zd q d m B n) atTop (𝓝 0) := by
  obtain ⟨γ, hγ, hU⟩ := U_le h m hδ
  have hL := L_ge h s₀ (half_pos hγ)
  have hB := h.hB0
  have hB1 : B ≤ 1 := h.hB1.le
  have hlim := tendsto_poly_mul_exp
    (2 * Real.exp (-(2 * m) * Real.log B) * Real.exp (2 * Cst q) *
      ((d : ℝ) + 1) ^ (Fintype.card (Fin q × Fin q) * Fintype.card (Fin q × Fin q) +
        2 * (Fintype.card (Fin q × Fin q) + 2) ^ 2))
    (Fintype.card (Fin q × Fin q) * Fintype.card (Fin q × Fin q) +
      Fintype.card (Fin q × Fin q) + Fintype.card (Fin q × Fin q) +
      2 * (Fintype.card (Fin q × Fin q) + 2) ^ 2) (half_pos hγ)
  refine squeeze_zero' ?_ ?_ hlim
  · exact Eventually.of_forall fun n => div_nonneg
      (sum_nonneg fun σ _ => sum_nonneg fun e _ => by
        split_ifs
        · exact badW_nonneg hB δ σ e
        · exact le_rfl)
      (sum_nonneg fun σ _ => sum_nonneg fun e _ => by
        split_ifs
        · exact sq_nonneg _
        · exact le_rfl)
  filter_upwards [hU, hL, eventually_ge_atTop (2 * m ^ 2), eventually_ge_atTop 1]
    with n hUn hLn hnm hn1
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
  have hF : (0 : ℝ) < ((n * (d + 1)).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hratio := ratio_bound_abstract (BadD_le (q := q) (d := d) (m := m) hB hB1 δ n) hUn
    (Zd_ge (q := q) (d := d) (m := m) hB hB1 hnm) hLn (by positivity) hF
    (Real.exp_pos _).le (by positivity)
  refine hratio.trans ?_
  have hcp := cp_le n d (Fintype.card (Fin q × Fin q))
  rw [← card_NC, ← card_AC] at hcp
  have hexp := exp_Lg_le n d (Fintype.card (Fin q × Fin q))
  have hsplit : n * (2 * Mexp q d B - γ) + Cst q * (1 + Real.log ((n * (d + 1) : ℕ) + 1)) -
      (n * (2 * Mexp q d B - γ / 2) - Cst q * (1 + Real.log ((n * (d + 1) : ℕ) + 1))) =
      2 * (Cst q * (1 + Real.log ((n * (d + 1) : ℕ) + 1))) + -(γ / 2 * n) := by ring
  rw [hsplit, Real.exp_add]
  set r := Fintype.card (Fin q × Fin q)
  have hlam : 0 ≤ Real.exp (-(2 * m) * Real.log B) := (Real.exp_pos _).le
  have hen : 0 ≤ Real.exp (-(γ / 2 * n)) := (Real.exp_pos _).le
  have hcp0 : (0 : ℝ) ≤ ((#(NC (Fin q × Fin q) (n * (d + 1))) : ℕ) : ℝ) *
      ((#(AC (Fin q × Fin q) n) : ℕ) : ℝ) * ((#(AC (Fin q × Fin q) n) : ℕ) : ℝ) := by positivity
  calc 2 * Real.exp (-(2 * m) * Real.log B) *
        (((#(NC (Fin q × Fin q) (n * (d + 1))) : ℕ) : ℝ) * ((#(AC (Fin q × Fin q) n) : ℕ) : ℝ) *
          ((#(AC (Fin q × Fin q) n) : ℕ) : ℝ)) *
        (Real.exp (2 * (Cst q * (1 + Real.log ((n * (d + 1) : ℕ) + 1)))) *
          Real.exp (-(γ / 2 * n)))
      ≤ 2 * Real.exp (-(2 * m) * Real.log B) *
        (((d : ℝ) + 1) ^ (r * r) * ((n : ℝ) + 1) ^ (r * r + r + r)) *
        (Real.exp (2 * ((r : ℝ) + 2) ^ 2) * ((d : ℝ) + 1) ^ (2 * (r + 2) ^ 2) *
          ((n : ℝ) + 1) ^ (2 * (r + 2) ^ 2) * Real.exp (-(γ / 2 * n))) := by
        gcongr
    _ = 2 * Real.exp (-(2 * m) * Real.log B) * Real.exp (2 * Cst q) *
          ((d : ℝ) + 1) ^ (r * r + 2 * (r + 2) ^ 2) *
          ((n : ℝ) + 1) ^ (r * r + r + r + 2 * (r + 2) ^ 2) * Real.exp (-(γ / 2 * n)) := by
        rw [pow_add, pow_add ((n : ℝ) + 1) (r * r + r + r)]
        ring

/-- The deficient normaliser is eventually positive. -/
theorem Zd_pos (h : ParamRange q d B) (m : ℕ) (s₀ : Fin (phases h).N) :
    ∀ᶠ n : ℕ in atTop, 0 < Zd q d m B n := by
  filter_upwards [L_ge h s₀ one_pos, eventually_ge_atTop (2 * m ^ 2), eventually_ge_atTop 1]
    with n hLn hnm hn1
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
  have hZ := Zd_ge (q := q) (d := d) (m := m) h.hB0 h.hB1.le hnm
  have hF : (0 : ℝ) < ((n * (d + 1)).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hLpos := lt_of_lt_of_le (by positivity) hLn
  exact lt_of_lt_of_le (by positivity) hZ

end

end Potts.Hardness.Ports.AsymTerminal
