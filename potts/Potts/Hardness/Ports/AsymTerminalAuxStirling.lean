import Potts.Hardness.Ports.Entropy

/-!
# Layer (ii), §3 helpers: the type exponent (Stirling)

For a two-sided type `(A, D, N)` on `n` vertices per side with `Δ = d + 1` stubs
(`Σ A = n`, row sums `Σ_j N_ij = Δ A_i`, column sums `Σ_i N_ij = Δ D_j`), the weight

`W = n!² ∏(ΔA_i)! ∏(ΔD_j)! / (∏A_i! ∏D_j! ∏N_ij!)`

(number of spin pairs and matchings of this type, `card_perm_type_mul`) satisfies

`W · exp(Σ N log T) = (nΔ)! · exp(n Φ_T(N/(nΔ)) ± C (1 + log(nΔ+1)))`

with `C = (#χ + 2)²` (`typeWeight_mul_exp_le`, `typeWeight_mul_exp_ge`). The proof uses the
factorial sandwich `(k/e)^k ≤ k! ≤ e (k+1) (k/e)^k`; the linear terms cancel and the
`k log k` terms combine into the entropies (with `0 log 0 = 0`, as in `Real.log`).
-/

open Finset Real

namespace Potts.Hardness.Ports.AsymTerminal

noncomputable section

/-! ### Factorial sandwich -/

theorem factorial_lower (k : ℕ) : ((k : ℝ) / Real.exp 1) ^ k ≤ (k.factorial : ℝ) := by
  have h := Real.pow_div_factorial_le_exp (x := (k : ℝ)) (by positivity) k
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  rw [div_le_iff₀ hf] at h
  rw [div_pow, div_le_iff₀ (pow_pos (Real.exp_pos 1) k), ← Real.exp_nat_mul, mul_one]
  linarith

theorem factorial_upper (k : ℕ) :
    (k.factorial : ℝ) ≤ Real.exp 1 * ((k : ℝ) + 1) * ((k : ℝ) / Real.exp 1) ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [Nat.factorial_zero, Nat.cast_one, CharP.cast_eq_zero, zero_add, mul_one,
      pow_zero]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hanti : Stirling.stirlingSeq (j + 1) ≤ Stirling.stirlingSeq 1 :=
      Stirling.stirlingSeq'_antitone (Nat.zero_le j)
    rw [Stirling.stirlingSeq_one] at hanti
    unfold Stirling.stirlingSeq at hanti
    have hpos : (0 : ℝ) < √(2 * ((j + 1 : ℕ) : ℝ)) * (((j + 1 : ℕ) : ℝ) / Real.exp 1) ^ (j + 1) := by
      positivity
    rw [div_le_iff₀ hpos] at hanti
    have hs : √(2 * ((j + 1 : ℕ) : ℝ)) = √2 * √((j + 1 : ℕ) : ℝ) := by
      rw [Real.sqrt_mul (by norm_num)]
    rw [hs] at hanti
    have h2 : (0 : ℝ) < √2 := by positivity
    have hsq : √((j + 1 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) + 1 := by
      have := Real.sqrt_le_sqrt (show ((j + 1 : ℕ) : ℝ) ≤ (((j + 1 : ℕ) : ℝ) + 1) ^ 2 by
        nlinarith)
      rwa [Real.sqrt_sq (by positivity)] at this
    have hP : (0 : ℝ) ≤ (((j + 1 : ℕ) : ℝ) / Real.exp 1) ^ (j + 1) := by positivity
    calc (((j + 1).factorial : ℕ) : ℝ)
        ≤ Real.exp 1 / √2 * (√2 * √((j + 1 : ℕ) : ℝ) *
            (((j + 1 : ℕ) : ℝ) / Real.exp 1) ^ (j + 1)) := hanti
      _ = Real.exp 1 * √((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) / Real.exp 1) ^ (j + 1) := by
          field_simp
      _ ≤ Real.exp 1 * (((j + 1 : ℕ) : ℝ) + 1) * (((j + 1 : ℕ) : ℝ) / Real.exp 1) ^ (j + 1) := by
          gcongr

/-- The Stirling remainder `log k! - (k log k - k)`. -/
def stirRem (k : ℕ) : ℝ := Real.log (k.factorial : ℝ) - ((k : ℝ) * Real.log k - k)

theorem stirRem_nonneg (k : ℕ) : 0 ≤ stirRem k := by
  unfold stirRem
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have h := factorial_lower k
  have hpos : (0 : ℝ) < ((k : ℝ) / Real.exp 1) ^ k := by positivity
  have := Real.log_le_log hpos h
  rw [Real.log_pow, Real.log_div (by positivity) (Real.exp_pos 1).ne', Real.log_exp] at this
  have e : (k : ℝ) * (Real.log k - 1) = k * Real.log k - k := by ring
  linarith

theorem stirRem_le (k : ℕ) : stirRem k ≤ 1 + Real.log ((k : ℝ) + 1) := by
  unfold stirRem
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have h := factorial_upper k
  have hpos : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have := Real.log_le_log hpos h
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_exp, Real.log_pow, Real.log_div hk'.ne' (Real.exp_pos 1).ne', Real.log_exp] at this
  have e : ((k : ℕ) : ℝ) * (Real.log k - 1) = k * Real.log k - k := by ring
  linarith

theorem stirRem_le' {k K : ℕ} (hk : k ≤ K) : stirRem k ≤ 1 + Real.log ((K : ℝ) + 1) := by
  refine (stirRem_le k).trans ?_
  have : ((k : ℝ) + 1) ≤ (K : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hk 1
  have := Real.log_le_log (by positivity) this
  linarith

/-! ### Entropy of scaled counts -/

theorem sum_negMulLog_scale {ι : Type*} [Fintype ι] (L : ℝ) (p : ι → ℝ) (hp : ∑ i, p i = 1) :
    ∑ i, negMulLog (L * p i) = negMulLog L + L * ∑ i, negMulLog (p i) := by
  simp_rw [negMulLog_mul]
  rw [sum_add_distrib, ← sum_mul, hp, one_mul, mul_sum]

variable {χ : Type*} [Fintype χ]

/-- The entropy part of the type exponent (`Φ_T` without the interaction term). -/
def entPart (d : ℕ) (P : χ → χ → ℝ) : ℝ :=
  -(d : ℝ) * (ent (rowM P) + ent (colM P)) + ((d : ℝ) + 1) * ent2 P

theorem Phi_eq_entPart (T P : χ → χ → ℝ) (d : ℕ) :
    Phi T P d = entPart d P + ((d : ℝ) + 1) * ∑ i, ∑ j, P i j * Real.log (T i j) := by
  unfold Phi entPart; ring

/-- The normalized table `N / (n Δ)` of a count matrix. -/
def typeTable (n d : ℕ) (N : χ → χ → ℕ) : χ → χ → ℝ :=
  fun i j => (N i j : ℝ) / ((n : ℝ) * ((d + 1 : ℕ) : ℝ))

/-- The type weight `n!² ∏(ΔA)! ∏(ΔD)! / (∏A! ∏D! ∏N!)`. -/
def typeWeight (n d : ℕ) (A D : χ → ℕ) (N : χ → χ → ℕ) : ℝ :=
  (n.factorial : ℝ) ^ 2 * (∏ i, (((d + 1) * A i).factorial : ℝ)) *
      (∏ j, (((d + 1) * D j).factorial : ℝ)) /
    ((∏ i, ((A i).factorial : ℝ)) * (∏ j, ((D j).factorial : ℝ)) *
      ∏ i, ∏ j, ((N i j).factorial : ℝ))

/-- `log` of the type weight relative to `(nΔ)!`. -/
def logTypeWeight (n d : ℕ) (A D : χ → ℕ) (N : χ → χ → ℕ) : ℝ :=
  2 * Real.log (n.factorial : ℝ) + ∑ i, Real.log (((d + 1) * A i).factorial : ℝ) +
    ∑ j, Real.log (((d + 1) * D j).factorial : ℝ) - ∑ i, Real.log ((A i).factorial : ℝ) -
    ∑ j, Real.log ((D j).factorial : ℝ) - ∑ i, ∑ j, Real.log ((N i j).factorial : ℝ) -
    Real.log ((n * (d + 1)).factorial : ℝ)

theorem typeWeight_eq (n d : ℕ) (A D : χ → ℕ) (N : χ → χ → ℕ) :
    typeWeight n d A D N =
      Real.exp (logTypeWeight n d A D N) * ((n * (d + 1)).factorial : ℝ) := by
  have hf : ∀ k : ℕ, (0 : ℝ) < k.factorial := fun k => by exact_mod_cast Nat.factorial_pos k
  have hW : 0 < typeWeight n d A D N := by
    unfold typeWeight
    refine div_pos (mul_pos (mul_pos (pow_pos (hf _) 2) (prod_pos fun i _ => hf _))
      (prod_pos fun j _ => hf _)) (mul_pos (mul_pos (prod_pos fun i _ => hf _)
      (prod_pos fun j _ => hf _)) (prod_pos fun i _ => prod_pos fun j _ => hf _))
  have hlog : Real.log (typeWeight n d A D N) =
      logTypeWeight n d A D N + Real.log ((n * (d + 1)).factorial : ℝ) := by
    unfold typeWeight logTypeWeight
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_prod (fun i _ => (hf _).ne'), Real.log_prod (fun i _ => (hf _).ne'),
      Real.log_prod (fun i _ => (hf _).ne'), Real.log_prod (fun i _ => (hf _).ne'),
      Real.log_prod (fun i _ => (prod_pos fun j _ => hf _).ne')]
    simp_rw [Real.log_prod (fun j _ => (hf _).ne')]
    push_cast; ring
  rw [← Real.exp_log hW, hlog, Real.exp_add, Real.exp_log (hf _)]

/-- The Stirling remainder combination of a type. -/
def typeRem (n d : ℕ) (A D : χ → ℕ) (N : χ → χ → ℕ) : ℝ :=
  2 * stirRem n + ∑ i, stirRem ((d + 1) * A i) + ∑ j, stirRem ((d + 1) * D j) -
    ∑ i, stirRem (A i) - ∑ j, stirRem (D j) - ∑ i, ∑ j, stirRem (N i j) - stirRem (n * (d + 1))

theorem log_factorial_dec (k : ℕ) :
    Real.log (k.factorial : ℝ) = -negMulLog (k : ℝ) - k + stirRem k := by
  unfold stirRem negMulLog; ring

/-- Main identity: the `k log k` parts combine into `n Ent(N/(nΔ))`. -/
theorem logTypeWeight_eq {n d : ℕ} (hn : 0 < n) {A D : χ → ℕ} {N : χ → χ → ℕ}
    (hA : ∑ i, A i = n) (hD : ∑ j, D j = n) (hrow : ∀ i, ∑ j, N i j = (d + 1) * A i)
    (hcol : ∀ j, ∑ i, N i j = (d + 1) * D j) :
    logTypeWeight n d A D N = n * entPart d (typeTable n d N) + typeRem n d A D N := by
  set P := typeTable n d N with hP
  set L : ℝ := (n : ℝ) * ((d : ℝ) + 1) with hLdef
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hL : 0 < L := mul_pos hn' (by positivity)
  have hrowR : ∀ i, ∑ j, (N i j : ℝ) = ((d : ℝ) + 1) * A i := fun i => by
    have := congr_arg (fun k : ℕ => (k : ℝ)) (hrow i); push_cast at this; exact this
  have hcolR : ∀ j, ∑ i, (N i j : ℝ) = ((d : ℝ) + 1) * D j := fun j => by
    have := congr_arg (fun k : ℕ => (k : ℝ)) (hcol j); push_cast at this; exact this
  have hAR : ∑ i, (A i : ℝ) = n := by exact_mod_cast hA
  have hDR : ∑ j, (D j : ℝ) = n := by exact_mod_cast hD
  have hPc : ∀ i j, P i j = (N i j : ℝ) / L := fun i j => by
    simp only [hP, typeTable, hLdef]; push_cast; ring
  have hrowM : ∀ i, rowM P i = (A i : ℝ) / n := fun i => by
    simp only [rowM, hPc, ← sum_div, hrowR, hLdef]; field_simp
  have hcolM : ∀ j, colM P j = (D j : ℝ) / n := fun j => by
    simp only [colM, hPc, ← sum_div, hcolR, hLdef]; field_simp
  have hsr : ∑ i, rowM P i = 1 := by
    simp only [hrowM, ← sum_div, hAR]; field_simp
  have hsc : ∑ j, colM P j = 1 := by
    simp only [hcolM, ← sum_div, hDR]; field_simp
  have hsP : ∑ i, ∑ j, P i j = 1 := by
    simp only [hPc, ← sum_div, hrowR, ← mul_sum, hAR, hLdef]; field_simp
  have hsP' : ∑ p : χ × χ, P p.1 p.2 = 1 := by rw [Fintype.sum_prod_type]; exact hsP
  have eA : ∀ i, (A i : ℝ) = n * rowM P i := fun i => by rw [hrowM]; field_simp
  have eD : ∀ j, (D j : ℝ) = n * colM P j := fun j => by rw [hcolM]; field_simp
  have eΔA : ∀ i, (((d + 1) * A i : ℕ) : ℝ) = L * rowM P i :=
    fun i => by rw [hrowM, hLdef]; push_cast; field_simp
  have eΔD : ∀ j, (((d + 1) * D j : ℕ) : ℝ) = L * colM P j :=
    fun j => by rw [hcolM, hLdef]; push_cast; field_simp
  have eN : ∀ i j, (N i j : ℝ) = L * P i j := fun i j => by
    rw [hPc]; field_simp
  have eK : ((n * (d + 1) : ℕ) : ℝ) = L := by rw [hLdef]; push_cast; ring
  have hnA : ∑ i, negMulLog (A i : ℝ) = negMulLog n + n * ent (rowM P) := by
    simp_rw [eA]; rw [sum_negMulLog_scale _ _ hsr]; rfl
  have hnD : ∑ j, negMulLog (D j : ℝ) = negMulLog n + n * ent (colM P) := by
    simp_rw [eD]; rw [sum_negMulLog_scale _ _ hsc]; rfl
  have hnΔA : ∑ i, negMulLog (((d + 1) * A i : ℕ) : ℝ) = negMulLog L + L * ent (rowM P) := by
    simp_rw [eΔA]; rw [sum_negMulLog_scale _ _ hsr]; rfl
  have hnΔD : ∑ j, negMulLog (((d + 1) * D j : ℕ) : ℝ) = negMulLog L + L * ent (colM P) := by
    simp_rw [eΔD]; rw [sum_negMulLog_scale _ _ hsc]; rfl
  have hnN : ∑ i, ∑ j, negMulLog (N i j : ℝ) = negMulLog L + L * ent2 P := by
    simp_rw [eN]
    have := sum_negMulLog_scale L (fun p : χ × χ => P p.1 p.2) hsP'
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at this
    rw [this]; rfl
  have hlinA : ∑ i, (((d + 1) * A i : ℕ) : ℝ) = L := by
    simp_rw [eΔA]; rw [← mul_sum, hsr, mul_one]
  have hlinD : ∑ j, (((d + 1) * D j : ℕ) : ℝ) = L := by
    simp_rw [eΔD]; rw [← mul_sum, hsc, mul_one]
  have hlinN : ∑ i, ∑ j, (N i j : ℝ) = L := by
    simp_rw [eN, ← mul_sum]; rw [hsP, mul_one]
  have hL' : L = (n : ℝ) * d + n := by rw [hLdef]; ring
  unfold logTypeWeight entPart typeRem
  simp only [log_factorial_dec, sum_add_distrib, sum_sub_distrib, sum_neg_distrib]
  rw [hnA, hnD, hnΔA, hnΔD, hnN, hlinA, hlinD, hlinN, hAR, hDR, eK, hL']
  ring

/-- Bounds on the remainder combination. -/
theorem abs_typeRem_le {n d : ℕ} {A D : χ → ℕ} {N : χ → χ → ℕ}
    (hA : ∑ i, A i = n) (hD : ∑ j, D j = n) (hrow : ∀ i, ∑ j, N i j = (d + 1) * A i) :
    |typeRem n d A D N| ≤
      ((Fintype.card χ : ℝ) + 2) ^ 2 * (1 + Real.log ((n * (d + 1) : ℕ) + 1)) := by
  set K : ℕ := n * (d + 1) with hK
  set r : ℝ := (Fintype.card χ : ℝ) with hr
  set Lg : ℝ := 1 + Real.log ((K : ℝ) + 1) with hLg
  have hAle : ∀ i, A i ≤ n := fun i => by
    rw [← hA]; exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  have hDle : ∀ j, D j ≤ n := fun j => by
    rw [← hD]; exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j)
  have hnK : n ≤ K := by rw [hK]; exact Nat.le_mul_of_pos_right n (Nat.succ_pos d)
  have hΔAle : ∀ i, (d + 1) * A i ≤ K := fun i => by
    rw [hK, mul_comm n]; exact Nat.mul_le_mul_left _ (hAle i)
  have hΔDle : ∀ j, (d + 1) * D j ≤ K := fun j => by
    rw [hK, mul_comm n]; exact Nat.mul_le_mul_left _ (hDle j)
  have hNle : ∀ i j, N i j ≤ K := fun i j => by
    refine le_trans ?_ (hΔAle i)
    rw [← hrow i]; exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j)
  have hb : ∀ k, k ≤ K → 0 ≤ stirRem k ∧ stirRem k ≤ Lg := fun k hk =>
    ⟨stirRem_nonneg k, stirRem_le' hk⟩
  have hsum1 : ∀ f : χ → ℕ, (∀ i, f i ≤ K) →
      0 ≤ ∑ i, stirRem (f i) ∧ ∑ i, stirRem (f i) ≤ r * Lg := by
    intro f hf
    refine ⟨sum_nonneg fun i _ => (hb _ (hf i)).1, ?_⟩
    calc ∑ i, stirRem (f i) ≤ ∑ _i : χ, Lg := sum_le_sum fun i _ => (hb _ (hf i)).2
      _ = r * Lg := by rw [sum_const, card_univ, nsmul_eq_mul]
  have hsum2 : 0 ≤ ∑ i, ∑ j, stirRem (N i j) ∧ ∑ i, ∑ j, stirRem (N i j) ≤ r * (r * Lg) := by
    refine ⟨sum_nonneg fun i _ => (hsum1 _ (hNle i)).1, ?_⟩
    calc ∑ i, ∑ j, stirRem (N i j) ≤ ∑ _i : χ, r * Lg := sum_le_sum fun i _ =>
          (hsum1 _ (hNle i)).2
      _ = r * (r * Lg) := by rw [sum_const, card_univ, nsmul_eq_mul]
  have h1 := hsum1 _ hΔAle
  have h2 := hsum1 _ hΔDle
  have h3 := hsum1 _ fun i => (hAle i).trans hnK
  have h4 := hsum1 _ fun j => (hDle j).trans hnK
  have h5 := hb n hnK
  have h6 := hb K le_rfl
  have hr0 : 0 ≤ r := by positivity
  have hLg0 : 0 ≤ Lg := h5.1.trans h5.2
  have hrL : 0 ≤ r * Lg := mul_nonneg hr0 hLg0
  have hsq : (r + 2) ^ 2 * Lg = r * (r * Lg) + 4 * (r * Lg) + 4 * Lg := by ring
  have hrrL : 0 ≤ r * (r * Lg) := mul_nonneg hr0 hrL
  unfold typeRem
  rw [abs_le]
  constructor
  · linarith [h1.1, h2.1, h3.2, h4.2, hsum2.2, h5.1, h6.2]
  · linarith [h1.2, h2.2, h3.1, h4.1, hsum2.1, h5.2, h6.1]

/-- **Type exponent.** `|log W - log (nΔ)! - n Ent(N/(nΔ))| ≤ C (1 + log (nΔ + 1))`. -/
theorem abs_logTypeWeight_sub_le {n d : ℕ} (hn : 0 < n) {A D : χ → ℕ} {N : χ → χ → ℕ}
    (hA : ∑ i, A i = n) (hrow : ∀ i, ∑ j, N i j = (d + 1) * A i)
    (hcol : ∀ j, ∑ i, N i j = (d + 1) * D j) :
    |logTypeWeight n d A D N - n * entPart d (typeTable n d N)| ≤
      ((Fintype.card χ : ℝ) + 2) ^ 2 * (1 + Real.log ((n * (d + 1) : ℕ) + 1)) := by
  have hD : ∑ j, D j = n := by
    have h1 : ∑ j, (d + 1) * D j = ∑ i, (d + 1) * A i := by
      rw [← sum_congr rfl fun j _ => hcol j, ← sum_congr rfl fun i _ => hrow i, sum_comm]
    rw [← mul_sum, ← mul_sum, hA] at h1
    exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos d) h1
  rw [logTypeWeight_eq hn hA hD hrow hcol, add_sub_cancel_left]
  exact abs_typeRem_le hA hD hrow

/-- Upper bound for the weighted type count. -/
theorem typeWeight_mul_exp_le {n d : ℕ} (hn : 0 < n) {A D : χ → ℕ} {N : χ → χ → ℕ}
    (hA : ∑ i, A i = n) (hrow : ∀ i, ∑ j, N i j = (d + 1) * A i)
    (hcol : ∀ j, ∑ i, N i j = (d + 1) * D j) (T : χ → χ → ℝ) :
    typeWeight n d A D N * Real.exp (∑ i, ∑ j, (N i j : ℝ) * Real.log (T i j)) ≤
      ((n * (d + 1)).factorial : ℝ) * Real.exp (n * Phi T (typeTable n d N) d +
        ((Fintype.card χ : ℝ) + 2) ^ 2 * (1 + Real.log ((n * (d + 1) : ℕ) + 1))) := by
  have h := (abs_le.1 (abs_logTypeWeight_sub_le (d := d) hn hA hrow hcol)).2
  have hint : (n : ℝ) * (((d : ℝ) + 1) * ∑ i, ∑ j, typeTable n d N i j * Real.log (T i j)) =
      ∑ i, ∑ j, (N i j : ℝ) * Real.log (T i j) := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [typeTable]; push_cast; field_simp
  have hexp : (n : ℝ) * Phi T (typeTable n d N) d =
      n * entPart d (typeTable n d N) + ∑ i, ∑ j, (N i j : ℝ) * Real.log (T i j) := by
    rw [Phi_eq_entPart, mul_add, hint]
  rw [typeWeight_eq, hexp, show ∀ a b c : ℝ, Real.exp a * b * Real.exp c = b * Real.exp (a + c)
    from fun a b c => by rw [Real.exp_add]; ring]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  linarith

/-- Lower bound for the weighted type count. -/
theorem typeWeight_mul_exp_ge {n d : ℕ} (hn : 0 < n) {A D : χ → ℕ} {N : χ → χ → ℕ}
    (hA : ∑ i, A i = n) (hrow : ∀ i, ∑ j, N i j = (d + 1) * A i)
    (hcol : ∀ j, ∑ i, N i j = (d + 1) * D j) (T : χ → χ → ℝ) :
    ((n * (d + 1)).factorial : ℝ) * Real.exp (n * Phi T (typeTable n d N) d -
        ((Fintype.card χ : ℝ) + 2) ^ 2 * (1 + Real.log ((n * (d + 1) : ℕ) + 1))) ≤
      typeWeight n d A D N * Real.exp (∑ i, ∑ j, (N i j : ℝ) * Real.log (T i j)) := by
  have h := (abs_le.1 (abs_logTypeWeight_sub_le (d := d) hn hA hrow hcol)).1
  have hint : (n : ℝ) * (((d : ℝ) + 1) * ∑ i, ∑ j, typeTable n d N i j * Real.log (T i j)) =
      ∑ i, ∑ j, (N i j : ℝ) * Real.log (T i j) := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [typeTable]; push_cast; field_simp
  have hexp : (n : ℝ) * Phi T (typeTable n d N) d =
      n * entPart d (typeTable n d N) + ∑ i, ∑ j, (N i j : ℝ) * Real.log (T i j) := by
    rw [Phi_eq_entPart, mul_add, hint]
  rw [typeWeight_eq, hexp, show ∀ a b c : ℝ, Real.exp a * b * Real.exp c = b * Real.exp (a + c)
    from fun a b c => by rw [Real.exp_add]; ring]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  linarith

end

end Potts.Hardness.Ports.AsymTerminal
