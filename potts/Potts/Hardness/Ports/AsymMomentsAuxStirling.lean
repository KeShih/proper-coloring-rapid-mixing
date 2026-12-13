import Potts.Hardness.Ports.AsymDefs

/-!
# Stirling bookkeeping for the type count (3) of 01 (helpers for `AsymMoments`)

With `stir k = exp (k log k - k) = (k/e)^k` we have `stir k ≤ k! ≤ e (k+1) stir k`
(`stir_le_factorial`, `factorial_le_stir`). For a table `N` of edge counts with row sums
`Δ A_i`, column sums `Δ D_j` (`Δ = d + 1`, `Σ A = Σ D = n`) and `Q = N / (Δ n)`, the exact
identity

`stir(n)² ∏ stir(Δ A_i) ∏ stir(Δ D_j) ∏ T^N = ∏ stir(A_i) ∏ stir(D_j) ∏ stir(N_ij) stir(Δ n) e^{n Φ_T(Q)}`

(`stir_identity`) is the entropy computation of 01 (3); the `e^{-k}` factors cancel by
conservation and `Σ k log k` becomes `negMulLog`. Hence the type contribution
`n!² ∏(ΔA)! ∏(ΔD)! ∏T^N / (∏A! ∏D! ∏N! (Δn)!)` is `e^{n Φ_T(Q)}` up to polynomial factors in
both directions (`type_upper`, `type_lower`).
-/

open Finset Real
open scoped Classical

namespace Potts.Hardness.Ports.AsymMoments

open Potts.Hardness Potts.Hardness.Ports

noncomputable section

set_option linter.unusedSectionVars false

/-- `stir k = exp (k log k - k) = (k / e)^k`. -/
def stir (k : ℕ) : ℝ := Real.exp ((k : ℝ) * Real.log k - k)

theorem stir_pos (k : ℕ) : 0 < stir k := Real.exp_pos _

theorem natPow_self_eq_exp (k : ℕ) : ((k : ℝ)) ^ k = Real.exp (k * Real.log k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by exact_mod_cast hk)]
    congr 1; ring

theorem div_exp_pow_eq_stir (k : ℕ) : ((k : ℝ) / Real.exp 1) ^ k = stir k := by
  rw [div_pow, natPow_self_eq_exp, ← Real.exp_nat_mul, mul_one, ← Real.exp_sub]
  rfl

theorem stir_le_factorial (k : ℕ) : stir k ≤ k.factorial := by
  have h := Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  rw [div_le_iff₀ hf] at h
  rw [← div_exp_pow_eq_stir, div_pow, div_le_iff₀ (by positivity), ← Real.exp_nat_mul, mul_one]
  linarith [mul_comm (Real.exp k) (k.factorial : ℝ)]

/-- Upper Stirling bound, uniform including `k = 0` (`Stirling.stirlingSeq'_antitone`). -/
theorem factorial_le_stir (k : ℕ) :
    (k.factorial : ℝ) ≤ Real.exp 1 * (k + 1) * stir k := by
  rw [← div_exp_pow_eq_stir]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [Nat.factorial_zero, Nat.cast_one, CharP.cast_eq_zero, zero_add, mul_one, pow_zero]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h := Stirling.stirlingSeq'_antitone (Nat.zero_le j)
  simp only [Function.comp_apply, Stirling.stirlingSeq_one] at h
  unfold Stirling.stirlingSeq at h
  set x : ℝ := (((j + 1 : ℕ) : ℝ) / Real.exp 1) ^ (j + 1)
  have hx : 0 < x := by positivity
  have hpos : 0 < √(2 * ((j + 1 : ℕ) : ℝ)) * x := by positivity
  rw [div_le_iff₀ hpos] at h
  have hs : √(2 * ((j + 1 : ℕ) : ℝ)) = √2 * √((j + 1 : ℕ) : ℝ) := by
    rw [Real.sqrt_mul (by norm_num)]
  have hs2 : 0 < √(2 : ℝ) := by positivity
  have hsj : √((j + 1 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) + 1 := by
    rw [Real.sqrt_le_iff]; push_cast; constructor <;> nlinarith
  calc ((j + 1).factorial : ℝ) ≤ Real.exp 1 / √2 * (√(2 * ((j + 1 : ℕ) : ℝ)) * x) := h
    _ = Real.exp 1 * √((j + 1 : ℕ) : ℝ) * x := by rw [hs]; field_simp
    _ ≤ Real.exp 1 * (((j + 1 : ℕ) : ℝ) + 1) * x := by gcongr

/-- The uniform polynomial factor `e (K + 1)` for factorials of size at most `K`. -/
theorem factorial_le_stir_of_le {k K : ℕ} (hk : k ≤ K) :
    (k.factorial : ℝ) ≤ Real.exp 1 * ((K : ℝ) + 1) * stir k := by
  refine (factorial_le_stir k).trans ?_
  have : (k : ℝ) ≤ K := by exact_mod_cast hk
  have := stir_pos k
  gcongr

theorem one_le_eK (K : ℕ) : 1 ≤ Real.exp 1 * ((K : ℝ) + 1) := by
  have h1 : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h2 : (1 : ℝ) ≤ (K : ℝ) + 1 := by linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
  nlinarith

/-- `k log k = k log m - m · negMulLog (k / m)`. -/
theorem mul_log_eq (k m : ℝ) (hm : 0 < m) :
    k * Real.log k = k * Real.log m - m * Real.negMulLog (k / m) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [Real.negMulLog, Real.log_div hk hm.ne']
    field_simp
    ring

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **The entropy identity** behind (3) of 01, in real variables. -/
theorem log_identity (T : ι → κ → ℝ) (d : ℕ) (n : ℝ) (hn : 0 < n) (A : ι → ℝ) (D : κ → ℝ)
    (N : ι → κ → ℝ) (hrow : ∀ i, ∑ j, N i j = ((d : ℝ) + 1) * A i)
    (hcol : ∀ j, ∑ i, N i j = ((d : ℝ) + 1) * D j) (hA : ∑ i, A i = n) (hD : ∑ j, D j = n) :
    2 * (n * Real.log n - n) +
        (∑ i, (((d : ℝ) + 1) * A i * Real.log (((d : ℝ) + 1) * A i) - ((d : ℝ) + 1) * A i)) +
        (∑ j, (((d : ℝ) + 1) * D j * Real.log (((d : ℝ) + 1) * D j) - ((d : ℝ) + 1) * D j)) +
        ∑ i, ∑ j, N i j * Real.log (T i j) =
      (∑ i, (A i * Real.log (A i) - A i)) + (∑ j, (D j * Real.log (D j) - D j)) +
        (∑ i, ∑ j, (N i j * Real.log (N i j) - N i j)) +
        (n * ((d : ℝ) + 1) * Real.log (n * ((d : ℝ) + 1)) - n * ((d : ℝ) + 1)) +
        n * Phi T (fun i j => N i j / (n * ((d : ℝ) + 1))) d := by
  set m : ℝ := n * ((d : ℝ) + 1) with hmdef
  have hd : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hm : 0 < m := mul_pos hn hd
  set Q : ι → κ → ℝ := fun i j => N i j / m with hQ
  have hrowQ : ∀ i, rowM Q i = A i / n := by
    intro i
    simp only [rowM, hQ, ← Finset.sum_div, hrow i, hmdef]
    field_simp
  have hcolQ : ∀ j, colM Q j = D j / n := by
    intro j
    simp only [colM, hQ, ← Finset.sum_div, hcol j, hmdef]
    field_simp
  have hrowQ' : ∀ i, rowM Q i = ((d : ℝ) + 1) * A i / m := by
    intro i; rw [hrowQ, hmdef]; field_simp
  have hcolQ' : ∀ j, colM Q j = ((d : ℝ) + 1) * D j / m := by
    intro j; rw [hcolQ, hmdef]; field_simp
  have hNsum : ∑ i, ∑ j, N i j = m := by
    simp_rw [hrow, ← Finset.mul_sum, hA, hmdef]; ring
  -- the six component sums
  have l1 : ∑ i, ((d : ℝ) + 1) * A i = m := by rw [← Finset.mul_sum, hA, hmdef]; ring
  have l2 : ∑ j, ((d : ℝ) + 1) * D j = m := by rw [← Finset.mul_sum, hD, hmdef]; ring
  have s1 : ∑ i, ((d : ℝ) + 1) * A i * Real.log (((d : ℝ) + 1) * A i) =
      m * Real.log m - m * ent (rowM Q) := by
    rw [Finset.sum_congr rfl fun i _ => mul_log_eq (((d : ℝ) + 1) * A i) m hm,
      Finset.sum_sub_distrib, ← Finset.sum_mul, l1, ← Finset.mul_sum]
    congr 2
    unfold ent
    exact Finset.sum_congr rfl fun i _ => by rw [hrowQ']
  have s2 : ∑ i, A i * Real.log (A i) = n * Real.log n - n * ent (rowM Q) := by
    rw [Finset.sum_congr rfl fun i _ => mul_log_eq (A i) n hn,
      Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hA]
    congr 2
    unfold ent
    exact Finset.sum_congr rfl fun i _ => by rw [hrowQ]
  have s3 : ∑ j, ((d : ℝ) + 1) * D j * Real.log (((d : ℝ) + 1) * D j) =
      m * Real.log m - m * ent (colM Q) := by
    rw [Finset.sum_congr rfl fun j _ => mul_log_eq (((d : ℝ) + 1) * D j) m hm,
      Finset.sum_sub_distrib, ← Finset.sum_mul, l2, ← Finset.mul_sum]
    congr 2
    unfold ent
    exact Finset.sum_congr rfl fun j _ => by rw [hcolQ']
  have s4 : ∑ j, D j * Real.log (D j) = n * Real.log n - n * ent (colM Q) := by
    rw [Finset.sum_congr rfl fun j _ => mul_log_eq (D j) n hn,
      Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hD]
    congr 2
    unfold ent
    exact Finset.sum_congr rfl fun j _ => by rw [hcolQ]
  have s5 : ∑ i, ∑ j, N i j * Real.log (N i j) = m * Real.log m - m * ent2 Q := by
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_log_eq (N i j) m hm]
    simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [hNsum]
    rfl
  have s6 : ∑ i, ∑ j, N i j * Real.log (T i j) = m * ∑ i, ∑ j, Q i j * Real.log (T i j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hQ]
    field_simp
  simp only [Finset.sum_sub_distrib]
  rw [s1, s2, s3, s4, s5, s6, l1, l2, hA, hD, hNsum]
  unfold Phi
  rw [hmdef]
  ring

/-- `x^k = exp (k log x)` when `x > 0` or `k = 0`. -/
theorem pow_eq_exp_of_supp {x : ℝ} {k : ℕ} (h : 0 < k → 0 < x) :
    x ^ k = Real.exp (k * Real.log x) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [← Real.rpow_natCast, Real.rpow_def_of_pos (h hk)]
    congr 1; ring

/-- The type exponent of a count table: `Q = N / (n Δ)` as in `edgeTable`. -/
def Qt (n d : ℕ) (N : ι → κ → ℕ) : ι → κ → ℝ :=
  fun i j => (N i j : ℝ) / ((n : ℝ) * ((d + 1 : ℕ) : ℝ))

/-- **Exponentiated identity** (01 (3) after Stirling's formula). -/
theorem stir_identity (T : ι → κ → ℝ) (d n : ℕ) (hn : 0 < n) (A : ι → ℕ) (D : κ → ℕ)
    (N : ι → κ → ℕ) (hrow : ∀ i, ∑ j, N i j = (d + 1) * A i)
    (hcol : ∀ j, ∑ i, N i j = (d + 1) * D j) (hA : ∑ i, A i = n) (hD : ∑ j, D j = n)
    (hT : ∀ i j, 0 < N i j → 0 < T i j) :
    stir n * stir n * (∏ i, stir ((d + 1) * A i)) * (∏ j, stir ((d + 1) * D j)) *
        ∏ i, ∏ j, T i j ^ N i j =
      (∏ i, stir (A i)) * (∏ j, stir (D j)) * (∏ i, ∏ j, stir (N i j)) *
        stir (n * (d + 1)) * Real.exp (n * Phi T (Qt n d N) d) := by
  have hTe : ∏ i, ∏ j, T i j ^ N i j = Real.exp (∑ i, ∑ j, (N i j : ℝ) * Real.log (T i j)) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun j _ => pow_eq_exp_of_supp (hT i j)
  rw [hTe]
  unfold stir
  simp only [← Real.exp_sum, ← Real.exp_add]
  congr 1
  have hrow' : ∀ i, ∑ j, (N i j : ℝ) = ((d : ℝ) + 1) * A i := by
    intro i; exact_mod_cast hrow i
  have hcol' : ∀ j, ∑ i, (N i j : ℝ) = ((d : ℝ) + 1) * D j := by
    intro j; exact_mod_cast hcol j
  have hA' : ∑ i, (A i : ℝ) = n := by exact_mod_cast hA
  have hD' : ∑ j, (D j : ℝ) = n := by exact_mod_cast hD
  have key := log_identity T d (n : ℝ) (by exact_mod_cast hn) (fun i => (A i : ℝ))
    (fun j => (D j : ℝ)) (fun i j => (N i j : ℝ)) hrow' hcol' hA' hD'
  have hQ : Qt n d N = fun i j => (N i j : ℝ) / ((n : ℝ) * ((d : ℝ) + 1)) := by
    funext i j; simp [Qt]
  rw [hQ]
  push_cast
  linarith [key]

/-- **Upper type bound**: the type contribution is at most `poly(n) e^{n Φ}`. -/
theorem type_upper (T : ι → κ → ℝ) (hT0 : ∀ i j, 0 ≤ T i j) (d n : ℕ) (hn : 0 < n)
    (A : ι → ℕ) (D : κ → ℕ) (N : ι → κ → ℕ) (hrow : ∀ i, ∑ j, N i j = (d + 1) * A i)
    (hcol : ∀ j, ∑ i, N i j = (d + 1) * D j) (hA : ∑ i, A i = n) (hD : ∑ j, D j = n)
    (hT : ∀ i j, 0 < N i j → 0 < T i j) :
    (n.factorial : ℝ) * n.factorial * (∏ i, (((d + 1) * A i).factorial : ℝ)) *
        (∏ j, (((d + 1) * D j).factorial : ℝ)) * ∏ i, ∏ j, T i j ^ N i j ≤
      (Real.exp 1 * (((n * (d + 1) : ℕ) : ℝ) + 1)) ^ (2 + Fintype.card ι + Fintype.card κ) *
        ((∏ i, ((A i).factorial : ℝ)) * (∏ j, ((D j).factorial : ℝ)) *
          (∏ i, ∏ j, ((N i j).factorial : ℝ)) * ((n * (d + 1)).factorial : ℝ)) *
        Real.exp (n * Phi T (Qt n d N) d) := by
  have hid := stir_identity T d n hn A D N hrow hcol hA hD hT
  obtain ⟨K, hK⟩ : ∃ K, K = n * (d + 1) := ⟨_, rfl⟩
  rw [← hK] at hid ⊢
  obtain ⟨E, hEdef⟩ : ∃ E : ℝ, E = Real.exp 1 * ((K : ℝ) + 1) := ⟨_, rfl⟩
  rw [← hEdef]
  have hE : 0 ≤ E := by rw [hEdef]; positivity
  have hEs : ∀ k, 0 ≤ E * stir k := fun k => mul_nonneg hE (stir_pos k).le
  have hnK : n ≤ K := hK ▸ Nat.le_mul_of_pos_right n (Nat.succ_pos d)
  have hAK : ∀ i, (d + 1) * A i ≤ K := by
    intro i
    have : A i ≤ n := hA ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
    calc (d + 1) * A i ≤ (d + 1) * n := Nat.mul_le_mul_left _ this
      _ = K := by rw [hK]; ring
  have hDK : ∀ j, (d + 1) * D j ≤ K := by
    intro j
    have : D j ≤ n := hD ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j)
    calc (d + 1) * D j ≤ (d + 1) * n := Nat.mul_le_mul_left _ this
      _ = K := by rw [hK]; ring
  have hTN : 0 ≤ ∏ i, ∏ j, T i j ^ N i j :=
    Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => pow_nonneg (hT0 i j) _
  have hn1 : (n.factorial : ℝ) ≤ E * stir n := hEdef ▸ factorial_le_stir_of_le hnK
  have hpA : ∏ i, (((d + 1) * A i).factorial : ℝ) ≤
      E ^ Fintype.card ι * ∏ i, stir ((d + 1) * A i) := by
    rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod (fun i _ => by positivity)
      (fun i _ => hEdef ▸ factorial_le_stir_of_le (hAK i))
  have hpD : ∏ j, (((d + 1) * D j).factorial : ℝ) ≤
      E ^ Fintype.card κ * ∏ j, stir ((d + 1) * D j) := by
    rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod (fun j _ => by positivity)
      (fun j _ => hEdef ▸ factorial_le_stir_of_le (hDK j))
  have hsA : ∏ i, stir (A i) ≤ ∏ i, ((A i).factorial : ℝ) :=
    Finset.prod_le_prod (fun i _ => (stir_pos _).le) (fun i _ => stir_le_factorial _)
  have hsD : ∏ j, stir (D j) ≤ ∏ j, ((D j).factorial : ℝ) :=
    Finset.prod_le_prod (fun j _ => (stir_pos _).le) (fun j _ => stir_le_factorial _)
  have hsN : ∏ i, ∏ j, stir (N i j) ≤ ∏ i, ∏ j, ((N i j).factorial : ℝ) :=
    Finset.prod_le_prod (fun i _ => Finset.prod_nonneg fun j _ => (stir_pos _).le)
      (fun i _ => Finset.prod_le_prod (fun j _ => (stir_pos _).le)
        (fun j _ => stir_le_factorial _))
  have hsK : stir K ≤ (K.factorial : ℝ) := stir_le_factorial K
  have p1 : 0 ≤ ∏ i, stir (A i) := Finset.prod_nonneg fun i _ => (stir_pos _).le
  have p2 : 0 ≤ ∏ j, stir (D j) := Finset.prod_nonneg fun j _ => (stir_pos _).le
  have p3 : 0 ≤ ∏ i, ∏ j, stir (N i j) :=
    Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => (stir_pos _).le
  have p4 : 0 ≤ ∏ i, stir ((d + 1) * A i) := Finset.prod_nonneg fun i _ => (stir_pos _).le
  have p5 : 0 ≤ ∏ j, stir ((d + 1) * D j) := Finset.prod_nonneg fun j _ => (stir_pos _).le
  have hexp := Real.exp_pos (n * Phi T (Qt n d N) d)
  calc (n.factorial : ℝ) * n.factorial * (∏ i, (((d + 1) * A i).factorial : ℝ)) *
        (∏ j, (((d + 1) * D j).factorial : ℝ)) * ∏ i, ∏ j, T i j ^ N i j
      ≤ (E * stir n) * (E * stir n) * (E ^ Fintype.card ι * ∏ i, stir ((d + 1) * A i)) *
        (E ^ Fintype.card κ * ∏ j, stir ((d + 1) * D j)) * ∏ i, ∏ j, T i j ^ N i j := by
        refine mul_le_mul_of_nonneg_right ?_ hTN
        refine mul_le_mul ?_ hpD (by positivity) (mul_nonneg (mul_nonneg (hEs n) (hEs n))
          (mul_nonneg (pow_nonneg hE _) p4))
        refine mul_le_mul ?_ hpA (by positivity) (mul_nonneg (hEs n) (hEs n))
        exact mul_le_mul hn1 hn1 (by positivity) (hEs n)
    _ = E ^ (2 + Fintype.card ι + Fintype.card κ) *
        (stir n * stir n * (∏ i, stir ((d + 1) * A i)) * (∏ j, stir ((d + 1) * D j)) *
          ∏ i, ∏ j, T i j ^ N i j) := by ring
    _ = E ^ (2 + Fintype.card ι + Fintype.card κ) *
        ((∏ i, stir (A i)) * (∏ j, stir (D j)) * (∏ i, ∏ j, stir (N i j)) * stir K) *
          Real.exp (n * Phi T (Qt n d N) d) := by rw [hid]; ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ hexp.le
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hE _)
        exact mul_le_mul (mul_le_mul (mul_le_mul hsA hsD p2 (by positivity)) hsN p3
          (by positivity)) hsK (stir_pos _).le (by positivity)

/-- **Lower type bound**: the type contribution is at least `e^{n Φ} / poly(n)`. -/
theorem type_lower (T : ι → κ → ℝ) (hT0 : ∀ i j, 0 ≤ T i j) (d n : ℕ) (hn : 0 < n)
    (A : ι → ℕ) (D : κ → ℕ) (N : ι → κ → ℕ) (hrow : ∀ i, ∑ j, N i j = (d + 1) * A i)
    (hcol : ∀ j, ∑ i, N i j = (d + 1) * D j) (hA : ∑ i, A i = n) (hD : ∑ j, D j = n)
    (hT : ∀ i j, 0 < N i j → 0 < T i j) :
    ((∏ i, ((A i).factorial : ℝ)) * (∏ j, ((D j).factorial : ℝ)) *
          (∏ i, ∏ j, ((N i j).factorial : ℝ)) * ((n * (d + 1)).factorial : ℝ)) *
        Real.exp (n * Phi T (Qt n d N) d) ≤
      (Real.exp 1 * (((n * (d + 1) : ℕ) : ℝ) + 1)) ^
          (Fintype.card ι + Fintype.card κ + Fintype.card ι * Fintype.card κ + 1) *
        ((n.factorial : ℝ) * n.factorial * (∏ i, (((d + 1) * A i).factorial : ℝ)) *
          (∏ j, (((d + 1) * D j).factorial : ℝ)) * ∏ i, ∏ j, T i j ^ N i j) := by
  have hid := stir_identity T d n hn A D N hrow hcol hA hD hT
  obtain ⟨K, hK⟩ : ∃ K, K = n * (d + 1) := ⟨_, rfl⟩
  rw [← hK] at hid ⊢
  obtain ⟨E, hEdef⟩ : ∃ E : ℝ, E = Real.exp 1 * ((K : ℝ) + 1) := ⟨_, rfl⟩
  rw [← hEdef]
  have hE : 0 ≤ E := by rw [hEdef]; positivity
  have hAn : ∀ i, A i ≤ K := by
    intro i
    have : A i ≤ n := hA ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
    exact this.trans (hK ▸ Nat.le_mul_of_pos_right n (Nat.succ_pos d))
  have hDn : ∀ j, D j ≤ K := by
    intro j
    have : D j ≤ n := hD ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j)
    exact this.trans (hK ▸ Nat.le_mul_of_pos_right n (Nat.succ_pos d))
  have hNK : ∀ i j, N i j ≤ K := by
    intro i j
    have h1 : N i j ≤ ∑ j', N i j' :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j)
    have h2 : A i ≤ n := hA ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
    rw [hrow i] at h1
    calc N i j ≤ (d + 1) * A i := h1
      _ ≤ (d + 1) * n := Nat.mul_le_mul_left _ h2
      _ = K := by rw [hK]; ring
  have hTN : 0 ≤ ∏ i, ∏ j, T i j ^ N i j :=
    Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => pow_nonneg (hT0 i j) _
  have hpA : ∏ i, ((A i).factorial : ℝ) ≤ E ^ Fintype.card ι * ∏ i, stir (A i) := by
    rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod (fun i _ => by positivity)
      (fun i _ => hEdef ▸ factorial_le_stir_of_le (hAn i))
  have hpD : ∏ j, ((D j).factorial : ℝ) ≤ E ^ Fintype.card κ * ∏ j, stir (D j) := by
    rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod (fun j _ => by positivity)
      (fun j _ => hEdef ▸ factorial_le_stir_of_le (hDn j))
  have hpN : ∏ i, ∏ j, ((N i j).factorial : ℝ) ≤
      E ^ (Fintype.card ι * Fintype.card κ) * ∏ i, ∏ j, stir (N i j) := by
    have : ∀ i, ∏ j, ((N i j).factorial : ℝ) ≤ E ^ Fintype.card κ * ∏ j, stir (N i j) := by
      intro i
      rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod (fun j _ => by positivity)
        (fun j _ => hEdef ▸ factorial_le_stir_of_le (hNK i j))
    calc ∏ i, ∏ j, ((N i j).factorial : ℝ) ≤ ∏ i, (E ^ Fintype.card κ * ∏ j, stir (N i j)) :=
          Finset.prod_le_prod (fun i _ => by positivity) (fun i _ => this i)
      _ = E ^ (Fintype.card ι * Fintype.card κ) * ∏ i, ∏ j, stir (N i j) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← pow_mul']
  have hKf : (K.factorial : ℝ) ≤ E * stir K := hEdef ▸ factorial_le_stir_of_le le_rfl
  have hsA : ∏ i, stir ((d + 1) * A i) ≤ ∏ i, (((d + 1) * A i).factorial : ℝ) :=
    Finset.prod_le_prod (fun i _ => (stir_pos _).le) (fun i _ => stir_le_factorial _)
  have hsD : ∏ j, stir ((d + 1) * D j) ≤ ∏ j, (((d + 1) * D j).factorial : ℝ) :=
    Finset.prod_le_prod (fun j _ => (stir_pos _).le) (fun j _ => stir_le_factorial _)
  have hsn : stir n ≤ (n.factorial : ℝ) := stir_le_factorial n
  have p1 : 0 ≤ ∏ i, stir (A i) := Finset.prod_nonneg fun i _ => (stir_pos _).le
  have p2 : 0 ≤ ∏ j, stir (D j) := Finset.prod_nonneg fun j _ => (stir_pos _).le
  have p3 : 0 ≤ ∏ i, ∏ j, stir (N i j) :=
    Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => (stir_pos _).le
  have p4 : 0 ≤ ∏ i, stir ((d + 1) * A i) := Finset.prod_nonneg fun i _ => (stir_pos _).le
  have p5 : 0 ≤ ∏ j, stir ((d + 1) * D j) := Finset.prod_nonneg fun j _ => (stir_pos _).le
  have p6 := stir_pos n
  have hexp := Real.exp_pos (n * Phi T (Qt n d N) d)
  calc ((∏ i, ((A i).factorial : ℝ)) * (∏ j, ((D j).factorial : ℝ)) *
          (∏ i, ∏ j, ((N i j).factorial : ℝ)) * (K.factorial : ℝ)) *
        Real.exp (n * Phi T (Qt n d N) d)
      ≤ ((E ^ Fintype.card ι * ∏ i, stir (A i)) * (E ^ Fintype.card κ * ∏ j, stir (D j)) *
          (E ^ (Fintype.card ι * Fintype.card κ) * ∏ i, ∏ j, stir (N i j)) * (E * stir K)) *
        Real.exp (n * Phi T (Qt n d N) d) := by
        refine mul_le_mul_of_nonneg_right ?_ hexp.le
        have q1 : 0 ≤ E ^ Fintype.card ι * ∏ i, stir (A i) := mul_nonneg (pow_nonneg hE _) p1
        have q2 : 0 ≤ E ^ Fintype.card κ * ∏ j, stir (D j) := mul_nonneg (pow_nonneg hE _) p2
        have q3 : 0 ≤ E ^ (Fintype.card ι * Fintype.card κ) * ∏ i, ∏ j, stir (N i j) :=
          mul_nonneg (pow_nonneg hE _) p3
        exact mul_le_mul (mul_le_mul (mul_le_mul hpA hpD (by positivity) q1) hpN
          (by positivity) (mul_nonneg q1 q2)) hKf (by positivity)
          (mul_nonneg (mul_nonneg q1 q2) q3)
    _ = E ^ (Fintype.card ι + Fintype.card κ + Fintype.card ι * Fintype.card κ + 1) *
        ((∏ i, stir (A i)) * (∏ j, stir (D j)) * (∏ i, ∏ j, stir (N i j)) * stir K *
          Real.exp (n * Phi T (Qt n d N) d)) := by ring
    _ = E ^ (Fintype.card ι + Fintype.card κ + Fintype.card ι * Fintype.card κ + 1) *
        (stir n * stir n * (∏ i, stir ((d + 1) * A i)) * (∏ j, stir ((d + 1) * D j)) *
          ∏ i, ∏ j, T i j ^ N i j) := by rw [hid]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hE _)
        refine mul_le_mul_of_nonneg_right ?_ hTN
        refine mul_le_mul ?_ hsD p5 (by positivity)
        refine mul_le_mul ?_ hsA p4 (by positivity)
        exact mul_le_mul hsn hsn p6.le (by positivity)

end

end Potts.Hardness.Ports.AsymMoments
