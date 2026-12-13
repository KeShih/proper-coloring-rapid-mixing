import Potts.Hardness.Ports.AsymConcAux2

/-!
# Layer (ii), §2: the core type bound (01 (3), upper half)

`typeSum_le`: for any finite joint alphabet `ι` and nonnegative table `T`, the `T`-weight of
the triples `(σ, X, Y)` (configuration, left and right colourings) whose empirical table
satisfies `P` is at most `(nΔ)! · C n^k · e^{n c}` whenever `Φ_T ≤ c` on the allowed tables
satisfying `P` (`Δ = d + 1`). With `P = True` this is also the second moment bound.

Proof. Group the triples by their joint stub counts `N` (polynomially many types). For a
fixed type with `Q = N / (nΔ)`, rows `r = rowM Q`, columns `κ = colM Q`:
* the configurations with counts `N` against fixed `(X, Y)` number at most
  `∏_b (nΔκ_b)! · ∏_ab (Q_ab / r_a)^{-N_ab}` (coset count and probability trick);
* the colourings `X` (resp. `Y`) with the right vertex counts number at most
  `∏_a r_a^{-n r_a}` (resp. `∏_b κ_b^{-n κ_b}`);
* `∏_b (nΔκ_b)! ≤ (e (nΔ+1))^{|ι|} (nΔ)! ∏_b κ_b^{nΔκ_b}` (Stirling);
and the exponents add up to `n Φ_T(Q)` exactly (`tripleCount_mul_weight_le`).
-/

open Finset
open scoped Classical

namespace Potts.Hardness.Ports.AsymConc

noncomputable section

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- `Σ Q log (Q / r) = Σ Q log Q - Σ r log r` for the row marginal `r` of `Q ≥ 0`. -/
theorem sum_mul_log_div_rowM (Q : ι → ι → ℝ) (hQ : ∀ a b, 0 ≤ Q a b) :
    ∑ a, ∑ b, Q a b * Real.log (Q a b / rowM Q a) =
      ∑ a, ∑ b, Q a b * Real.log (Q a b) - ∑ a, rowM Q a * Real.log (rowM Q a) := by
  have hterm : ∀ a b, Q a b * Real.log (Q a b / rowM Q a) =
      Q a b * Real.log (Q a b) - Q a b * Real.log (rowM Q a) := by
    intro a b
    rcases (hQ a b).eq_or_lt with h | h
    · rw [← h]; simp
    · have hr : 0 < rowM Q a :=
        lt_of_lt_of_le h (Finset.single_le_sum (fun j _ => hQ a j) (mem_univ b))
      rw [Real.log_div h.ne' hr.ne', mul_sub]
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rfl

/-- The configurations of joint type `N` against fixed `(X, Y)`, weighted by any
sub-stochastic rows `p`: `#{σ} · ∏ p_ab^{N_ab} ≤ ∏_b (Δ #Y⁻¹(b))!`. -/
theorem card_perm_stubCount_mul_le {d : ℕ} (X Y : Fin n → ι) (N : ι → ι → ℕ)
    (p : ι → ι → ℝ) (hp : ∀ a b, 0 ≤ p a b) (hsum : ∀ a, ∑ b, p a b ≤ 1) :
    (#{σ : Cfg n (d + 1) | stubCount σ X Y = N} : ℝ) * ∏ a, ∏ b, p a b ^ N a b ≤
      ∏ b, (((d + 1) * #{w | Y w = b}).factorial : ℝ) := by
  have h1 := card_perm_stubCount_le (Δ := d + 1) X Y N
  have h2 := card_jointCounts_mul_le (fun s : Fin n × Fin (d + 1) => X s.1) p hp hsum N
  have hV : 0 ≤ ∏ a, ∏ b, p a b ^ N a b :=
    Finset.prod_nonneg fun a _ => Finset.prod_nonneg fun b _ => pow_nonneg (hp a b) _
  have hM : 0 ≤ ∏ b, (((d + 1) * #{w | Y w = b}).factorial : ℝ) := by positivity
  have h1' : (#{σ : Cfg n (d + 1) | stubCount σ X Y = N} : ℝ) ≤
      (#{c : Fin n × Fin (d + 1) → ι | ∀ a b, #{s | X s.1 = a ∧ c s = b} = N a b} : ℝ) *
        ∏ b, (((d + 1) * #{w | Y w = b}).factorial : ℝ) := by
    exact_mod_cast h1
  calc (#{σ : Cfg n (d + 1) | stubCount σ X Y = N} : ℝ) * ∏ a, ∏ b, p a b ^ N a b
      ≤ (#{c : Fin n × Fin (d + 1) → ι | ∀ a b, #{s | X s.1 = a ∧ c s = b} = N a b} : ℝ) *
          (∏ b, (((d + 1) * #{w | Y w = b}).factorial : ℝ)) * ∏ a, ∏ b, p a b ^ N a b :=
        mul_le_mul_of_nonneg_right h1' hV
    _ = ((#{c : Fin n × Fin (d + 1) → ι | ∀ a b, #{s | X s.1 = a ∧ c s = b} = N a b} : ℝ) *
          ∏ a, ∏ b, p a b ^ N a b) * ∏ b, (((d + 1) * #{w | Y w = b}).factorial : ℝ) := by
        ring
    _ ≤ 1 * ∏ b, (((d + 1) * #{w | Y w = b}).factorial : ℝ) :=
        mul_le_mul_of_nonneg_right h2 hM
    _ = _ := one_mul _

/-- **Per-type bound.** For a joint type `N` realised by some triple, with `Q = N / (nΔ)` and
every occupied cell allowed by `T`, the triples of type `N` weigh at most
`(e (nΔ+1))^{|ι|} (nΔ)! e^{n Φ_T(Q)}`. -/
theorem tripleCount_mul_weight_le (T : ι → ι → ℝ) (d : ℕ) (hn : 0 < n)
    (N : ι → ι → ℕ) (σ₀ : Cfg n (d + 1)) (X₀ Y₀ : Fin n → ι) (h₀ : stubCount σ₀ X₀ Y₀ = N)
    (hsupp : ∀ a b, N a b ≠ 0 → 0 < T a b) :
    (∑ X : Fin n → ι, ∑ Y : Fin n → ι, (#{σ : Cfg n (d + 1) | stubCount σ X Y = N} : ℝ)) *
        ∏ a, ∏ b, T a b ^ N a b ≤
      (Real.exp 1 * (((n * (d + 1) : ℕ) : ℝ) + 1)) ^ Fintype.card ι *
        ((n * (d + 1)).factorial : ℝ) *
        Real.exp (n * Phi T (fun a b => (N a b : ℝ) / ((n : ℝ) * ((d + 1 : ℕ) : ℝ))) d) := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  set Lr : ℝ := (n : ℝ) * ((d + 1 : ℕ) : ℝ) with hLr
  have hLr' : Lr = (n : ℝ) * ((d : ℝ) + 1) := by rw [hLr]; push_cast; ring
  have hLpos : 0 < Lr := by rw [hLr']; positivity
  set Q : ι → ι → ℝ := fun a b => (N a b : ℝ) / Lr with hQ
  have hQnn : ∀ a b, 0 ≤ Q a b := fun a b => div_nonneg (Nat.cast_nonneg _) hLpos.le
  have hNQ : ∀ a b, (N a b : ℝ) = Lr * Q a b := fun a b => by
    rw [hQ]; field_simp
  have hQpos : ∀ a b, N a b ≠ 0 → 0 < Q a b := fun a b h =>
    div_pos (by exact_mod_cast Nat.pos_of_ne_zero h) hLpos
  have hrowle : ∀ a b, Q a b ≤ rowM Q a := fun a b =>
    Finset.single_le_sum (f := fun j => Q a j) (fun j _ => hQnn a j) (mem_univ b)
  have hcolle : ∀ a b, Q a b ≤ colM Q b := fun a b =>
    Finset.single_le_sum (f := fun i => Q i b) (fun i _ => hQnn i b) (mem_univ a)
  have hrownn : ∀ a, 0 ≤ rowM Q a := fun a => Finset.sum_nonneg fun j _ => hQnn a j
  have hcolnn : ∀ b, 0 ≤ colM Q b := fun b => Finset.sum_nonneg fun i _ => hQnn i b
  -- vertex counts of the witness
  set A : ι → ℕ := fun a => #{v | X₀ v = a} with hA
  set D : ι → ℕ := fun b => #{w | Y₀ w = b} with hD
  have hRow : ∀ a, ∑ b, N a b = (d + 1) * A a := fun a => by
    rw [← h₀]; exact row_sum_stubCount σ₀ X₀ Y₀ a
  have hCol : ∀ b, ∑ a, N a b = (d + 1) * D b := fun b => by
    rw [← h₀]; exact col_sum_stubCount σ₀ X₀ Y₀ b
  have hAsum : ∑ a, A a = n := by
    rw [hA]; simp only; rw [sum_card_fiber, Fintype.card_fin]
  have hDsum : ∑ b, D b = n := by
    rw [hD]; simp only; rw [sum_card_fiber, Fintype.card_fin]
  have hArow : ∀ a, (A a : ℝ) = n * rowM Q a := by
    intro a
    have : rowM Q a = ((∑ b, N a b : ℕ) : ℝ) / Lr := by
      simp only [rowM, hQ]; rw [← Finset.sum_div, Nat.cast_sum]
    rw [this, hRow a, hLr']; push_cast; field_simp
  have hDcol : ∀ b, (D b : ℝ) = n * colM Q b := by
    intro b
    have : colM Q b = ((∑ a, N a b : ℕ) : ℝ) / Lr := by
      simp only [colM, hQ]; rw [← Finset.sum_div, Nat.cast_sum]
    rw [this, hCol b, hLr']; push_cast; field_simp
  have hrow1 : ∑ a, rowM Q a = 1 := by
    have h1 : ((∑ a, A a : ℕ) : ℝ) = n := by rw [hAsum]
    rw [Nat.cast_sum] at h1
    simp_rw [hArow, ← Finset.mul_sum] at h1
    exact (mul_eq_left₀ hnr.ne').1 h1
  have hcol1 : ∑ b, colM Q b = 1 := by
    have h1 : ((∑ b, D b : ℕ) : ℝ) = n := by rw [hDsum]
    rw [Nat.cast_sum] at h1
    simp_rw [hDcol, ← Finset.mul_sum] at h1
    exact (mul_eq_left₀ hnr.ne').1 h1
  -- the conditional rows `p = Q / r`
  set p : ι → ι → ℝ := fun a b => Q a b / rowM Q a with hp
  have hpnn : ∀ a b, 0 ≤ p a b := fun a b => div_nonneg (hQnn a b) (hrownn a)
  have hpsum : ∀ a, ∑ b, p a b ≤ 1 := by
    intro a
    simp only [hp]
    rw [← Finset.sum_div]
    exact div_self_le_one _
  have hppos : ∀ a b, N a b ≠ 0 → 0 < p a b := fun a b h =>
    div_pos (hQpos a b h) (lt_of_lt_of_le (hQpos a b h) (hrowle a b))
  -- Step 1: configurations against a fixed pair of colourings
  set M : ℝ := ∏ b, (((d + 1) * D b).factorial : ℝ) with hM
  have hM0 : 0 ≤ M := by positivity
  set V : ℝ := ∏ a, ∏ b, p a b ^ N a b with hV
  have step1 : ∀ X Y : Fin n → ι, (#{σ : Cfg n (d + 1) | stubCount σ X Y = N} : ℝ) * V ≤
      (if (∀ a, #{v | X v = a} = A a) ∧ (∀ b, #{w | Y w = b} = D b) then M else 0) := by
    intro X Y
    by_cases h0 : #{σ : Cfg n (d + 1) | stubCount σ X Y = N} = 0
    · rw [h0, Nat.cast_zero, zero_mul]
      split_ifs
      · exact hM0
      · exact le_rfl
    obtain ⟨σ₁, hσ₁⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero h0)
    have h₁ := (Finset.mem_filter.1 hσ₁).2
    have hX : ∀ a, #{v | X v = a} = A a := by
      intro a
      have e1 := row_sum_stubCount σ₁ X Y a
      rw [h₁, hRow a] at e1
      exact (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos d) e1).symm
    have hY : ∀ b, #{w | Y w = b} = D b := by
      intro b
      have e1 := col_sum_stubCount σ₁ X Y b
      rw [h₁, hCol b] at e1
      exact (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos d) e1).symm
    rw [if_pos ⟨hX, hY⟩]
    refine (card_perm_stubCount_mul_le (d := d) X Y N p hpnn hpsum).trans_eq ?_
    rw [hM]
    exact Finset.prod_congr rfl fun b _ => by rw [hY b]
  -- Step 2: sum over the colourings
  set g1 : ℝ := (#{X : Fin n → ι | ∀ a, #{v | X v = a} = A a} : ℝ) with hg1
  set g2 : ℝ := (#{Y : Fin n → ι | ∀ b, #{w | Y w = b} = D b} : ℝ) with hg2
  set S : ℝ := ∑ X : Fin n → ι, ∑ Y : Fin n → ι,
    (#{σ : Cfg n (d + 1) | stubCount σ X Y = N} : ℝ) with hS
  have step2 : S * V ≤ g1 * g2 * M := by
    have hsplit : ∀ X Y : Fin n → ι,
        (if (∀ a, #{v | X v = a} = A a) ∧ (∀ b, #{w | Y w = b} = D b) then M else 0) =
          (if (∀ a, #{v | X v = a} = A a) then (1 : ℝ) else 0) *
            ((if (∀ b, #{w | Y w = b} = D b) then (1 : ℝ) else 0) * M) := by
      intro X Y
      by_cases h1 : ∀ a, #{v | X v = a} = A a <;> by_cases h2 : ∀ b, #{w | Y w = b} = D b <;>
        simp [h1, h2]
    calc S * V = ∑ X : Fin n → ι, ∑ Y : Fin n → ι,
          (#{σ : Cfg n (d + 1) | stubCount σ X Y = N} : ℝ) * V := by
          rw [hS, Finset.sum_mul]
          exact Finset.sum_congr rfl fun X _ => Finset.sum_mul _ _ _
      _ ≤ ∑ X : Fin n → ι, ∑ Y : Fin n → ι,
          (if (∀ a, #{v | X v = a} = A a) ∧ (∀ b, #{w | Y w = b} = D b) then M else 0) :=
          Finset.sum_le_sum fun X _ => Finset.sum_le_sum fun Y _ => step1 X Y
      _ = g1 * g2 * M := by
          simp_rw [hsplit, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_boole]
          rw [hg1, hg2]
          ring
  -- Step 3: colourings with prescribed counts
  set U1 : ℝ := ∏ a, rowM Q a ^ A a with hU1
  set U2 : ℝ := ∏ b, colM Q b ^ D b with hU2
  have step3a : g1 * U1 ≤ 1 := card_counts_mul_le (rowM Q) hrownn hrow1.le A
  have step3b : g2 * U2 ≤ 1 := card_counts_mul_le (colM Q) hcolnn hcol1.le D
  -- Step 4: Stirling
  set W : ℝ := ∏ b, (colM Q b) ^ ((d + 1) * D b) with hW
  have hWbase : ∀ b, ((((d + 1) * D b : ℕ) : ℝ) / ((n * (d + 1) : ℕ) : ℝ)) = colM Q b := by
    intro b
    have h1 : colM Q b = (D b : ℝ) / n := by rw [hDcol b]; field_simp
    rw [h1]; push_cast; field_simp
  have step4 : M ≤ (Real.exp 1 * (((n * (d + 1) : ℕ) : ℝ) + 1)) ^ Fintype.card ι *
      ((n * (d + 1)).factorial : ℝ) * W := by
    have h := prod_factorial_le (fun b => (d + 1) * D b) (Nat.mul_pos hn (Nat.succ_pos d))
      (by rw [← Finset.mul_sum, hDsum, mul_comm])
    rw [hM, hW]
    refine h.trans_eq ?_
    congr 1
    exact Finset.prod_congr rfl fun b _ => by rw [hWbase b]
  -- Step 5: positivity
  have hVpos : 0 < V := Finset.prod_pos fun a _ => Finset.prod_pos fun b _ => by
    by_cases h : N a b = 0
    · rw [h, pow_zero]; exact one_pos
    · exact pow_pos (hppos a b h) _
  have hU1pos : 0 < U1 := Finset.prod_pos fun a _ => by
    by_cases h : A a = 0
    · rw [h, pow_zero]; exact one_pos
    · have h1 : (0 : ℝ) < A a := by exact_mod_cast Nat.pos_of_ne_zero h
      rw [hArow a] at h1
      exact pow_pos (lt_of_mul_lt_mul_left (by rwa [mul_zero]) hnr.le) _
  have hU2pos : 0 < U2 := Finset.prod_pos fun b _ => by
    by_cases h : D b = 0
    · rw [h, pow_zero]; exact one_pos
    · have h1 : (0 : ℝ) < D b := by exact_mod_cast Nat.pos_of_ne_zero h
      rw [hDcol b] at h1
      exact pow_pos (lt_of_mul_lt_mul_left (by rwa [mul_zero]) hnr.le) _
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun X _ => Finset.sum_nonneg fun Y _ => Nat.cast_nonneg _
  -- Step 6: combine the counting bounds
  set E0 : ℝ := (Real.exp 1 * (((n * (d + 1) : ℕ) : ℝ) + 1)) ^ Fintype.card ι *
      ((n * (d + 1)).factorial : ℝ) with hE0
  have step6 : S * V * U1 * U2 ≤ E0 * W := by
    have hg20 : 0 ≤ g2 := Nat.cast_nonneg _
    calc S * V * U1 * U2 ≤ g1 * g2 * M * U1 * U2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right step2 hU1pos.le) hU2pos.le
      _ = (g1 * U1) * (g2 * U2) * M := by ring
      _ ≤ 1 * M := mul_le_mul_of_nonneg_right
          (mul_le_one₀ step3a (mul_nonneg hg20 hU2pos.le) step3b) hM0
      _ = M := one_mul M
      _ ≤ E0 * W := step4
  -- Step 7: exponents
  set Tw : ℝ := ∏ a, ∏ b, T a b ^ N a b with hTw
  have hTe : Tw = Real.exp (∑ a, ∑ b, (N a b : ℝ) * Real.log (T a b)) := by
    rw [hTw, Real.exp_sum]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun b _ => pow_eq_exp_mul_log (hsupp a b)
  have hVe : V = Real.exp (∑ a, ∑ b, (N a b : ℝ) * Real.log (p a b)) := by
    rw [hV, Real.exp_sum]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun b _ => pow_eq_exp_mul_log (hppos a b)
  have hU1e : U1 = Real.exp (∑ a, (A a : ℝ) * Real.log (rowM Q a)) := by
    rw [hU1, Real.exp_sum]
    refine Finset.prod_congr rfl fun a _ => pow_eq_exp_mul_log fun h => ?_
    have h1 : (0 : ℝ) < A a := by exact_mod_cast Nat.pos_of_ne_zero h
    rw [hArow a] at h1
    exact lt_of_mul_lt_mul_left (by rwa [mul_zero]) hnr.le
  have hU2e : U2 = Real.exp (∑ b, (D b : ℝ) * Real.log (colM Q b)) := by
    rw [hU2, Real.exp_sum]
    refine Finset.prod_congr rfl fun b _ => pow_eq_exp_mul_log fun h => ?_
    have h1 : (0 : ℝ) < D b := by exact_mod_cast Nat.pos_of_ne_zero h
    rw [hDcol b] at h1
    exact lt_of_mul_lt_mul_left (by rwa [mul_zero]) hnr.le
  have hWe : W = Real.exp (∑ b, (((d + 1) * D b : ℕ) : ℝ) * Real.log (colM Q b)) := by
    rw [hW, Real.exp_sum]
    refine Finset.prod_congr rfl fun b _ => pow_eq_exp_mul_log fun h => ?_
    have h1 : (0 : ℝ) < D b := by
      exact_mod_cast Nat.pos_of_ne_zero (fun h' => h (by rw [h', mul_zero]))
    rw [hDcol b] at h1
    exact lt_of_mul_lt_mul_left (by rwa [mul_zero]) hnr.le
  -- the exponent identity
  set α : ℝ := ∑ a, rowM Q a * Real.log (rowM Q a) with hα
  set β : ℝ := ∑ b, colM Q b * Real.log (colM Q b) with hβ
  set γ : ℝ := ∑ a, ∑ b, Q a b * Real.log (Q a b) with hγ
  set τ : ℝ := ∑ a, ∑ b, Q a b * Real.log (T a b) with hτ
  have ew : ∑ b, (((d + 1) * D b : ℕ) : ℝ) * Real.log (colM Q b) = Lr * β := by
    rw [hβ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    push_cast
    rw [hDcol b, hLr']
    ring
  have et : ∑ a, ∑ b, (N a b : ℝ) * Real.log (T a b) = Lr * τ := by
    rw [hτ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hNQ a b]
    ring
  have ev : ∑ a, ∑ b, (N a b : ℝ) * Real.log (p a b) = Lr * (γ - α) := by
    have h1 : ∑ a, ∑ b, (N a b : ℝ) * Real.log (p a b) =
        Lr * ∑ a, ∑ b, Q a b * Real.log (Q a b / rowM Q a) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hNQ a b]
      simp only [hp]
      ring
    rw [h1, sum_mul_log_div_rowM Q hQnn]
  have eu1 : ∑ a, (A a : ℝ) * Real.log (rowM Q a) = n * α := by
    rw [hα, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hArow a]
    ring
  have eu2 : ∑ b, (D b : ℝ) * Real.log (colM Q b) = n * β := by
    rw [hβ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hDcol b]
    ring
  have ePhi : Phi T Q d = (d : ℝ) * (α + β) + ((d : ℝ) + 1) * (τ - γ) := by
    have h1 : ∀ x : ℝ, Real.negMulLog x = -(x * Real.log x) := fun x => by
      simp [Real.negMulLog]
    simp only [Phi, ent, ent2, h1, Finset.sum_neg_distrib]
    rw [hα, hβ, hγ, hτ]
    ring
  have hexp : W * Tw = Real.exp (n * Phi T Q d) * (V * U1 * U2) := by
    rw [hWe, hTe, hVe, hU1e, hU2e, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
      ← Real.exp_add, ew, et, ev, eu1, eu2, ePhi, hLr']
    congr 1
    ring
  -- Step 8: conclusion
  have hTw0 : 0 ≤ Tw := by rw [hTe]; exact (Real.exp_pos _).le
  have hVU : 0 < V * U1 * U2 := mul_pos (mul_pos hVpos hU1pos) hU2pos
  have hfin : S * Tw * (V * U1 * U2) ≤ E0 * Real.exp (n * Phi T Q d) * (V * U1 * U2) := by
    calc S * Tw * (V * U1 * U2) = (S * V * U1 * U2) * Tw := by ring
      _ ≤ (E0 * W) * Tw := mul_le_mul_of_nonneg_right step6 hTw0
      _ = E0 * (W * Tw) := by ring
      _ = E0 * Real.exp (n * Phi T Q d) * (V * U1 * U2) := by rw [hexp]; ring
  exact le_of_mul_le_mul_right hfin hVU

/-- **Core type bound** (01 (3), upper half): for any finite joint alphabet `ι` and any
nonnegative table `T`, the `T`-weight of the triples `(σ, X, Y)` whose empirical table
satisfies `P` is at most `(nΔ)! · C n^k · e^{n c}` when `Φ_T ≤ c` on the allowed tables
satisfying `P` (`Δ = d + 1`). -/
theorem typeSum_le (T : ι → ι → ℝ) (hT : ∀ i j, 0 ≤ T i j) (d : ℕ)
    (P : (ι → ι → ℝ) → Prop) (c : ℝ) (hc : ∀ Q, Allowed T Q → P Q → Phi T Q d ≤ c) :
    ∃ C : ℝ, ∃ k : ℕ, ∀ n : ℕ, 0 < n →
      ∑ σ : Cfg n (d + 1), ∑ X : Fin n → ι, ∑ Y : Fin n → ι,
        (if P (edgeTable σ X Y) then ∏ s, T (X s.1) (Y (σ s).1) else 0) ≤
      ((n * (d + 1)).factorial : ℝ) * (C * (n : ℝ) ^ k) * Real.exp (n * c) := by
  set m := Fintype.card ι with hm
  refine ⟨Real.exp 1 ^ m * ((d : ℝ) + 2) ^ (m * m + m), m * m + m, fun n hn => ?_⟩
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set L := n * (d + 1) with hL
  set types : Finset (ι → ι → ℕ) :=
    Fintype.piFinset fun _ : ι => Fintype.piFinset fun _ : ι => range (L + 1) with htypes
  set Qof : (ι → ι → ℕ) → ι → ι → ℝ :=
    fun N a b => (N a b : ℝ) / ((n : ℝ) * ((d + 1 : ℕ) : ℝ)) with hQof
  set H : (ι → ι → ℕ) → ℝ :=
    fun N => if P (Qof N) then ∏ a, ∏ b, T a b ^ N a b else 0 with hH
  set cnt : (ι → ι → ℕ) → ℝ := fun N => ∑ σ : Cfg n (d + 1), ∑ X : Fin n → ι,
    ∑ Y : Fin n → ι, (if stubCount σ X Y = N then (1 : ℝ) else 0) with hcnt
  set E : ℝ := (Real.exp 1 * ((L : ℝ) + 1)) ^ m * (L.factorial : ℝ) * Real.exp (n * c)
    with hE
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  have hmem : ∀ σ X Y, stubCount σ X Y ∈ types := fun σ X Y => by
    simp only [htypes, Fintype.mem_piFinset, mem_range]
    exact fun a b => Nat.lt_succ_of_le (stubCount_le σ X Y a b)
  have hterm : ∀ (σ : Cfg n (d + 1)) (X Y : Fin n → ι),
      (if P (edgeTable σ X Y) then ∏ s, T (X s.1) (Y (σ s).1) else 0) =
        ∑ N ∈ types, if stubCount σ X Y = N then H N else 0 := by
    intro σ X Y
    rw [Finset.sum_ite_eq, if_pos (hmem σ X Y), prod_weight_eq]
    rfl
  have hsum : (∑ σ : Cfg n (d + 1), ∑ X : Fin n → ι, ∑ Y : Fin n → ι,
        (if P (edgeTable σ X Y) then ∏ s, T (X s.1) (Y (σ s).1) else 0)) =
      ∑ N ∈ types, H N * cnt N := by
    calc _ = ∑ σ : Cfg n (d + 1), ∑ X : Fin n → ι, ∑ Y : Fin n → ι,
          ∑ N ∈ types, (if stubCount σ X Y = N then H N else 0) :=
          Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun X _ =>
            Finset.sum_congr rfl fun Y _ => hterm σ X Y
      _ = ∑ σ : Cfg n (d + 1), ∑ X : Fin n → ι, ∑ N ∈ types, ∑ Y : Fin n → ι,
          (if stubCount σ X Y = N then H N else 0) :=
          Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun X _ => Finset.sum_comm
      _ = ∑ σ : Cfg n (d + 1), ∑ N ∈ types, ∑ X : Fin n → ι, ∑ Y : Fin n → ι,
          (if stubCount σ X Y = N then H N else 0) :=
          Finset.sum_congr rfl fun σ _ => Finset.sum_comm
      _ = ∑ N ∈ types, ∑ σ : Cfg n (d + 1), ∑ X : Fin n → ι, ∑ Y : Fin n → ι,
          (if stubCount σ X Y = N then H N else 0) := Finset.sum_comm
      _ = ∑ N ∈ types, H N * cnt N := by
          refine Finset.sum_congr rfl fun N _ => ?_
          rw [hcnt]
          simp only [Finset.mul_sum, mul_ite, mul_one, mul_zero]
  have hbound : ∀ N ∈ types, H N * cnt N ≤ E := by
    intro N _
    by_cases hz : cnt N = 0
    · rw [hz, mul_zero]; exact hE0
    obtain ⟨σ₀, -, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
    obtain ⟨X₀, -, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
    obtain ⟨Y₀, -, h3⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
    have h₀ : stubCount σ₀ X₀ Y₀ = N := by
      by_contra h
      exact h3 (if_neg h)
    by_cases hP : P (Qof N)
    swap
    · rw [hH]; simp only [if_neg hP, zero_mul]; exact hE0
    by_cases hs : ∀ a b, N a b ≠ 0 → 0 < T a b
    swap
    · push Not at hs
      obtain ⟨a, b, hab, hT0⟩ := hs
      have hTab : T a b = 0 := le_antisymm hT0 (hT a b)
      have hprod : ∏ a, ∏ b, T a b ^ N a b = 0 :=
        Finset.prod_eq_zero (mem_univ a)
          (Finset.prod_eq_zero (mem_univ b) (by rw [hTab, zero_pow hab]))
      rw [hH]; simp only [if_pos hP, hprod, zero_mul]; exact hE0
    have hLr : (0 : ℝ) < (n : ℝ) * ((d + 1 : ℕ) : ℝ) := by positivity
    have hAll : Allowed T (Qof N) := by
      refine ⟨fun a b => div_nonneg (Nat.cast_nonneg _) hLr.le, ?_, fun a b hab => ?_⟩
      · have hsumN : (∑ a, ∑ b, (N a b : ℝ)) = ((n * (d + 1) : ℕ) : ℝ) := by
          rw [← h₀]
          exact_mod_cast sum_stubCount σ₀ X₀ Y₀
        simp only [hQof]
        simp_rw [← Finset.sum_div]
        rw [hsumN, div_eq_one_iff_eq hLr.ne']
        push_cast; ring
      · refine hs a b fun h => ?_
        simp only [hQof, h, Nat.cast_zero, zero_div, lt_self_iff_false] at hab
    have hPhi := hc _ hAll hP
    have key := tripleCount_mul_weight_le T d hn N σ₀ X₀ Y₀ h₀ hs
    have hcntEq : cnt N = ∑ X : Fin n → ι, ∑ Y : Fin n → ι,
        (#{σ : Cfg n (d + 1) | stubCount σ X Y = N} : ℝ) := by
      simp only [hcnt]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun X _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun Y _ => Finset.sum_boole _ _
    rw [hH]
    simp only [if_pos hP]
    rw [mul_comm, hcntEq]
    refine key.trans ?_
    rw [hE]
    gcongr
  have hcard : (#types : ℝ) = ((L : ℝ) + 1) ^ (m * m) := by
    rw [htypes, Fintype.card_piFinset]
    simp only [Fintype.card_piFinset, card_range, prod_const, card_univ]
    push_cast
    rw [← pow_mul]
  have hL1 : (L : ℝ) + 1 ≤ ((d : ℝ) + 2) * n := by
    rw [hL]; push_cast; nlinarith
  calc _ = ∑ N ∈ types, H N * cnt N := hsum
    _ ≤ ∑ _N ∈ types, E := Finset.sum_le_sum hbound
    _ = (#types : ℝ) * E := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = Real.exp 1 ^ m * ((L : ℝ) + 1) ^ (m * m + m) * ((L.factorial : ℝ) * Real.exp (n * c)) := by
        rw [hcard, hE, mul_pow, pow_add]; ring
    _ ≤ Real.exp 1 ^ m * (((d : ℝ) + 2) * n) ^ (m * m + m) *
          ((L.factorial : ℝ) * Real.exp (n * c)) := by gcongr
    _ = _ := by rw [mul_pow]; ring

end

end Potts.Hardness.Ports.AsymConc
