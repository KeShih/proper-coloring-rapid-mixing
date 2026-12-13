import Potts.Hardness.Ports.AsymQuenchedAux1

/-! # Quenched phase concentration, part 2: the first-moment bound by types

For a nonnegative table `T` on a finite colour set `κ` and any property `P` of edge tables
with `Φ_T ≤ Φs` on the allowed tables satisfying `P`, the total `T`-weight of all triples
(configuration, left colouring, right colouring) whose empirical edge table satisfies `P` is at
most `(nΔ)! · poly(n) · e^{n Φs}` (`sum_le_general`). This is the upper half of 01 (3)
(PORTS §2–3: "distribute left stubs of each color among destination colors and then match
within each right color class"), over **all** configurations (multigraphs included).

Per count matrix `M` (`term_le`), with `Q = M/(nΔ)`, row marginal `a` and column marginal
`b`:
`#{σ | jointCount σ = M} · T^M ≤ e^{nΔ(H(Q) - H(a))} · (nΔ)! poly e^{-nΔ H(b)} · e^{nΔ Σ Q log T}
  = (nΔ)! poly e^{n Φ_T(Q)} e^{-n H(a)} e^{-n H(b)}`,
and the last two factors sum to at most `(n+1)^{|κ|}` each over colourings (`sum_typeWeight_le`).
-/

open Finset Real
open scoped Classical

namespace Potts.Hardness.Ports.AsymQuenched

open Potts.Hardness Potts.Hardness.Ports

noncomputable section

variable {n : ℕ} {κ : Type*} [Fintype κ]

/-- Exponent of the pattern weights `∏ (Q_ij / a_i)^{M_ij}` with `M = m Q`. -/
theorem prod_row_pow_eq {Q : κ → κ → ℝ} {M : κ → κ → ℕ} {m : ℝ} (hm : 0 < m)
    (hQ : ∀ i j, 0 ≤ Q i j) (hM : ∀ i j, (M i j : ℝ) = m * Q i j) :
    ∏ i, ∏ j, (Q i j / rowM Q i) ^ M i j = exp (-m * (ent2 Q - ent (rowM Q))) := by
  have hpos : ∀ i j, M i j ≠ 0 → 0 < Q i j := fun i j h => by
    have h1 : (0 : ℝ) < M i j := by exact_mod_cast Nat.pos_of_ne_zero h
    rw [hM] at h1
    exact pos_of_mul_pos_right h1 hm.le
  have hrow : ∀ i j, Q i j ≤ rowM Q i := fun i j =>
    single_le_sum (f := fun j => Q i j) (fun j _ => hQ i j) (mem_univ j)
  rw [prod_congr rfl fun i _ => prod_congr rfl fun j _ =>
    pow_eq_exp_mul_log (x := Q i j / rowM Q i) (k := M i j) fun h =>
      div_pos (hpos i j h) ((hpos i j h).trans_le (hrow i j))]
  rw [prod_congr rfl fun i _ => (Real.exp_sum _ _).symm, ← Real.exp_sum]
  congr 1
  have hterm : ∀ i j, (M i j : ℝ) * log (Q i j / rowM Q i) =
      -m * negMulLog (Q i j) - m * Q i j * log (rowM Q i) := by
    intro i j
    by_cases h : M i j = 0
    · have hQ0 : Q i j = 0 := by
        have h1 := hM i j
        rw [h, Nat.cast_zero] at h1
        exact (mul_eq_zero.1 h1.symm).resolve_left hm.ne'
      simp [h, hQ0]
    · have h1 := hpos i j h
      have h2 := h1.trans_le (hrow i j)
      rw [Real.log_div h1.ne' h2.ne', hM, Real.negMulLog]
      ring
  have hi : ∀ i, ∑ j, (M i j : ℝ) * log (Q i j / rowM Q i) =
      -m * ∑ j, negMulLog (Q i j) + m * negMulLog (rowM Q i) := by
    intro i
    rw [sum_congr rfl fun j _ => hterm i j, sum_sub_distrib, ← mul_sum, ← sum_mul, ← mul_sum]
    simp only [Real.negMulLog, rowM]
    ring
  rw [sum_congr rfl fun i _ => hi i, sum_add_distrib, ← mul_sum, ← mul_sum, ent2, ent]
  ring

/-- Exponent of the interaction weight `∏ T_ij^{M_ij}` with `M = m Q`. -/
theorem prod_T_pow_eq {T Q : κ → κ → ℝ} {M : κ → κ → ℕ} {m : ℝ}
    (hM : ∀ i j, (M i j : ℝ) = m * Q i j) (hT : ∀ i j, M i j ≠ 0 → 0 < T i j) :
    ∏ i, ∏ j, T i j ^ M i j = exp (m * ∑ i, ∑ j, Q i j * log (T i j)) := by
  rw [prod_congr rfl fun i _ => prod_congr rfl fun j _ => pow_eq_exp_mul_log (hT i j)]
  rw [prod_congr rfl fun i _ => (Real.exp_sum _ _).symm, ← Real.exp_sum, mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [hM]
  ring

theorem prod_eq_prod_pow_jointCount {Δ : ℕ} (T : κ → κ → ℝ) (σ : Cfg n Δ) (X Y : Fin n → κ) :
    ∏ s, T (X s.1) (Y (σ s).1) = ∏ i, ∏ j, T i j ^ jointCount σ X Y i j :=
  prod_pair_eq (fun s : Fin n × Fin Δ => X s.1) (fun s => Y (σ s).1) T

/-- **The bound for one count matrix** (01 (3), upper half). -/
theorem term_le {T : κ → κ → ℝ} (hT : ∀ i j, 0 ≤ T i j) {d : ℕ} (hn : 0 < n)
    (P : (κ → κ → ℝ) → Prop) {Φs : ℝ} (hΦ : ∀ Q, Allowed T Q → P Q → Phi T Q d ≤ Φs)
    (X Y : Fin n → κ) (M : κ → κ → ℕ) :
    (#{σ : Cfg n (d + 1) | jointCount σ X Y = M} : ℝ) *
        (if P (fun i j => (M i j : ℝ) / ((n : ℝ) * ((d + 1 : ℕ) : ℝ)))
          then ∏ i, ∏ j, T i j ^ M i j else 0) ≤
      ((n * (d + 1)).factorial : ℝ) * (exp 1 * (((n * (d + 1) : ℕ) : ℝ) + 1)) ^ Fintype.card κ *
        exp (n * Φs) * (typeWeight X * typeWeight Y) := by
  set m : ℕ := n * (d + 1) with hm_def
  have hm : 0 < m := Nat.mul_pos hn (Nat.succ_pos d)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hmc : ((n : ℝ) * ((d + 1 : ℕ) : ℝ)) = (m : ℝ) := by rw [hm_def]; push_cast; ring
  have hmn : (m : ℝ) = n * ((d : ℝ) + 1) := by rw [hm_def]; push_cast; ring
  have hRHS : 0 ≤ (m.factorial : ℝ) * (exp 1 * ((m : ℝ) + 1)) ^ Fintype.card κ *
      exp (n * Φs) * (typeWeight X * typeWeight Y) := by
    have := typeWeight_nonneg X; have := typeWeight_nonneg Y; positivity
  set Q : κ → κ → ℝ := fun i j => (M i j : ℝ) / ((n : ℝ) * ((d + 1 : ℕ) : ℝ)) with hQ_def
  split_ifs with hP
  swap
  · rw [mul_zero]; exact hRHS
  rcases eq_or_ne (∏ i, ∏ j, T i j ^ M i j) 0 with hT0 | hT0
  · rw [hT0, mul_zero]; exact hRHS
  rcases (#{σ : Cfg n (d + 1) | jointCount σ X Y = M}).eq_zero_or_pos with h0 | hpos
  · rw [h0, Nat.cast_zero, zero_mul]; exact hRHS
  obtain ⟨σ₀, hσ₀⟩ := card_pos.1 hpos
  have hM0 : jointCount σ₀ X Y = M := (mem_filter.1 hσ₀).2
  have hTpos : ∀ i j, M i j ≠ 0 → 0 < T i j := by
    intro i j hij
    rcases (hT i j).eq_or_lt with h | h
    · exfalso
      apply hT0
      exact prod_eq_zero (mem_univ i) (prod_eq_zero (mem_univ j) (by rw [← h, zero_pow hij]))
    · exact h
  have hrowN : ∀ i, ∑ j, M i j = (d + 1) * vtype X i := fun i => by
    rw [← hM0]; exact sum_patternCount_row X (fun s => Y (σ₀ s).1) i
  have hcolN : ∀ j, ∑ i, M i j = (d + 1) * vtype Y j := fun j => by
    rw [← hM0]; exact sum_jointCount_col σ₀ X Y j
  have hMQ : ∀ i j, (M i j : ℝ) = m * Q i j := fun i j => by
    rw [hQ_def]; simp only; rw [hmc]; field_simp
  have hrowQ : rowM Q = fun i => (vtype X i : ℝ) / n := by
    funext i
    simp only [rowM, hQ_def]
    rw [← sum_div, ← Nat.cast_sum, hrowN]
    push_cast
    field_simp
  have hcolQ' : ∀ j, (((d + 1) * vtype Y j : ℕ) : ℝ) / m = colM Q j := by
    intro j
    simp only [colM, hQ_def]
    rw [← sum_div, ← Nat.cast_sum, hcolN, hmc]
  have hcolQ : colM Q = fun j => (vtype Y j : ℝ) / n := by
    funext j
    rw [← hcolQ' j, hmn]
    push_cast
    field_simp
  have hQ0 : ∀ i j, 0 ≤ Q i j := fun i j => by positivity
  have hall : Allowed T Q :=
    { nonneg := hQ0
      sum_one := by
        have h1 : ∑ i, ∑ j, Q i j = ∑ i, rowM Q i := rfl
        rw [h1, hrowQ]
        simp only
        rw [← sum_div, ← Nat.cast_sum, sum_vtype, div_self hnR.ne']
      supp := fun i j hij => hTpos i j (by
        intro h
        simp only [hQ_def, h, Nat.cast_zero, zero_div, lt_irrefl] at hij) }
  have hPhi := hΦ Q hall hP
  -- configurations with counts `M`
  have hc1 := card_jointCount_le (Δ := d + 1) X Y M
  have hc1' : (#{σ : Cfg n (d + 1) | jointCount σ X Y = M} : ℝ) ≤
      (#{c : Fin n × Fin (d + 1) → κ | patternCount X c = M} : ℝ) *
        ∏ j, (((d + 1) * vtype Y j).factorial : ℝ) := by
    exact_mod_cast hc1
  -- patterns with counts `M`
  have hrpos : ∀ v, 0 < rowM Q (X v) := fun v => by
    rw [hrowQ]
    exact div_pos (Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_vtype X v))) hnR
  have hr0 : ∀ i, 0 ≤ rowM Q i := fun i => sum_nonneg fun j _ => hQ0 i j
  have hc2 := card_patternCount_mul_le (Δ := d + 1) X M (fun i j => Q i j / rowM Q i)
    (fun i j => div_nonneg (hQ0 i j) (hr0 i)) (fun v => by
      rw [← sum_div]; exact div_self (hrpos v).ne')
  rw [prod_row_pow_eq hmR hQ0 hMQ] at hc2
  have hc2' : (#{c : Fin n × Fin (d + 1) → κ | patternCount X c = M} : ℝ) ≤
      exp (m * (ent2 Q - ent (rowM Q))) := by
    have he := exp_pos (-(m : ℝ) * (ent2 Q - ent (rowM Q)))
    have h1 : exp (m * (ent2 Q - ent (rowM Q))) =
        1 / exp (-(m : ℝ) * (ent2 Q - ent (rowM Q))) := by
      rw [one_div, ← Real.exp_neg]; ring_nf
    rw [h1, le_div_iff₀ he]
    exact hc2
  -- the right stub factorials
  have hc3 : ∏ j, (((d + 1) * vtype Y j).factorial : ℝ) ≤
      m.factorial * (exp 1 * (m + 1)) ^ Fintype.card κ *
        exp (-(m : ℝ) * ∑ j, negMulLog ((((d + 1) * vtype Y j : ℕ) : ℝ) / m)) :=
    prod_factorial_le (fun j => (d + 1) * vtype Y j) hm (by
      rw [← mul_sum, sum_vtype, hm_def, mul_comm])
  have hent_col : ∑ j, negMulLog ((((d + 1) * vtype Y j : ℕ) : ℝ) / m) = ent (colM Q) := by
    unfold ent
    exact sum_congr rfl fun j _ => by rw [hcolQ' j]
  rw [hent_col] at hc3
  have hTexp := prod_T_pow_eq hMQ hTpos
  have hWX : typeWeight X = exp (-(n : ℝ) * ent (rowM Q)) := by rw [typeWeight, hrowQ]; rfl
  have hWY : typeWeight Y = exp (-(n : ℝ) * ent (colM Q)) := by rw [typeWeight, hcolQ]; rfl
  have hexp : (m : ℝ) * (ent2 Q - ent (rowM Q)) + -(m : ℝ) * ent (colM Q) +
        m * ∑ i, ∑ j, Q i j * log (T i j) ≤
      n * Φs + -(n : ℝ) * ent (rowM Q) + -(n : ℝ) * ent (colM Q) := by
    have h1 := mul_le_mul_of_nonneg_left hPhi hnR.le
    unfold Phi at h1
    rw [hmn]
    nlinarith [h1]
  have hTnn : 0 ≤ ∏ i, ∏ j, T i j ^ M i j := prod_nonneg fun i _ =>
    prod_nonneg fun j _ => pow_nonneg (hT i j) _
  calc (#{σ : Cfg n (d + 1) | jointCount σ X Y = M} : ℝ) * ∏ i, ∏ j, T i j ^ M i j
      ≤ ((#{c : Fin n × Fin (d + 1) → κ | patternCount X c = M} : ℝ) *
          ∏ j, (((d + 1) * vtype Y j).factorial : ℝ)) * ∏ i, ∏ j, T i j ^ M i j := by
        gcongr
    _ ≤ (exp (m * (ent2 Q - ent (rowM Q))) * (m.factorial * (exp 1 * (m + 1)) ^ Fintype.card κ *
          exp (-(m : ℝ) * ent (colM Q)))) * exp (m * ∑ i, ∑ j, Q i j * log (T i j)) := by
        rw [hTexp]
        gcongr
    _ = m.factorial * (exp 1 * (m + 1)) ^ Fintype.card κ *
          exp ((m : ℝ) * (ent2 Q - ent (rowM Q)) + -(m : ℝ) * ent (colM Q) +
            m * ∑ i, ∑ j, Q i j * log (T i j)) := by
        rw [exp_add, exp_add]; ring
    _ ≤ m.factorial * (exp 1 * (m + 1)) ^ Fintype.card κ *
          exp (n * Φs + -(n : ℝ) * ent (rowM Q) + -(n : ℝ) * ent (colM Q)) := by
        gcongr
    _ = _ := by rw [hWX, hWY, exp_add, exp_add]; ring

/-- **First-moment bound by types** over all configurations (01 (3), PORTS §2–3). -/
theorem sum_le_general {T : κ → κ → ℝ} (hT : ∀ i j, 0 ≤ T i j) {d : ℕ} (hn : 0 < n)
    (P : (κ → κ → ℝ) → Prop) {Φs : ℝ} (hΦ : ∀ Q, Allowed T Q → P Q → Phi T Q d ≤ Φs) :
    ∑ σ : Cfg n (d + 1), ∑ X : Fin n → κ, ∑ Y : Fin n → κ,
        (if P (edgeTable σ X Y) then ∏ s, T (X s.1) (Y (σ s).1) else 0) ≤
      (((n * (d + 1) : ℕ) : ℝ) + 1) ^ (Fintype.card κ * Fintype.card κ) *
        (((n * (d + 1)).factorial : ℝ) *
          (exp 1 * (((n * (d + 1) : ℕ) : ℝ) + 1)) ^ Fintype.card κ * exp (n * Φs)) *
        (((n : ℝ) + 1) ^ Fintype.card κ * ((n : ℝ) + 1) ^ Fintype.card κ) := by
  set C := ((n * (d + 1)).factorial : ℝ) *
    (exp 1 * (((n * (d + 1) : ℕ) : ℝ) + 1)) ^ Fintype.card κ * exp (n * Φs) with hC
  have hC0 : 0 ≤ C := by positivity
  set box : Finset (κ → κ → ℕ) :=
    Fintype.piFinset fun _ => Fintype.piFinset fun _ => range (n * (d + 1) + 1) with hbox
  have hbox_card : (#box : ℝ) =
      (((n * (d + 1) : ℕ) : ℝ) + 1) ^ (Fintype.card κ * Fintype.card κ) := by
    rw [hbox, Fintype.card_piFinset]
    simp only [Fintype.card_piFinset, card_range, prod_const, card_univ]
    push_cast
    ring
  have hinner : ∀ X Y : Fin n → κ, ∑ σ : Cfg n (d + 1),
      (if P (edgeTable σ X Y) then ∏ s, T (X s.1) (Y (σ s).1) else 0) ≤
        #box * C * (typeWeight X * typeWeight Y) := by
    intro X Y
    have hmaps : ∀ σ ∈ (univ : Finset (Cfg n (d + 1))), jointCount σ X Y ∈ box := fun σ _ => by
      rw [hbox, Fintype.mem_piFinset]
      intro i
      rw [Fintype.mem_piFinset]
      intro j
      exact mem_range.2 (Nat.lt_succ_of_le (jointCount_le σ X Y i j))
    rw [← sum_fiberwise_of_maps_to hmaps]
    calc ∑ M ∈ box, ∑ σ ∈ univ.filter (fun σ : Cfg n (d + 1) => jointCount σ X Y = M),
          (if P (edgeTable σ X Y) then ∏ s, T (X s.1) (Y (σ s).1) else 0)
        = ∑ M ∈ box, (#{σ : Cfg n (d + 1) | jointCount σ X Y = M} : ℝ) *
            (if P (fun i j => (M i j : ℝ) / ((n : ℝ) * ((d + 1 : ℕ) : ℝ)))
              then ∏ i, ∏ j, T i j ^ M i j else 0) := by
          refine sum_congr rfl fun M _ => ?_
          rw [← nsmul_eq_mul, ← sum_const]
          refine sum_congr rfl fun σ hσ => ?_
          have hM := (mem_filter.1 hσ).2
          have hE : edgeTable σ X Y =
              fun i j => (jointCount σ X Y i j : ℝ) / ((n : ℝ) * ((d + 1 : ℕ) : ℝ)) := rfl
          rw [prod_eq_prod_pow_jointCount, hE, hM]
      _ ≤ ∑ M ∈ box, C * (typeWeight X * typeWeight Y) :=
          sum_le_sum fun M _ => term_le hT hn P hΦ X Y M
      _ = #box * C * (typeWeight X * typeWeight Y) := by rw [sum_const, nsmul_eq_mul]; ring
  rw [sum_comm]
  calc ∑ X : Fin n → κ, ∑ σ : Cfg n (d + 1), ∑ Y : Fin n → κ,
        (if P (edgeTable σ X Y) then ∏ s, T (X s.1) (Y (σ s).1) else 0)
      = ∑ X : Fin n → κ, ∑ Y : Fin n → κ, ∑ σ : Cfg n (d + 1),
        (if P (edgeTable σ X Y) then ∏ s, T (X s.1) (Y (σ s).1) else 0) :=
        sum_congr rfl fun X _ => sum_comm
    _ ≤ ∑ X : Fin n → κ, ∑ Y : Fin n → κ, #box * C * (typeWeight X * typeWeight Y) :=
        sum_le_sum fun X _ => sum_le_sum fun Y _ => hinner X Y
    _ = #box * C * ((∑ X : Fin n → κ, typeWeight X) * (∑ Y : Fin n → κ, typeWeight Y)) := by
        rw [sum_mul_sum, mul_sum]
        refine sum_congr rfl fun X _ => ?_
        rw [mul_sum]
    _ ≤ #box * C * (((n : ℝ) + 1) ^ Fintype.card κ * ((n : ℝ) + 1) ^ Fintype.card κ) := by
        have h1 := sum_typeWeight_le (κ := κ) hn
        have h2 : 0 ≤ ∑ X : Fin n → κ, typeWeight X := sum_nonneg fun X _ => typeWeight_nonneg X
        gcongr
    _ = _ := by rw [hbox_card]

end

end Potts.Hardness.Ports.AsymQuenched
