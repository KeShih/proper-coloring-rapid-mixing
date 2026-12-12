import Endpoint.External.IslandPlan

/-! # Advice and the cancellation of prefix probabilities against counts

At a state `y` the advice records the number `n` of active rounds; the
names `a, b`, a root and the excess `E` of the source; and for each
active round its marker and its holder (or none). The probability bound
attached to the advice is `∏_j (8/q) (8/E)^[round j has a holder]`.

Every active marker except the last has multiplicity at least two in `y`,
so it is one of at most `exc y ≤ 4E` names; the last is one of `q` names.
Summing over the advice, a round other than the last contributes at most
`4E (8/q) (1 + 8m/E) ≤ 1000` and the last at most `q (8/q)(1 + 8m/E) ≤ 8 + m`;
with `10^(n-1) ≤ m` the total is polynomial.
-/

open Finset ColoringFiveQuarters

namespace Endpoint.External

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Advice: number of active rounds; `(a, b, r, E)`; per active round the
marker and the holder. -/
abbrev Adv (V : Type*) := Σ n : ℕ, (ℕ × ℕ × V × ℕ) × (Fin n → ℕ × Option V)

/-- All admissible advice at a state `y`. -/
noncomputable def advSet (q : ℕ) (y : V → ℕ) : Finset (Adv V) := by
  classical
  exact ((range (Fintype.card V + 1)).filter fun n => 10 ^ (n - 1) ≤ Fintype.card V).sigma
    fun n =>
      (range q ×ˢ range q ×ˢ (univ : Finset V) ×ˢ
          (range (Fintype.card V + 1)).filter (fun E => 65 ≤ E ∧ exc y ≤ 4 * E)) ×ˢ
        Fintype.piFinset fun j : Fin n =>
          (if (j : ℕ) + 1 < n then mult2 y else range q) ×ˢ (univ : Finset (Option V))

/-- The probability bound attached to advice. -/
noncomputable def bnd (q : ℕ) (α : Adv V) : ℝ :=
  ∏ j : Fin α.1, ((8 : ℝ) / q *
    (if (α.2.2 j).2.isSome then 8 / (α.2.1.2.2.2 : ℝ) else 1))

set_option linter.unusedSectionVars false in
theorem bnd_nonneg (q : ℕ) (α : Adv V) : 0 ≤ bnd q α := by
  unfold bnd
  refine Finset.prod_nonneg fun j _ => mul_nonneg (by positivity) ?_
  split_ifs <;> positivity

private lemma adv_option_sum {V : Type*} [Fintype V] (q E : ℕ) :
    ∑ h : Option V, ((8 : ℝ) / q * (if h.isSome then 8 / (E : ℝ) else 1)) =
      (8 : ℝ) / q * (1 + Fintype.card V * (8 / (E : ℝ))) := by
  rw [Fintype.sum_option]
  simp [Finset.sum_const, Finset.card_univ]
  ring

private lemma adv_factor {V : Type*} [Fintype V] (q E : ℕ) (C : Finset ℕ) :
    ∑ p ∈ C ×ˢ (univ : Finset (Option V)),
        ((8 : ℝ) / q * (if p.2.isSome then 8 / (E : ℝ) else 1)) =
      (C.card : ℝ) * ((8 : ℝ) / q * (1 + Fintype.card V * (8 / (E : ℝ)))) := by
  rw [Finset.sum_product]
  simp only [adv_option_sum, Finset.sum_const, nsmul_eq_mul]

private lemma adv_prod_le (n : ℕ) (g : Fin (n + 1) → ℝ) (A B : ℝ) (hA : 0 ≤ A)
    (h0 : ∀ j, 0 ≤ g j) (h1 : ∀ j : Fin (n + 1), (j : ℕ) < n → g j ≤ A)
    (h2 : g (Fin.last n) ≤ B) : ∏ j, g j ≤ A ^ n * B := by
  rw [Fin.prod_univ_castSucc]
  refine mul_le_mul ?_ h2 (h0 _) (pow_nonneg hA _)
  calc ∏ i : Fin n, g i.castSucc ≤ ∏ _i : Fin n, A :=
        Finset.prod_le_prod₀ (fun i _ => h0 _) (fun i _ => h1 _ (by simp))
    _ = A ^ n := by simp

private lemma adv_mid (q m E c : ℕ) (hq : 0 < q) (hE : 65 ≤ E) (hEm : E ≤ m) (hmq : m ≤ 2 * q)
    (hc : c ≤ 4 * E) :
    (c : ℝ) * ((8 : ℝ) / q * (1 + m * (8 / (E : ℝ)))) ≤ 1000 := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hE' : (65 : ℝ) ≤ E := by exact_mod_cast hE
  have hEm' : (E : ℝ) ≤ m := by exact_mod_cast hEm
  have hmq' : (m : ℝ) ≤ 2 * q := by exact_mod_cast hmq
  have hc' : (c : ℝ) ≤ 4 * E := by exact_mod_cast hc
  have hE0 : (0 : ℝ) < E := by linarith
  have h1 : (c : ℝ) * ((8 : ℝ) / q * (1 + m * (8 / (E : ℝ)))) ≤
      4 * E * ((8 : ℝ) / q * (1 + m * (8 / (E : ℝ)))) := by
    apply mul_le_mul_of_nonneg_right hc'
    positivity
  have h2 : 4 * (E : ℝ) * ((8 : ℝ) / q * (1 + m * (8 / (E : ℝ)))) = (32 * E + 256 * m) / q := by
    field_simp
    ring
  have h3 : (32 * (E : ℝ) + 256 * m) / q ≤ 1000 := by
    rw [div_le_iff₀ hq']
    linarith
  linarith

private lemma adv_last (q m E : ℕ) (hq : 0 < q) (hE : 65 ≤ E) :
    ((range q).card : ℝ) * ((8 : ℝ) / q * (1 + m * (8 / (E : ℝ)))) ≤ 8 + m := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hE' : (65 : ℝ) ≤ E := by exact_mod_cast hE
  have hE0 : (0 : ℝ) < E := by linarith
  rw [card_range]
  have h2 : (q : ℝ) * ((8 : ℝ) / q * (1 + m * (8 / (E : ℝ)))) = 8 + 64 * m / E := by
    field_simp
    ring
  rw [h2]
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have : 64 * (m : ℝ) / E ≤ m := by
    rw [div_le_iff₀ hE0]
    nlinarith
  linarith


private lemma adv_inner {V : Type*} [Fintype V] (q E n : ℕ) (C : Finset ℕ) (hq : 0 < q)
    (hE : 65 ≤ E) (hEm : E ≤ Fintype.card V) (hmq : Fintype.card V ≤ 2 * q)
    (hC : C.card ≤ 4 * E) (hn : 10 ^ (n - 1) ≤ Fintype.card V) :
    ∑ rd ∈ Fintype.piFinset (fun j : Fin n =>
        (if (j : ℕ) + 1 < n then C else range q) ×ˢ (univ : Finset (Option V))),
      ∏ j : Fin n, ((8 : ℝ) / q * (if (rd j).2.isSome then 8 / (E : ℝ) else 1)) ≤
      ((Fintype.card V ^ 3 * (8 + Fintype.card V) + 1 : ℕ) : ℝ) := by
  rw [← Finset.prod_univ_sum (fun j : Fin n =>
      (if (j : ℕ) + 1 < n then C else range q) ×ˢ (univ : Finset (Option V)))
      (fun _ p => (8 : ℝ) / q * (if p.2.isSome then 8 / (E : ℝ) else 1))]
  simp only [adv_factor]
  cases n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    exact_mod_cast Nat.le_add_left 1 _
  | succ k =>
    refine (adv_prod_le k _ 1000 (8 + Fintype.card V) (by norm_num) ?_ ?_ ?_).trans ?_
    · intro j
      positivity
    · intro j hj
      rw [if_pos (by omega)]
      exact adv_mid q _ E _ hq hE hEm hmq hC
    · rw [if_neg (by simp)]
      exact adv_last q _ E hq hE
    · have hk : 10 ^ k ≤ Fintype.card V := by simpa using hn
      have h3 : 1000 ^ k ≤ Fintype.card V ^ 3 := by
        calc 1000 ^ k = (10 ^ k) ^ 3 := by rw [← pow_mul, show (1000 : ℕ) = 10 ^ 3 by norm_num,
              ← pow_mul, mul_comm]
          _ ≤ Fintype.card V ^ 3 := Nat.pow_le_pow_left hk 3
      have h3' : (1000 : ℝ) ^ k ≤ (Fintype.card V : ℝ) ^ 3 := by exact_mod_cast h3
      push_cast
      have : (1000 : ℝ) ^ k * (8 + Fintype.card V) ≤ (Fintype.card V : ℝ) ^ 3 * (8 + Fintype.card V) :=
        mul_le_mul_of_nonneg_right h3' (by positivity)
      linarith


/-- The summed advice bounds are polynomial. -/
theorem sum_bnd_le {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset ℕ} {q : ℕ}
    (hD : IslandDense G L q) (y : V → ℕ) :
    ∑ α ∈ advSet q y, bnd q α ≤
      100 * (q : ℝ) ^ 3 * ((Fintype.card V : ℝ) + 1) ^ 7 := by
  classical
  have hmq : Fintype.card V ≤ 2 * q := by have := hD.upper; omega
  unfold advSet
  rw [Finset.sum_sigma]
  refine (Finset.sum_le_card_nsmul _ _
    (((q * q * Fintype.card V * (Fintype.card V + 1) : ℕ) : ℝ) *
      ((Fintype.card V ^ 3 * (8 + Fintype.card V) + 1 : ℕ) : ℝ)) ?_).trans ?_
  · intro n hn
    rw [Finset.sum_product]
    refine (Finset.sum_le_card_nsmul _ _
      ((Fintype.card V ^ 3 * (8 + Fintype.card V) + 1 : ℕ) : ℝ) ?_).trans ?_
    · rintro ⟨a, b, r, E⟩ hbase
      simp only [Finset.mem_product, mem_range, mem_filter, mem_univ, true_and] at hbase hn
      obtain ⟨ha, -, hE1, hE2, hE3⟩ := hbase
      exact adv_inner q E n (mult2 y) (by omega) hE2 (by omega) hmq
        ((card_mult2_le y).trans hE3) hn.2
    · rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hc : ((range (Fintype.card V + 1)).filter
          (fun E => 65 ≤ E ∧ exc y ≤ 4 * E)).card ≤ Fintype.card V + 1 :=
        (card_filter_le _ _).trans (by simp)
      have hcard : (range q ×ˢ range q ×ˢ (univ : Finset V) ×ˢ
          (range (Fintype.card V + 1)).filter (fun E => 65 ≤ E ∧ exc y ≤ 4 * E)).card ≤
          q * q * Fintype.card V * (Fintype.card V + 1) := by
        simp only [card_product, card_range, card_univ]
        rw [show q * q * Fintype.card V * (Fintype.card V + 1) =
          q * (q * (Fintype.card V * (Fintype.card V + 1))) by ring]
        gcongr
      exact_mod_cast hcard
  · rw [nsmul_eq_mul]
    have hN : ((range (Fintype.card V + 1)).filter
        (fun n => 10 ^ (n - 1) ≤ Fintype.card V)).card ≤ Fintype.card V + 1 :=
      (card_filter_le _ _).trans (by simp)
    have hqq : q * q ≤ q ^ 3 := by
      rcases Nat.eq_zero_or_pos q with h | h
      · simp [h]
      · rw [← pow_two]
        exact Nat.pow_le_pow_right h (by norm_num)
    have hB : Fintype.card V ^ 3 * (8 + Fintype.card V) + 1 ≤ 8 * (Fintype.card V + 1) ^ 4 := by
      have : 8 * (Fintype.card V + 1) ^ 4 = Fintype.card V ^ 3 * (8 + Fintype.card V) + 1 +
          (7 * Fintype.card V ^ 4 + 24 * Fintype.card V ^ 3 + 48 * Fintype.card V ^ 2 +
            32 * Fintype.card V + 7) := by ring
      omega
    have hnat : ((range (Fintype.card V + 1)).filter
        (fun n => 10 ^ (n - 1) ≤ Fintype.card V)).card *
        ((q * q * Fintype.card V * (Fintype.card V + 1)) *
          (Fintype.card V ^ 3 * (8 + Fintype.card V) + 1)) ≤
        100 * q ^ 3 * (Fintype.card V + 1) ^ 7 := by
      calc _ ≤ (Fintype.card V + 1) * ((q ^ 3 * (Fintype.card V + 1) * (Fintype.card V + 1)) *
            (8 * (Fintype.card V + 1) ^ 4)) := by
            gcongr
            omega
        _ = 8 * q ^ 3 * (Fintype.card V + 1) ^ 7 := by ring
        _ ≤ 100 * q ^ 3 * (Fintype.card V + 1) ^ 7 := by gcongr; norm_num
    have hnat' := (Nat.cast_le (α := ℝ)).2 hnat
    push_cast at hnat' ⊢
    exact hnat'

end Endpoint.External
