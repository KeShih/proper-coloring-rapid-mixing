import Potts.Hardness.Ports.AsymDefs

/-! # Quenched phase concentration, part 1: counting configurations by colour counts

Helpers for `quenched_phase_concentration` (`Ports/AsymQuenched.lean`), PORTS §2–3 and 01 (3):
the first-moment upper bound by types in the configuration model, for an arbitrary finite
colour set `κ` (used with `κ = Fin q × Fin q`, two replicas).

For left colours `X`, right colours `Y` and a configuration `σ`, `jointCount σ X Y i j` counts the
stubs of colour `i` matched into a vertex of colour `j`. This file proves:
* `card_jointCount_le`: the configurations with a prescribed count matrix `M` inject into pairs
  (stub pattern with counts `M`, colour-preserving permutation of the right stubs), so
  `#{σ | jointCount σ = M} ≤ #{patterns} · ∏_j (Δ b_j)!` (`DomMulAct.stabilizer_card`);
* `card_patternCount_mul_le`: the entropy bound on patterns, from `Σ_c ∏_s p(s, c s) = 1`;
* `factorial_le_stirling`, `pow_le_factorial`, `prod_factorial_le`: the Stirling bounds
  `k! ≤ e (k+1) (k/e)^k`, `(m/e)^m ≤ m!` and the multinomial lower bound;
* `sum_typeWeight_le`: `Σ_X e^{-n H(type X)} ≤ (n+1)^{|κ|}`.
-/

open Finset Real
open scoped Classical

namespace Potts.Hardness.Ports.AsymQuenched

open Potts.Hardness Potts.Hardness.Ports

noncomputable section

variable {n Δ : ℕ} {κ : Type*} [Fintype κ]

/-! ### Count matrices -/

/-- Joint colour counts of a configuration: stubs of left colour `i` matched into a vertex of
right colour `j`. -/
def jointCount (σ : Cfg n Δ) (X Y : Fin n → κ) (i j : κ) : ℕ :=
  #{s : Fin n × Fin Δ | X s.1 = i ∧ Y (σ s).1 = j}

/-- Joint counts of left colours and a stub pattern `c` (the colour each stub is sent to). -/
def patternCount (X : Fin n → κ) (c : Fin n × Fin Δ → κ) (i j : κ) : ℕ :=
  #{s : Fin n × Fin Δ | X s.1 = i ∧ c s = j}

/-- The vertex type (colour counts) of a colouring. -/
def vtype (X : Fin n → κ) (i : κ) : ℕ := #{v | X v = i}

omit [Fintype κ] in
theorem card_stub_fiber (X : Fin n → κ) (i : κ) :
    #{s : Fin n × Fin Δ | X s.1 = i} = Δ * vtype X i := by
  have h1 : (univ.filter fun s : Fin n × Fin Δ => X s.1 = i) =
      (univ.filter fun v => X v = i) ×ˢ (univ : Finset (Fin Δ)) := by
    ext s; simp
  rw [h1, card_product, card_univ, Fintype.card_fin, vtype, mul_comm]

/-- Row sums of a pattern count. -/
theorem sum_patternCount_row (X : Fin n → κ) (c : Fin n × Fin Δ → κ) (i : κ) :
    ∑ j, patternCount X c i j = Δ * vtype X i := by
  rw [← card_stub_fiber X i, card_eq_sum_card_fiberwise (f := c) (t := univ)
    (fun _ _ => mem_coe.2 (mem_univ _))]
  refine sum_congr rfl fun j _ => ?_
  rw [patternCount, filter_filter]

/-- Column sums of a count matrix. -/
theorem sum_jointCount_col (σ : Cfg n Δ) (X Y : Fin n → κ) (j : κ) :
    ∑ i, jointCount σ X Y i j = Δ * vtype Y j := by
  have h1 : #{s : Fin n × Fin Δ | Y (σ s).1 = j} = #{t : Fin n × Fin Δ | Y t.1 = j} := by
    rw [card_filter, card_filter]
    exact Equiv.sum_comp σ (fun t => if Y t.1 = j then 1 else 0)
  rw [← card_stub_fiber Y j, ← h1, card_eq_sum_card_fiberwise (f := fun s => X s.1) (t := univ)
    (fun _ _ => mem_coe.2 (mem_univ _))]
  refine sum_congr rfl fun i _ => ?_
  rw [jointCount, filter_filter]
  congr 1
  exact filter_congr fun s _ => and_comm

theorem sum_vtype (X : Fin n → κ) : ∑ i, vtype X i = n := by
  have h := card_eq_sum_card_fiberwise (f := X) (s := (univ : Finset (Fin n))) (t := univ)
    (fun _ _ => mem_coe.2 (mem_univ _))
  rw [card_univ, Fintype.card_fin] at h
  exact h.symm

omit [Fintype κ] in
theorem vtype_le (X : Fin n → κ) (i : κ) : vtype X i ≤ n := by
  calc vtype X i ≤ #(univ : Finset (Fin n)) := card_le_card (filter_subset _ _)
    _ = n := by rw [card_univ, Fintype.card_fin]

omit [Fintype κ] in
theorem jointCount_le (σ : Cfg n Δ) (X Y : Fin n → κ) (i j : κ) : jointCount σ X Y i j ≤ n * Δ := by
  calc jointCount σ X Y i j ≤ #(univ : Finset (Fin n × Fin Δ)) := card_le_card (filter_subset _ _)
    _ = n * Δ := by rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

omit [Fintype κ] in
theorem one_le_vtype (X : Fin n → κ) (v : Fin n) : 1 ≤ vtype X (X v) :=
  card_pos.2 ⟨v, by simp⟩

/-! ### Products over fibres -/

omit [Fintype κ] in
theorem prod_comp_eq_prod_pow {α β : Type*} [Fintype α] [Fintype β] (g : α → β) (f : β → ℝ) :
    ∏ a, f (g a) = ∏ b, f b ^ #{a | g a = b} := by
  rw [← prod_fiberwise univ g (fun a => f (g a))]
  refine prod_congr rfl fun b _ => ?_
  rw [prod_congr rfl (fun a ha => by rw [(mem_filter.1 ha).2]), prod_const]

theorem prod_pair_eq {α : Type*} [Fintype α] (g₁ g₂ : α → κ) (f : κ → κ → ℝ) :
    ∏ a, f (g₁ a) (g₂ a) = ∏ i, ∏ j, f i j ^ #{a | g₁ a = i ∧ g₂ a = j} := by
  rw [prod_comp_eq_prod_pow (fun a => (g₁ a, g₂ a)) (fun p => f p.1 p.2),
    Fintype.prod_prod_type]
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  simp only [Prod.mk.injEq]

/-- `x^k = exp (k log x)` whenever `x > 0` or `k = 0`. -/
theorem pow_eq_exp_mul_log {x : ℝ} {k : ℕ} (h : k ≠ 0 → 0 < x) :
    x ^ k = exp (k * log x) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [← Real.exp_log (pow_pos (h hk.ne') k), Real.log_pow]

/-- `(k/m)^k = exp (-m · negMulLog (k/m))`. -/
theorem natDiv_pow_eq_exp (k : ℕ) {m : ℝ} (hm : 0 < m) :
    ((k : ℝ) / m) ^ k = exp (-m * negMulLog ((k : ℝ) / m)) := by
  rw [pow_eq_exp_mul_log fun hk => div_pos (by exact_mod_cast Nat.pos_of_ne_zero hk) hm,
    Real.negMulLog]
  congr 1
  field_simp

/-! ### Configurations with given counts -/

/-- Configurations sending every stub to a prescribed colour pattern: at most the number of
colour-preserving permutations of the stubs, `∏_j (Δ b_j)!`. -/
theorem card_fiber_le (Y : Fin n → κ) (c : Fin n × Fin Δ → κ) :
    #{σ : Cfg n Δ | ∀ s, Y (σ s).1 = c s} ≤ ∏ j, (Δ * vtype Y j).factorial := by
  set ρ : Fin n × Fin Δ → κ := fun t => Y t.1 with hρ
  have hcard : Fintype.card {g : Equiv.Perm (Fin n × Fin Δ) // ρ ∘ g = ρ} =
      ∏ j, (Δ * vtype Y j).factorial := by
    rw [DomMulAct.stabilizer_card]
    refine prod_congr rfl fun j _ => ?_
    rw [Fintype.card_subtype, card_stub_fiber]
  rcases (#{σ : Cfg n Δ | ∀ s, Y (σ s).1 = c s}).eq_zero_or_pos with h0 | hpos
  · rw [h0]; exact Nat.zero_le _
  obtain ⟨σ₀, hσ₀⟩ := card_pos.1 hpos
  have hσ₀' : ∀ s, Y (σ₀ s).1 = c s := (mem_filter.1 hσ₀).2
  rw [← hcard, ← Fintype.card_subtype]
  refine Fintype.card_le_of_injective (fun σ => ⟨σ.1 * σ₀⁻¹, ?_⟩) ?_
  · funext t
    have h1 : σ₀ (σ₀⁻¹ t) = t := by simp
    simp only [Function.comp_apply, Equiv.Perm.mul_apply, hρ]
    rw [σ.2 (σ₀⁻¹ t), ← hσ₀' (σ₀⁻¹ t), h1]
  · intro σ₁ σ₂ h
    exact Subtype.ext (mul_right_cancel (congrArg Subtype.val h))

/-- **Configurations with a given count matrix** inject into (pattern, permutation) pairs. -/
theorem card_jointCount_le (X Y : Fin n → κ) (M : κ → κ → ℕ) :
    #{σ : Cfg n Δ | jointCount σ X Y = M} ≤
      #{c : Fin n × Fin Δ → κ | patternCount X c = M} * ∏ j, (Δ * vtype Y j).factorial := by
  rw [card_eq_sum_card_fiberwise (f := fun σ : Cfg n Δ => fun s => Y (σ s).1)
    (t := {c : Fin n × Fin Δ → κ | patternCount X c = M}) ?maps]
  · rw [← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun c _ => le_trans (card_le_card ?_) (card_fiber_le Y c)
    intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ ⊢
    exact fun s => congrFun hσ.2 s
  · intro σ hσ
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hσ ⊢
    exact hσ

/-- **Entropy bound on patterns**: if `p(i, ·)` is a probability vector on every left colour
that occurs, then `#{c | patternCount c = M} · ∏ p_ij^{M_ij} ≤ 1`. -/
theorem card_patternCount_mul_le (X : Fin n → κ) (M : κ → κ → ℕ) (p : κ → κ → ℝ)
    (hp : ∀ i j, 0 ≤ p i j) (hp1 : ∀ v, ∑ j, p (X v) j = 1) :
    (#{c : Fin n × Fin Δ → κ | patternCount X c = M} : ℝ) * ∏ i, ∏ j, p i j ^ M i j ≤ 1 := by
  have hsum : ∑ c : Fin n × Fin Δ → κ, ∏ s, p (X s.1) (c s) = 1 := by
    rw [← Fintype.prod_sum (fun (s : Fin n × Fin Δ) (j : κ) => p (X s.1) j)]
    exact prod_eq_one fun s _ => hp1 s.1
  rw [← hsum]
  calc (#{c : Fin n × Fin Δ → κ | patternCount X c = M} : ℝ) * ∏ i, ∏ j, p i j ^ M i j
      = ∑ c ∈ univ.filter (fun c : Fin n × Fin Δ → κ => patternCount X c = M),
          ∏ s : Fin n × Fin Δ, p (X s.1) (c s) := by
        rw [sum_congr rfl fun c hc => ?_, sum_const, nsmul_eq_mul]
        rw [prod_pair_eq (fun s : Fin n × Fin Δ => X s.1) c p]
        rw [← (mem_filter.1 hc).2]
        rfl
    _ ≤ ∑ c : Fin n × Fin Δ → κ, ∏ s : Fin n × Fin Δ, p (X s.1) (c s) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun c _ _ =>
          prod_nonneg fun s _ => hp _ _

/-! ### Stirling bounds -/

theorem factorial_le_stirling (k : ℕ) :
    (k.factorial : ℝ) ≤ exp 1 * (k + 1) * ((k : ℝ) / exp 1) ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [Nat.factorial_zero, Nat.cast_one, CharP.cast_eq_zero, zero_add, mul_one,
      pow_zero]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have h1 : Stirling.stirlingSeq (k' + 1) ≤ Stirling.stirlingSeq (0 + 1) :=
    Stirling.stirlingSeq'_antitone (Nat.zero_le k')
  rw [zero_add, Stirling.stirlingSeq_one] at h1
  unfold Stirling.stirlingSeq at h1
  set x : ℝ := ((k' + 1 : ℕ) : ℝ) with hx
  have hx0 : 0 < x := by rw [hx]; positivity
  have hpos : 0 < √(2 * x) * (x / exp 1) ^ (k' + 1) := by positivity
  rw [div_le_iff₀ hpos] at h1
  have h2 : exp 1 / √2 * (√(2 * x) * (x / exp 1) ^ (k' + 1)) =
      exp 1 * √x * (x / exp 1) ^ (k' + 1) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have : (0 : ℝ) < √2 := by positivity
    field_simp
  have h3 : √x ≤ x + 1 := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  calc ((k' + 1).factorial : ℝ) ≤ exp 1 * √x * (x / exp 1) ^ (k' + 1) := h2 ▸ h1
    _ ≤ exp 1 * (x + 1) * (x / exp 1) ^ (k' + 1) := by gcongr

theorem pow_le_factorial (m : ℕ) : ((m : ℝ) / exp 1) ^ m ≤ m.factorial := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have h := Stirling.le_factorial_stirling m
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : 1 ≤ √(2 * π * m) := by
    rw [Real.one_le_sqrt]
    nlinarith [Real.pi_gt_three]
  calc ((m : ℝ) / exp 1) ^ m = 1 * ((m : ℝ) / exp 1) ^ m := (one_mul _).symm
    _ ≤ √(2 * π * m) * ((m : ℝ) / exp 1) ^ m := by gcongr
    _ ≤ _ := h

/-- **Multinomial lower bound**: `∏_j k_j! ≤ m! (e (m+1))^{|κ|} e^{-m H(k/m)}`. -/
theorem prod_factorial_le (k : κ → ℕ) {m : ℕ} (hm : 0 < m) (hk : ∑ j, k j = m) :
    ∏ j, ((k j).factorial : ℝ) ≤
      m.factorial * (exp 1 * (m + 1)) ^ Fintype.card κ *
        exp (-(m : ℝ) * ∑ j, negMulLog ((k j : ℝ) / m)) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hkm : ∀ j, k j ≤ m := fun j =>
    hk ▸ single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (mem_univ j)
  have he : (0 : ℝ) < exp 1 := exp_pos 1
  calc ∏ j, ((k j).factorial : ℝ)
      ≤ ∏ j, (exp 1 * (m + 1) * (((k j : ℝ) / m) ^ k j * ((m : ℝ) / exp 1) ^ k j)) := by
        refine prod_le_prod (fun j _ => by positivity) fun j _ => ?_
        calc ((k j).factorial : ℝ) ≤ exp 1 * (k j + 1) * ((k j : ℝ) / exp 1) ^ k j :=
              factorial_le_stirling _
          _ ≤ exp 1 * (m + 1) * ((k j : ℝ) / exp 1) ^ k j := by
              gcongr; exact_mod_cast hkm j
          _ = _ := by
              rw [← mul_pow]; congr 2; field_simp
    _ = (exp 1 * (m + 1)) ^ Fintype.card κ * ((m : ℝ) / exp 1) ^ m *
          ∏ j, ((k j : ℝ) / m) ^ k j := by
        rw [prod_mul_distrib, prod_const, prod_mul_distrib, prod_pow_eq_pow_sum, hk, card_univ]
        ring
    _ ≤ (exp 1 * (m + 1)) ^ Fintype.card κ * m.factorial * ∏ j, ((k j : ℝ) / m) ^ k j := by
        have h0 : 0 ≤ ∏ j, ((k j : ℝ) / m) ^ k j := prod_nonneg fun j _ => by positivity
        gcongr
        exact pow_le_factorial m
    _ = _ := by
        rw [prod_congr rfl fun j _ => natDiv_pow_eq_exp (k j) hm', ← Real.exp_sum, mul_sum]
        ring

/-! ### Sum over colourings of the type weights -/

/-- `e^{-n H(type X)}`, the probability of `X` under the i.i.d. law with its own type. -/
def typeWeight (X : Fin n → κ) : ℝ := exp (-(n : ℝ) * ∑ i, negMulLog ((vtype X i : ℝ) / n))

theorem typeWeight_nonneg (X : Fin n → κ) : 0 ≤ typeWeight X := (exp_pos _).le

theorem typeWeight_eq_prod (hn : 0 < n) (X : Fin n → κ) :
    typeWeight X = ∏ v, ((vtype X (X v) : ℝ) / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [prod_comp_eq_prod_pow X (fun i => (vtype X i : ℝ) / n), typeWeight, mul_sum, Real.exp_sum]
  exact prod_congr rfl fun i _ => (natDiv_pow_eq_exp (vtype X i) hn').symm

/-- **`Σ_X e^{-n H(type X)} ≤ (n+1)^{|κ|}`**: one unit of mass per type class. -/
theorem sum_typeWeight_le (hn : 0 < n) :
    ∑ X : Fin n → κ, typeWeight X ≤ ((n : ℝ) + 1) ^ Fintype.card κ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set box : Finset (κ → ℕ) := Fintype.piFinset fun _ => range (n + 1) with hbox
  have hmaps : ∀ X ∈ (univ : Finset (Fin n → κ)), vtype X ∈ box := fun X _ => by
    rw [hbox, Fintype.mem_piFinset]
    exact fun i => mem_range.2 (Nat.lt_succ_of_le (vtype_le X i))
  rw [← sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ A ∈ box,
      ∑ X ∈ univ.filter (fun X : Fin n → κ => vtype X = A), typeWeight X ≤ 1 := by
    intro A _
    rcases (univ.filter fun X : Fin n → κ => vtype X = A).eq_empty_or_nonempty with he | hne
    · rw [he, sum_empty]; exact zero_le_one
    obtain ⟨X₀, hX₀⟩ := hne
    have hA : ∑ i, A i = n := by rw [← (mem_filter.1 hX₀).2, sum_vtype]
    calc ∑ X ∈ univ.filter (fun X : Fin n → κ => vtype X = A), typeWeight X
        = ∑ X ∈ univ.filter (fun X : Fin n → κ => vtype X = A), ∏ v, ((A (X v) : ℝ) / n) := by
          refine sum_congr rfl fun X hX => ?_
          rw [typeWeight_eq_prod hn, (mem_filter.1 hX).2]
      _ ≤ ∑ X : Fin n → κ, ∏ v, ((A (X v) : ℝ) / n) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun X _ _ =>
            prod_nonneg fun v _ => by positivity
      _ = 1 := by
          rw [← Fintype.prod_sum (fun _ i => (A i : ℝ) / n)]
          refine prod_eq_one fun v _ => ?_
          rw [← sum_div, ← Nat.cast_sum, hA, div_self hn'.ne']
  calc ∑ A ∈ box, ∑ X ∈ univ.filter (fun X : Fin n → κ => vtype X = A), typeWeight X
        ≤ ∑ A ∈ box, (1 : ℝ) := sum_le_sum hfib
    _ = ((n : ℝ) + 1) ^ Fintype.card κ := by
        rw [sum_const, nsmul_eq_mul, mul_one, hbox, Fintype.card_piFinset]
        simp [card_range]

end

end Potts.Hardness.Ports.AsymQuenched
