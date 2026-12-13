import Potts.Hardness.Ports.AsymDefs

/-! # Simplicity under the regular tilt, part 3: counting tools for the method of types

General finite counting used for the type bounds of 01 (3):
* `plog x M = x log (x / M)` and `(k / M)^k = exp (plog k M)`;
* Stirling-type multinomial bounds in `plog` form;
* the probability trick for colourings with prescribed (joint) counts;
* coset counts for permutations, and the matching orbit lower bounds;
* existence of colourings with prescribed fibre sizes and of matchings with a prescribed
  joint count.
-/

open Finset Filter Topology
open scoped Classical

namespace Potts.Hardness.Ports.AsymSimple

noncomputable section

/-- `plog x M = x log (x / M)`. -/
def plog (x M : ℝ) : ℝ := x * Real.log (x / M)

theorem plog_zero (M : ℝ) : plog 0 M = 0 := by simp [plog]

theorem pow_eq_exp_plog (k : ℕ) {M : ℝ} (h : k = 0 ∨ 0 < M) :
    ((k : ℝ) / M) ^ k = Real.exp (plog k M) := by
  rcases h with h | hM
  · subst h; simp [plog]
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk; simp [plog]
  have hx : 0 < (k : ℝ) / M := div_pos (by exact_mod_cast hk) hM
  unfold plog
  rw [Real.exp_nat_mul, Real.exp_log hx]

/-! ### Stirling bounds -/

/-- Upper Stirling bound, uniform including `k = 0`. -/
theorem factorial_le_upper (k : ℕ) :
    (k.factorial : ℝ) ≤ Real.exp 1 * (k + 1) * ((k : ℝ) / Real.exp 1) ^ k := by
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

/-- Lower Stirling bound. -/
theorem lower_le_factorial (k : ℕ) : ((k : ℝ) / Real.exp 1) ^ k ≤ (k.factorial : ℝ) := by
  have h := Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k
  have hf : (0 : ℝ) < k.factorial := by positivity
  rw [div_le_iff₀ hf] at h
  rw [div_pow, div_le_iff₀ (by positivity), ← Real.exp_nat_mul, mul_comm]
  simpa [mul_comm] using h

theorem pow_div_e_eq (k : ℕ) {K : ℝ} (h : k = 0 ∨ 0 < K) :
    (K / Real.exp 1) ^ k = ((k : ℝ) / Real.exp 1) ^ k * Real.exp (-plog k K) := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk; simp [plog]
  have hK : 0 < K := h.resolve_left (by omega)
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  rw [Real.exp_neg, ← pow_eq_exp_plog k (Or.inr hK), ← inv_pow, ← mul_pow]
  congr 1
  field_simp

/-- Multinomial lower bound: `∏ k_a! ≤ K! ∏ e(k_a + 1) · exp(Σ plog(k_a, K))`. -/
theorem multinom_lower {ι : Type*} [Fintype ι] (k : ι → ℕ) :
    ((∏ a, (k a).factorial : ℕ) : ℝ) ≤ ((∑ a, k a).factorial : ℝ) *
      (∏ a, (Real.exp 1 * ((k a : ℝ) + 1))) * Real.exp (∑ a, plog (k a) (∑ a, k a : ℕ)) := by
  set K := ∑ a, k a with hK
  have hcase : ∀ a, k a = 0 ∨ (0 : ℝ) < (K : ℕ) := by
    intro a
    rcases Nat.eq_zero_or_pos (k a) with h | h
    · exact Or.inl h
    · right
      have : k a ≤ K := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ a)
      exact_mod_cast (lt_of_lt_of_le h this)
  have hterm : ∀ a, ((k a).factorial : ℝ) ≤ Real.exp 1 * ((k a : ℝ) + 1) *
      (((K : ℝ) / Real.exp 1) ^ k a * Real.exp (plog (k a) (K : ℕ))) := by
    intro a
    have h1 := factorial_le_upper (k a)
    have h2 := pow_div_e_eq (k a) (hcase a)
    have h3 : ((k a : ℝ) / Real.exp 1) ^ k a =
        ((K : ℝ) / Real.exp 1) ^ k a * Real.exp (plog (k a) (K : ℕ)) := by
      rw [h2, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    rw [← h3]; exact h1
  push_cast
  calc ∏ a, ((k a).factorial : ℝ)
      ≤ ∏ a, (Real.exp 1 * ((k a : ℝ) + 1) *
          (((K : ℝ) / Real.exp 1) ^ k a * Real.exp (plog (k a) (K : ℕ)))) :=
        Finset.prod_le_prod (fun a _ => by positivity) fun a _ => hterm a
    _ = (∏ a, (Real.exp 1 * ((k a : ℝ) + 1))) * (∏ a, ((K : ℝ) / Real.exp 1) ^ k a) *
          ∏ a, Real.exp (plog (k a) (K : ℕ)) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun a _ => by ring
    _ = (∏ a, (Real.exp 1 * ((k a : ℝ) + 1))) * ((K : ℝ) / Real.exp 1) ^ K *
          Real.exp (∑ a, plog (k a) (K : ℕ)) := by
        rw [Finset.prod_pow_eq_pow_sum, ← Real.exp_sum, ← hK]
    _ ≤ (∏ a, (Real.exp 1 * ((k a : ℝ) + 1))) * (K.factorial : ℝ) *
          Real.exp (∑ a, plog (k a) (K : ℕ)) := by
        gcongr
        exact lower_le_factorial K
    _ = _ := by ring

/-- Multinomial upper bound: `K! ≤ e(K + 1) ∏ k_a! · exp(-Σ plog(k_a, K))`. -/
theorem multinom_upper {ι : Type*} [Fintype ι] (k : ι → ℕ) :
    ((∑ a, k a).factorial : ℝ) ≤ Real.exp 1 * (((∑ a, k a : ℕ) : ℝ) + 1) *
      ((∏ a, (k a).factorial : ℕ) : ℝ) * Real.exp (-∑ a, plog (k a) (∑ a, k a : ℕ)) := by
  set K := ∑ a, k a with hK
  have hcase : ∀ a, k a = 0 ∨ (0 : ℝ) < (K : ℕ) := by
    intro a
    rcases Nat.eq_zero_or_pos (k a) with h | h
    · exact Or.inl h
    · right
      have : k a ≤ K := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ a)
      exact_mod_cast (lt_of_lt_of_le h this)
  have h1 := factorial_le_upper K
  have h2 : ((K : ℝ) / Real.exp 1) ^ K = ∏ a, ((K : ℝ) / Real.exp 1) ^ k a := by
    rw [Finset.prod_pow_eq_pow_sum, ← hK]
  have h3 : ∀ a, ((K : ℝ) / Real.exp 1) ^ k a ≤
      ((k a).factorial : ℝ) * Real.exp (-plog (k a) (K : ℕ)) := by
    intro a
    rw [pow_div_e_eq (k a) (hcase a)]
    gcongr
    exact lower_le_factorial (k a)
  calc (K.factorial : ℝ) ≤ Real.exp 1 * (K + 1) * ((K : ℝ) / Real.exp 1) ^ K := h1
    _ ≤ Real.exp 1 * (K + 1) * ∏ a, (((k a).factorial : ℝ) *
          Real.exp (-plog (k a) (K : ℕ))) := by
        rw [h2]
        exact mul_le_mul_of_nonneg_left
          (Finset.prod_le_prod (fun a _ => by positivity) (fun a _ => h3 a)) (by positivity)
    _ = _ := by
        rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_neg_distrib]
        push_cast
        ring

/-! ### The probability trick -/

/-- `∏_s h (g s) = ∏_x h x ^ #{s | g s = x}`. -/
theorem prod_comp_card {S X : Type*} [Fintype S] [Fintype X] [DecidableEq X] (g : S → X)
    (h : X → ℝ) : ∏ s, h (g s) = ∏ x, h x ^ #{s | g s = x} := by
  rw [← Finset.prod_fiberwise' univ g h]
  exact Finset.prod_congr rfl fun x _ => Finset.prod_const _

/-- Colourings `c` of `S` whose joint counts against `f` are `N` number at most
`exp(-Σ plog(N_ab, #f⁻¹a))`. -/
theorem card_joint_le {S ι κ : Type*} [Fintype S] [DecidableEq S] [Fintype ι] [Fintype κ]
    (f : S → ι) (N : ι → κ → ℕ) :
    (#{c : S → κ | ∀ a b, #{s | f s = a ∧ c s = b} = N a b} : ℝ) ≤
      Real.exp (-∑ a, ∑ b, plog (N a b) (#{s | f s = a} : ℕ)) := by
  set A := (univ : Finset (S → κ)).filter
    (fun c => ∀ a b, #{s | f s = a ∧ c s = b} = N a b) with hAdef
  rcases A.eq_empty_or_nonempty with hA | ⟨c₀, hc₀⟩
  · rw [hA]; simp only [Finset.card_empty, CharP.cast_eq_zero]; positivity
  have hc₀' := (Finset.mem_filter.1 hc₀).2
  set p : ι → κ → ℝ := fun a b => (N a b : ℝ) / #{s | f s = a} with hpdef
  have hp : ∀ a b, 0 ≤ p a b := fun a b => by positivity
  have hrow : ∀ a, ∑ b, N a b = #{s | f s = a} := by
    intro a
    rw [Finset.card_eq_sum_card_fiberwise (f := c₀) (t := univ) (fun _ _ => mem_univ _)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← hc₀' a b, Finset.filter_filter]
  have hsum : ∀ s, ∑ b, p (f s) b = 1 := by
    intro s
    have hpos : (0 : ℝ) < #{s' | f s' = f s} := by
      exact_mod_cast Finset.card_pos.2 ⟨s, by simp⟩
    simp only [p, ← Finset.sum_div]
    rw [div_eq_one_iff_eq hpos.ne']
    exact_mod_cast hrow (f s)
  have hval : ∀ c ∈ A, ∏ s, p (f s) (c s) = ∏ a, ∏ b, p a b ^ N a b := by
    intro c hc
    have hc' := (Finset.mem_filter.1 hc).2
    rw [prod_comp_card (fun s => (f s, c s)) (fun x => p x.1 x.2), Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun b _ => ?_
    rw [← hc' a b]
    congr 2
    ext s; simp [Prod.ext_iff]
  have hmain : (#A : ℝ) * ∏ a, ∏ b, p a b ^ N a b ≤ 1 := by
    calc (#A : ℝ) * ∏ a, ∏ b, p a b ^ N a b = ∑ c ∈ A, ∏ s, p (f s) (c s) := by
          rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ c : S → κ, ∏ s, p (f s) (c s) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun c _ _ => Finset.prod_nonneg fun s _ => hp _ _)
      _ = ∏ s, ∑ b, p (f s) b := by
          rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
      _ = 1 := by simp [hsum]
  have hexp : ∏ a, ∏ b, p a b ^ N a b = Real.exp (∑ a, ∑ b, plog (N a b) (#{s | f s = a} : ℕ)) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun b _ => ?_
    apply pow_eq_exp_plog
    rcases Nat.eq_zero_or_pos (N a b) with h | h
    · exact Or.inl h
    · right
      have : N a b ≤ #{s | f s = a} := by
        rw [← hrow a]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ b)
      exact_mod_cast (lt_of_lt_of_le h this)
  rw [hexp] at hmain
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]
  exact hmain

/-- Colourings of `S` with prescribed fibre sizes `k` number at most
`exp(-Σ plog(k_b, #S))`. -/
theorem card_fiber_le {S κ : Type*} [Fintype S] [DecidableEq S] [Fintype κ] (k : κ → ℕ) :
    (#{c : S → κ | ∀ b, #{s | c s = b} = k b} : ℝ) ≤
      Real.exp (-∑ b, plog (k b) (Fintype.card S : ℕ)) := by
  set A := (univ : Finset (S → κ)).filter (fun c => ∀ b, #{s | c s = b} = k b) with hAdef
  rcases A.eq_empty_or_nonempty with hA | ⟨c₀, hc₀⟩
  · rw [hA]; simp only [Finset.card_empty, CharP.cast_eq_zero]; positivity
  have hc₀' := (Finset.mem_filter.1 hc₀).2
  set p : κ → ℝ := fun b => (k b : ℝ) / (Fintype.card S : ℕ) with hpdef
  have hp : ∀ b, 0 ≤ p b := fun b => by positivity
  have hrow : ∑ b, k b = Fintype.card S := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := c₀) (t := univ)
      (fun _ _ => mem_univ _)]
    exact Finset.sum_congr rfl fun b _ => (hc₀' b).symm
  have hval : ∀ c ∈ A, ∏ s, p (c s) = ∏ b, p b ^ k b := by
    intro c hc
    rw [prod_comp_card c p]
    exact Finset.prod_congr rfl fun b _ => by rw [(Finset.mem_filter.1 hc).2 b]
  have hmain : (#A : ℝ) * ∏ b, p b ^ k b ≤ 1 := by
    calc (#A : ℝ) * ∏ b, p b ^ k b = ∑ c ∈ A, ∏ s, p (c s) := by
          rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ c : S → κ, ∏ s, p (c s) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun c _ _ => Finset.prod_nonneg fun s _ => hp _)
      _ = ∏ _s : S, ∑ b, p b := by
          rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
      _ ≤ 1 := by
          rcases isEmpty_or_nonempty S with hS | hS
          · simp
          · have hpos : (0 : ℝ) < (Fintype.card S : ℕ) := by
              exact_mod_cast Fintype.card_pos
            have hsum : ∑ b, p b = 1 := by
              simp only [p, ← Finset.sum_div]
              rw [div_eq_one_iff_eq hpos.ne']
              exact_mod_cast hrow
            simp [hsum]
  have hexp : ∏ b, p b ^ k b = Real.exp (∑ b, plog (k b) (Fintype.card S : ℕ)) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun b _ => ?_
    apply pow_eq_exp_plog
    rcases Nat.eq_zero_or_pos (k b) with h | h
    · exact Or.inl h
    · right
      have : k b ≤ Fintype.card S := by
        rw [← hrow]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ b)
      exact_mod_cast (lt_of_lt_of_le h this)
  rw [hexp] at hmain
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]
  exact hmain

/-! ### Coset counts -/

/-- Permutations `σ` with `g ∘ σ = c` number at most `∏_b (#g⁻¹ b)!`. -/
theorem card_perm_comp_eq_le {S κ : Type*} [Fintype S] [DecidableEq S] [Fintype κ]
    [DecidableEq κ] (g c : S → κ) :
    #{σ : Equiv.Perm S | g ∘ σ = c} ≤ ∏ b, (Fintype.card {t // g t = b}).factorial := by
  rw [← DomMulAct.stabilizer_card g]
  rcases (univ.filter fun σ : Equiv.Perm S => g ∘ σ = c).eq_empty_or_nonempty with h | ⟨σ₀, hσ₀⟩
  · rw [h]; simp
  have hσ₀' : g ∘ σ₀ = c := (Finset.mem_filter.1 hσ₀).2
  rw [← Fintype.card_coe]
  refine Fintype.card_le_of_injective (fun σ => ⟨σ.1 * σ₀⁻¹, ?_⟩) ?_
  · have hσ := (Finset.mem_filter.1 σ.2).2
    funext t
    have h1 := congrFun hσ (σ₀⁻¹ t)
    have h2 := congrFun hσ₀' (σ₀⁻¹ t)
    simp only [Function.comp_apply] at h1 h2
    simp only [Function.comp_apply, Equiv.Perm.mul_apply]
    rw [h1, ← h2]; simp
  · intro σ τ hστ
    simp only [Subtype.mk.injEq, mul_left_inj] at hστ
    exact Subtype.ext hστ

/-- Matchings with prescribed joint counts are at most the colourings with these joint counts
times the right coset size. -/
theorem card_perm_joint_le {S ι : Type*} [Fintype S] [DecidableEq S] [Fintype ι]
    [DecidableEq ι] (Xs Ys : S → ι) (N : ι → ι → ℕ) :
    #{σ : Equiv.Perm S | ∀ a b, #{s | Xs s = a ∧ Ys (σ s) = b} = N a b} ≤
      (∏ b, (Fintype.card {t // Ys t = b}).factorial) *
        #{c : S → ι | ∀ a b, #{s | Xs s = a ∧ c s = b} = N a b} := by
  refine Finset.card_le_mul_card_image_of_maps_to (f := fun σ : Equiv.Perm S => Ys ∘ σ)
    ?_ _ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    exact hσ
  · intro c _
    refine le_trans (Finset.card_le_card ?_) (card_perm_comp_eq_le Ys c)
    intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    exact hσ.2

/-! ### Orbit lower bounds -/

/-- `|S|! ≤ #{f | fibre sizes of f₀} · ∏_b (#f₀⁻¹ b)!`. -/
theorem card_fiber_ge {S κ : Type*} [Fintype S] [DecidableEq S] [Fintype κ] [DecidableEq κ]
    (f₀ : S → κ) :
    (Fintype.card S).factorial ≤ (∏ b, (Fintype.card {t // f₀ t = b}).factorial) *
      #{f : S → κ | ∀ b, #{s | f s = b} = #{s | f₀ s = b}} := by
  rw [← Fintype.card_perm, ← Finset.card_univ]
  refine Finset.card_le_mul_card_image_of_maps_to (f := fun σ : Equiv.Perm S => f₀ ∘ σ)
    ?_ _ ?_
  · intro σ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro b
    exact Finset.card_equiv σ (fun s => by simp)
  · intro c _
    refine le_trans (Finset.card_le_card ?_) (card_perm_comp_eq_le f₀ c)
    intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    exact hσ

/-- Two-sided orbit bound for matchings with prescribed joint counts:
`∏_a (#Xs⁻¹a)! ∏_b (#Ys⁻¹b)! ≤ #{σ | joint counts of σ₀} · ∏_{a,b} N_ab!`. -/
theorem card_perm_joint_ge {S ι : Type*} [Fintype S] [DecidableEq S] [Fintype ι]
    [DecidableEq ι] (Xs Ys : S → ι) (σ₀ : Equiv.Perm S) :
    (∏ a, (Fintype.card {t // Xs t = a}).factorial) *
        (∏ b, (Fintype.card {t // Ys t = b}).factorial) ≤
      (∏ p : ι × ι, (Fintype.card {t // (Xs t, Ys (σ₀ t)) = p}).factorial) *
        #{σ : Equiv.Perm S | ∀ a b, #{s | Xs s = a ∧ Ys (σ s) = b} =
          #{s | Xs s = a ∧ Ys (σ₀ s) = b}} := by
  set HL := (univ : Finset (Equiv.Perm S)).filter fun π : Equiv.Perm S => Xs ∘ ⇑π = Xs
    with hHL
  set HR := (univ : Finset (Equiv.Perm S)).filter fun ρ : Equiv.Perm S => Ys ∘ ⇑ρ = Ys
    with hHR
  have hHLc : #HL = ∏ a, (Fintype.card {t // Xs t = a}).factorial := by
    rw [← DomMulAct.stabilizer_card Xs, Fintype.card_subtype]
  have hHRc : #HR = ∏ b, (Fintype.card {t // Ys t = b}).factorial := by
    rw [← DomMulAct.stabilizer_card Ys, Fintype.card_subtype]
  rw [← hHLc, ← hHRc, ← Finset.card_product]
  refine Finset.card_le_mul_card_image_of_maps_to
    (f := fun x : Equiv.Perm S × Equiv.Perm S => x.2 * σ₀ * x.1) ?_ _ ?_
  · rintro ⟨π, ρ⟩ hx
    simp only [Finset.mem_product, hHL, hHR, Finset.mem_filter, Finset.mem_univ,
      true_and] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro a b
    refine Finset.card_equiv π (fun x => ?_)
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, Equiv.Perm.mul_apply]
    have h1 := congrFun hx.1 x
    have h2 := congrFun hx.2 (σ₀ (π x))
    simp only [Function.comp_apply] at h1 h2
    rw [h1, h2]
  · intro σ _
    have hG := card_perm_comp_eq_le (fun t => (Xs t, Ys (σ₀ t))) (fun t => (Xs t, Ys (σ t)))
    refine le_trans ?_ hG
    refine Finset.card_le_card_of_injOn (fun x => x.1) ?_ ?_
    · rintro ⟨π, ρ⟩ hx
      simp only [Finset.coe_filter, Finset.mem_product, hHL, hHR, Finset.mem_filter,
        Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      obtain ⟨⟨h1, h2⟩, h3⟩ := hx
      funext t
      simp only [Function.comp_apply, Prod.mk.injEq]
      refine ⟨congrFun h1 t, ?_⟩
      rw [← h3]
      simp only [Equiv.Perm.mul_apply]
      exact (congrFun h2 (σ₀ (π t))).symm
    · rintro ⟨π, ρ⟩ hx ⟨π', ρ'⟩ hx' heq
      simp only [Finset.coe_filter, Finset.mem_product, hHL, hHR, Finset.mem_filter,
        Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx hx' heq
      subst heq
      have : ρ * σ₀ * π = ρ' * σ₀ * π := hx.2.trans hx'.2.symm
      rw [mul_left_inj, mul_left_inj] at this
      rw [this]

/-! ### Existence of colourings and matchings with prescribed counts -/

theorem exists_fun_card_fiber {α κ : Type*} [Fintype α] [Fintype κ] [DecidableEq κ]
    (m : κ → ℕ) (h : ∑ b, m b = Fintype.card α) :
    ∃ g : α → κ, ∀ b, #{x | g x = b} = m b := by
  have hc : Fintype.card α = Fintype.card (Σ b, Fin (m b)) := by
    rw [Fintype.card_sigma]; simp [h]
  set e := Fintype.equivOfCardEq hc
  refine ⟨fun x => (e x).1, fun b => ?_⟩
  have h1 : #{x | (e x).1 = b} = #{y : Σ b, Fin (m b) | y.1 = b} :=
    Finset.card_equiv e (fun x => by simp)
  rw [h1]
  have h2 : (univ.filter fun y : (Σ b, Fin (m b)) => y.1 = b) =
      ({b} : Finset κ).sigma fun b => (univ : Finset (Fin (m b))) := by
    ext ⟨b', i⟩; simp
  rw [h2, Finset.card_sigma, Finset.sum_singleton, Finset.card_univ, Fintype.card_fin]

theorem exists_refine {α ι κ : Type*} [Fintype α] [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (f : α → ι) (m : ι → κ → ℕ) (h : ∀ a, ∑ b, m a b = #{x | f x = a}) :
    ∃ g : α → κ, ∀ a b, #{x | f x = a ∧ g x = b} = m a b := by
  have hex : ∀ a, ∃ g : {x // f x = a} → κ, ∀ b, #{y | g y = b} = m a b := fun a =>
    exists_fun_card_fiber (m a) (by rw [h a, Fintype.card_subtype])
  choose G hG using hex
  refine ⟨fun x => G (f x) ⟨x, rfl⟩, fun a b => ?_⟩
  have key : ∀ (x : α) (hx : f x = a), G (f x) ⟨x, rfl⟩ = G a ⟨x, hx⟩ := by
    intro x hx; subst hx; rfl
  rw [← hG a b]
  symm
  refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact ⟨y.2, by rw [key y.1 y.2]; exact hy⟩
  · intro y₁ _ y₂ _ h; exact Subtype.ext h
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    refine ⟨⟨x, hx.1⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← key x hx.1]; exact hx.2

theorem exists_perm_comp_eq {α κ : Type*} [Fintype α] [DecidableEq α] [Fintype κ]
    [DecidableEq κ] (g₁ g₂ : α → κ) (h : ∀ b, #{x | g₁ x = b} = #{x | g₂ x = b}) :
    ∃ σ : Equiv.Perm α, ∀ x, g₂ (σ x) = g₁ x := by
  have he : ∀ b, {x // g₁ x = b} ≃ {x // g₂ x = b} := fun b =>
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype, h b])
  exact ⟨Equiv.ofFiberEquiv he, Equiv.ofFiberEquiv_map he⟩

/-- A matching with prescribed joint counts exists when the row and column sums match the
class sizes of the two colourings. -/
theorem exists_perm_joint {S ι : Type*} [Fintype S] [DecidableEq S] [Fintype ι]
    [DecidableEq ι] (Xs Ys : S → ι) (N : ι → ι → ℕ)
    (hrow : ∀ a, ∑ b, N a b = #{s | Xs s = a}) (hcol : ∀ b, ∑ a, N a b = #{s | Ys s = b}) :
    ∃ σ : Equiv.Perm S, ∀ a b, #{s | Xs s = a ∧ Ys (σ s) = b} = N a b := by
  obtain ⟨gL, hgL⟩ := exists_refine Xs N hrow
  obtain ⟨gR, hgR⟩ := exists_refine Ys (fun b a => N a b) hcol
  -- left labels `(Xs s, gL s)`, right labels `(gR r, Ys r)`
  have hfib : ∀ p : ι × ι, #{s | (Xs s, gL s) = p} = #{r | (gR r, Ys r) = p} := by
    rintro ⟨a, b⟩
    have e1 : #{s | (Xs s, gL s) = (a, b)} = #{s | Xs s = a ∧ gL s = b} := by
      congr 1; ext s; simp
    have e2 : #{r | (gR r, Ys r) = (a, b)} = #{r | Ys r = b ∧ gR r = a} := by
      congr 1; ext r; simp [and_comm]
    rw [e1, e2, hgL, hgR]
  obtain ⟨σ, hσ⟩ := exists_perm_comp_eq (fun s => (Xs s, gL s)) (fun r => (gR r, Ys r)) hfib
  refine ⟨σ, fun a b => ?_⟩
  rw [← hgL a b]
  congr 1; ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have h := hσ s
  simp only [Prod.mk.injEq] at h
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [← h.2]; exact h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h.2]; exact h2⟩

end

end Potts.Hardness.Ports.AsymSimple
