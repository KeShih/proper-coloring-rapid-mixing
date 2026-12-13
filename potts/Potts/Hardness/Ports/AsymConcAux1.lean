import Potts.Hardness.Ports.AsymDefs

/-!
# Layer (ii), §2: counting inputs for the type bound (01 (3), upper half)

General finite counting lemmas behind `typeSum_le` (`AsymConcAux2.lean`). None of them
uses factorial asymptotics beyond the two global Stirling bounds.

* `card_mul_le_prod_sum`: the probability trick: a set `G` of colourings `c : S → κ`
  whose product weight `∏_s w_s(c s)` is at least `m` has `#G · m ≤ ∏_s Σ_b w_s(b)`.
* `card_counts_mul_le`, `card_jointCounts_mul_le`: colourings with prescribed counts
  (resp. joint counts against a fixed colouring `f`) number at most `∏ r_b^{-A_b}`
  (resp. `∏ p_ab^{-N_ab}`) for any sub-probability vector `r` (resp. rows `p_a`).
* `card_perm_comp_eq_le`: permutations `σ` with `g ∘ σ = c` number at most
  `∏_b (#g⁻¹ b)!` (a coset of the stabilizer of `g`).
* `factorial_le_upper`, `lower_le_factorial`: `k! ≤ e (k+1) (k/e)^k` and `(k/e)^k ≤ k!`.
* `prod_factorial_le`: `∏_b C_b! ≤ (e (L+1))^{|κ|} L! ∏_b (C_b/L)^{C_b}` when `Σ C_b = L`.
* `pow_eq_exp_mul_log`: `x^k = exp (k log x)` when `k ≠ 0 → 0 < x`.
-/

open Finset
open scoped Classical

namespace Potts.Hardness.Ports.AsymConc

noncomputable section

/-- `∏_s h (g s) = ∏_x h x ^ #{s | g s = x}`. -/
theorem prod_comp_eq_prod_pow_card {S X : Type*} [Fintype S] [Fintype X] (g : S → X)
    (h : X → ℝ) : ∏ s, h (g s) = ∏ x, h x ^ #{s | g s = x} := by
  rw [← Finset.prod_fiberwise' univ g h]
  exact Finset.prod_congr rfl fun x _ => Finset.prod_const _

/-- **Probability trick.** If every colouring in `G` has product weight at least `m`, then
`#G · m ≤ ∏_s Σ_b w_s(b)`. -/
theorem card_mul_le_prod_sum {S κ : Type*} [Fintype S] [DecidableEq S] [Fintype κ]
    (w : S → κ → ℝ) (hw : ∀ s b, 0 ≤ w s b) (G : Finset (S → κ)) (m : ℝ)
    (hm : ∀ c ∈ G, m ≤ ∏ s, w s (c s)) : (#G : ℝ) * m ≤ ∏ s, ∑ b, w s b := by
  calc (#G : ℝ) * m = ∑ _c ∈ G, m := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ c ∈ G, ∏ s, w s (c s) := Finset.sum_le_sum hm
    _ ≤ ∑ c : S → κ, ∏ s, w s (c s) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun c _ _ => Finset.prod_nonneg fun s _ => hw _ _)
    _ = ∏ s, ∑ b, w s b := by rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

/-- Colourings with prescribed colour counts `A`: `#{c} · ∏_b r_b^{A_b} ≤ 1` for every
sub-probability vector `r`. -/
theorem card_counts_mul_le {S κ : Type*} [Fintype S] [DecidableEq S] [Fintype κ] (r : κ → ℝ)
    (hr : ∀ b, 0 ≤ r b) (hsum : ∑ b, r b ≤ 1) (A : κ → ℕ) :
    (#{c : S → κ | ∀ b, #{s | c s = b} = A b} : ℝ) * ∏ b, r b ^ A b ≤ 1 := by
  refine (card_mul_le_prod_sum (fun _ b => r b) (fun _ b => hr b) _ _ ?_).trans
    (Finset.prod_le_one (fun s _ => Finset.sum_nonneg fun b _ => hr _) fun s _ => hsum)
  intro c hc
  have hc' := (Finset.mem_filter.1 hc).2
  rw [prod_comp_eq_prod_pow_card c r]
  exact le_of_eq (Finset.prod_congr rfl fun b _ => by rw [hc' b])

/-- Colourings `c` with prescribed joint counts `N` against a fixed colouring `f`:
`#{c} · ∏_a ∏_b p_ab^{N_ab} ≤ 1` for all nonnegative rows `p_a` of total mass at most one. -/
theorem card_jointCounts_mul_le {S ι κ : Type*} [Fintype S] [DecidableEq S] [Fintype ι]
    [Fintype κ]
    (f : S → ι) (p : ι → κ → ℝ) (hp : ∀ a b, 0 ≤ p a b) (hsum : ∀ a, ∑ b, p a b ≤ 1)
    (N : ι → κ → ℕ) :
    (#{c : S → κ | ∀ a b, #{s | f s = a ∧ c s = b} = N a b} : ℝ) *
      ∏ a, ∏ b, p a b ^ N a b ≤ 1 := by
  refine (card_mul_le_prod_sum (fun s b => p (f s) b) (fun s b => hp _ _) _ _ ?_).trans
    (Finset.prod_le_one (fun s _ => Finset.sum_nonneg fun b _ => hp _ _) fun s _ => hsum _)
  intro c hc
  have hc' := (Finset.mem_filter.1 hc).2
  rw [prod_comp_eq_prod_pow_card (fun s => (f s, c s)) (fun x => p x.1 x.2),
    Fintype.prod_prod_type]
  refine le_of_eq (Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun b _ => ?_)
  rw [← hc' a b]
  congr 2
  ext s
  simp [Prod.ext_iff]

/-- **Coset count**: permutations `σ` with `g ∘ σ = c` number at most `∏_b (#g⁻¹ b)!`. -/
theorem card_perm_comp_eq_le {S κ : Type*} [Fintype S] [DecidableEq S] [Fintype κ] (g c : S → κ) :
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

/-- Upper Stirling bound, uniform including `k = 0`: `k! ≤ e (k+1) (k/e)^k`. -/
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

/-- Lower Stirling bound `(k/e)^k ≤ k!`. -/
theorem lower_le_factorial (k : ℕ) : ((k : ℝ) / Real.exp 1) ^ k ≤ (k.factorial : ℝ) := by
  have h := Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k
  have hf : (0 : ℝ) < k.factorial := by positivity
  rw [div_le_iff₀ hf] at h
  rw [div_pow, div_le_iff₀ (by positivity), ← Real.exp_nat_mul, mul_comm]
  simpa [mul_comm] using h

/-- `x ^ k = exp (k log x)` whenever `x > 0` or `k = 0`. -/
theorem pow_eq_exp_mul_log {x : ℝ} {k : ℕ} (h : k ≠ 0 → 0 < x) :
    x ^ k = Real.exp (k * Real.log x) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [← Real.log_pow, Real.exp_log (pow_pos (h hk.ne') k)]

/-- Product of factorials of a composition `C` of `L > 0`:
`∏_b C_b! ≤ (e (L+1))^{|κ|} L! ∏_b (C_b/L)^{C_b}`. -/
theorem prod_factorial_le {κ : Type*} [Fintype κ] (C : κ → ℕ) {L : ℕ} (hL : 0 < L)
    (hC : ∑ b, C b = L) :
    ∏ b, ((C b).factorial : ℝ) ≤
      (Real.exp 1 * ((L : ℝ) + 1)) ^ Fintype.card κ * (L.factorial : ℝ) *
        ∏ b, ((C b : ℝ) / L) ^ C b := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hCle : ∀ b, C b ≤ L := fun b =>
    hC ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ b)
  have h1 : ∀ b, ((C b).factorial : ℝ) ≤
      Real.exp 1 * ((L : ℝ) + 1) * ((C b : ℝ) / Real.exp 1) ^ C b := by
    intro b
    refine (factorial_le_upper (C b)).trans ?_
    have : (C b : ℝ) ≤ L := by exact_mod_cast hCle b
    gcongr
  have hLe : ((L : ℝ) / Real.exp 1) ^ L = ∏ b, ((L : ℝ) / Real.exp 1) ^ C b := by
    rw [Finset.prod_pow_eq_pow_sum, hC]
  have h2 : ∏ b, ((C b : ℝ) / Real.exp 1) ^ C b =
      (∏ b, ((C b : ℝ) / L) ^ C b) * ((L : ℝ) / Real.exp 1) ^ L := by
    rw [hLe, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun b _ => ?_
    rw [← mul_pow]
    congr 1
    field_simp
  have hW : 0 ≤ ∏ b, ((C b : ℝ) / L) ^ C b := Finset.prod_nonneg fun b _ => by positivity
  calc ∏ b, ((C b).factorial : ℝ)
      ≤ ∏ b, (Real.exp 1 * ((L : ℝ) + 1) * ((C b : ℝ) / Real.exp 1) ^ C b) :=
        Finset.prod_le_prod (fun b _ => by positivity) fun b _ => h1 b
    _ = (Real.exp 1 * ((L : ℝ) + 1)) ^ Fintype.card κ *
          ((∏ b, ((C b : ℝ) / L) ^ C b) * ((L : ℝ) / Real.exp 1) ^ L) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, h2]
    _ ≤ (Real.exp 1 * ((L : ℝ) + 1)) ^ Fintype.card κ *
          ((∏ b, ((C b : ℝ) / L) ^ C b) * (L.factorial : ℝ)) := by
        gcongr
        exact lower_le_factorial L
    _ = _ := by ring

end

end Potts.Hardness.Ports.AsymConc
