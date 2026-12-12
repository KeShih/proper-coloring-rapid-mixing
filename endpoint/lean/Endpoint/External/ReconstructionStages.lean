import Mathlib

/-! # Summing over discovered blocks, and `route:visits`

Replaying the successful stages, the records of new blocks at a stage cost at
most `H^{d}/d! ≤ e^{H}` (`stage_cost`, the expansion of the power counts each
set of distinct indices in every order). Multiplying the outgoing weights of
each stage by `e^{-H}` makes them sum to at most one; along every admitted
reconstruction the stage sums `H` add up to at most `B`, so backward induction
bounds the total by `e^{B}` (`treeSum_le`). With the record bound
`route:record` at the leaves this is `route:visits` (`route_visits`).
-/

open Finset

namespace Endpoint.External.Reconstruction

/-- `d! e_d ≤ (∑ f)^d`: the multinomial expansion of the power contains, for
each `d`-subset `t`, the term of the indicator exponent of `t`, with coefficient
`d!`; all other terms are nonnegative. -/
private theorem esymm_mul_factorial_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (d : ℕ) :
    (d.factorial : ℝ) * ∑ t ∈ s.powersetCard d, ∏ i ∈ t, f i ≤ (∑ i ∈ s, f i) ^ d := by
  classical
  set ind : Finset ι → ι → ℕ := fun t i => if i ∈ t then 1 else 0 with hind
  have hsum : ∀ t ∈ s.powersetCard d, ∑ i ∈ s, ind t i = d := by
    intro t ht
    rw [mem_powersetCard] at ht
    simp only [hind]
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr ht.1]
    simp [ht.2]
  have hmult : ∀ t ∈ s.powersetCard d, Nat.multinomial s (ind t) = d.factorial := by
    intro t ht
    have h1 := Nat.multinomial_spec s (ind t)
    have h2 : ∏ i ∈ s, (ind t i).factorial = 1 := by
      apply Finset.prod_eq_one
      intro i _
      simp only [hind]
      split_ifs <;> rfl
    rw [h2, one_mul, hsum t ht] at h1
    exact h1
  have hprod : ∀ t ∈ s.powersetCard d, ∏ i ∈ s, f i ^ ind t i = ∏ i ∈ t, f i := by
    intro t ht
    rw [mem_powersetCard] at ht
    have : ∀ i ∈ s, f i ^ ind t i = if i ∈ t then f i else 1 := by
      intro i _
      simp only [hind]
      split_ifs <;> simp
    rw [Finset.prod_congr rfl this, Finset.prod_ite_mem, Finset.inter_eq_right.mpr ht.1]
  have hinj : Set.InjOn ind (s.powersetCard d : Set (Finset ι)) := by
    intro t _ t' _ h
    ext i
    have := congrFun h i
    simp only [hind] at this
    split_ifs at this <;> simp_all
  rw [Finset.sum_pow_eq_sum_piAntidiag, Finset.mul_sum]
  calc ∑ t ∈ s.powersetCard d, (d.factorial : ℝ) * ∏ i ∈ t, f i
      = ∑ t ∈ s.powersetCard d, (Nat.multinomial s (ind t) : ℝ) * ∏ i ∈ s, f i ^ ind t i := by
        apply Finset.sum_congr rfl
        intro t ht
        rw [hmult t ht, hprod t ht]
    _ = ∑ k ∈ (s.powersetCard d).image ind, (Nat.multinomial s k : ℝ) * ∏ i ∈ s, f i ^ k i := by
        rw [Finset.sum_image hinj]
    _ ≤ ∑ k ∈ piAntidiag s d, (Nat.multinomial s k : ℝ) * ∏ i ∈ s, f i ^ k i := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro k hk
          rw [Finset.mem_image] at hk
          obtain ⟨t, ht, rfl⟩ := hk
          rw [mem_piAntidiag]
          refine ⟨hsum t ht, ?_⟩
          intro i hi
          have ht' := (mem_powersetCard.mp ht).1
          simp only [hind] at hi
          split_ifs at hi with h
          · exact ht' h
          · exact absurd rfl hi
        · intro k _ _
          apply mul_nonneg (Nat.cast_nonneg _)
          apply Finset.prod_nonneg
          intro i hi
          exact pow_nonneg (hf i hi) _

/-- The elementary symmetric sum is at most the power over the factorial. -/
theorem esymm_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (d : ℕ) :
    ∑ t ∈ s.powersetCard d, ∏ i ∈ t, f i ≤ (∑ i ∈ s, f i) ^ d / d.factorial := by
  rw [le_div_iff₀ (by exact_mod_cast d.factorial_pos), mul_comm]
  exact esymm_mul_factorial_le s f hf d

theorem pow_div_factorial_le {H : ℝ} (hH : 0 ≤ H) (d : ℕ) : H ^ d / d.factorial ≤ Real.exp H := by
  exact Real.pow_div_factorial_le_exp H hH d

/-- The cost of one stage: `d` new blocks with record weights summing to at most `H`. -/
theorem stage_cost {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) {H : ℝ} (hH : ∑ i ∈ s, f i ≤ H) (d : ℕ) :
    ∑ t ∈ s.powersetCard d, ∏ i ∈ t, f i ≤ Real.exp H := by
  have h0 : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg hf
  calc ∑ t ∈ s.powersetCard d, ∏ i ∈ t, f i ≤ (∑ i ∈ s, f i) ^ d / d.factorial :=
        esymm_le s f hf d
    _ ≤ H ^ d / d.factorial := by
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        exact pow_le_pow_left₀ h0 hH d
    _ ≤ Real.exp H := pow_div_factorial_le (h0.trans hH) d

variable {N : Type*}

/-- Total weight of the reconstructions of depth `d` below a node, with leaf values `g`. -/
noncomputable def treeSum (children : N → Finset N) (w g : N → ℝ) : ℕ → N → ℝ
  | 0, n => g n
  | d + 1, n => ∑ c ∈ children n, w c * treeSum children w g d c

/-- Backward induction over the stages. -/
theorem treeSum_le (children : N → Finset N) (w g H Φ : N → ℝ) {B K : ℝ} (hK : 0 ≤ K)
    (hw : ∀ n, ∀ c ∈ children n, 0 ≤ w c) (hg : ∀ n, g n ≤ K)
    (hout : ∀ n, ∑ c ∈ children n, w c ≤ Real.exp (H n))
    (hΦ : ∀ n, ∀ c ∈ children n, Φ n + H n ≤ Φ c) (hB : ∀ n, Φ n ≤ B) (d : ℕ) (n : N) :
    treeSum children w g d n ≤ K * Real.exp (B - Φ n) := by
  induction d generalizing n with
  | zero =>
    show g n ≤ K * Real.exp (B - Φ n)
    have h1 : 1 ≤ Real.exp (B - Φ n) := Real.one_le_exp (by linarith [hB n])
    nlinarith [hg n]
  | succ d ih =>
    show ∑ c ∈ children n, w c * treeSum children w g d c ≤ K * Real.exp (B - Φ n)
    calc ∑ c ∈ children n, w c * treeSum children w g d c
        ≤ ∑ c ∈ children n, w c * (K * Real.exp (B - Φ n - H n)) := by
          apply Finset.sum_le_sum
          intro c hc
          apply mul_le_mul_of_nonneg_left _ (hw n c hc)
          refine (ih c).trans ?_
          apply mul_le_mul_of_nonneg_left _ hK
          apply Real.exp_le_exp.mpr
          linarith [hΦ n c hc]
      _ = (∑ c ∈ children n, w c) * (K * Real.exp (B - Φ n - H n)) := by
          rw [Finset.sum_mul]
      _ ≤ Real.exp (H n) * (K * Real.exp (B - Φ n - H n)) := by
          apply mul_le_mul_of_nonneg_right (hout n)
          exact mul_nonneg hK (Real.exp_pos _).le
      _ = K * Real.exp (B - Φ n) := by
          rw [mul_left_comm, ← Real.exp_add]
          congr 2
          ring

/-- Equation `route:visits`: if the mass of the visits recorded at each leaf is
at most `μ(y) e^{C L}` times its normalised record weight (`route:record`), and
the stage sums along every admitted reconstruction are at most `B`, then the
total visit mass is at most `μ(y) e^{C L} e^{B - Φ(root)}`. -/
theorem route_visits (children : N → Finset N) (w mass H Φ : N → ℝ) {B μy K : ℝ}
    (hμ : 0 ≤ μy) (hK : 0 ≤ K) (hw : ∀ n, ∀ c ∈ children n, 0 ≤ w c)
    (hmass : ∀ n, mass n ≤ μy * K)
    (hout : ∀ n, ∑ c ∈ children n, w c ≤ Real.exp (H n))
    (hΦ : ∀ n, ∀ c ∈ children n, Φ n + H n ≤ Φ c) (hB : ∀ n, Φ n ≤ B) (d : ℕ) (root : N) :
    treeSum children w mass d root ≤ μy * K * Real.exp (B - Φ root) := by
  exact treeSum_le children w mass H Φ (mul_nonneg hμ hK) hw hmass hout hΦ hB d root

end Endpoint.External.Reconstruction
