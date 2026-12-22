import Potts.WSK.Cube

/-! # The WSK kernel is reversible and positive semidefinite

`wskKernel G q = (1 / C(q,2)) Σ_{a<b<q} pairKernel G a b` is the average of the
`C(q,2)` pair kernels. Each pair kernel is symmetric, stochastic on proper
`q`-colorings and acts by the cube average, which is an orthogonal projection
for the uniform law (`Potts.WSK.sum_mul_pairAvg`). Hence the WSK kernel is a
uniform-reversible Markov kernel with nonnegative spectrum
(`IsRevPSDChain`), without any added laziness, and its Dirichlet form is the
average of the pair Dirichlet forms (`wsk_dirichlet`).
-/

open Finset ColoringFiveQuarters

set_option linter.unusedSectionVars false

namespace Potts.WSK

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {x : V → ℕ} {q : ℕ}

/-! ### Unordered pairs of colors -/

theorem mem_wskPairs {p : ℕ × ℕ} : p ∈ wskPairs q ↔ p.1 < q ∧ p.2 < q ∧ p.1 < p.2 := by
  simp [wskPairs, and_assoc]

theorem wskPairs_succ (q : ℕ) :
    wskPairs (q + 1) = wskPairs q ∪ (range q).image (fun a => (a, q)) := by
  ext ⟨a, b⟩
  simp only [mem_union, mem_image, mem_wskPairs, mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨ha, hb, hab⟩
    by_cases hbq : b = q
    · exact Or.inr ⟨a, by omega, rfl, hbq.symm⟩
    · exact Or.inl ⟨by omega, by omega, hab⟩
  · rintro (⟨ha, hb, hab⟩ | ⟨c, hc, h1, h2⟩)
    · exact ⟨by omega, by omega, hab⟩
    · subst h1 h2
      exact ⟨by omega, by omega, hc⟩

theorem card_wskPairs (q : ℕ) : (wskPairs q).card = q.choose 2 := by
  induction q with
  | zero => rfl
  | succ q ih =>
    have hdisj : Disjoint (wskPairs q) ((range q).image (fun a => (a, q))) := by
      rw [disjoint_left]
      intro p hp hp'
      obtain ⟨c, -, rfl⟩ := mem_image.mp hp'
      have := (mem_wskPairs.mp hp).2.1
      exact lt_irrefl q this
    rw [wskPairs_succ, card_union_of_disjoint hdisj, ih,
      card_image_of_injective _ (fun c d h => (Prod.mk.inj h).1), card_range,
      Nat.choose_succ_succ', Nat.choose_one_right, add_comm]

theorem choose_two_pos (hq : 2 ≤ q) : (0 : ℝ) < (q.choose 2 : ℝ) := by
  exact_mod_cast Nat.choose_pos hq

theorem pair_ne_lt {p : ℕ × ℕ} (hp : p ∈ wskPairs q) : p.1 ≠ p.2 ∧ p.1 < q ∧ p.2 < q := by
  obtain ⟨h1, h2, h3⟩ := mem_wskPairs.mp hp
  exact ⟨h3.ne, h1, h2⟩

/-! ### Action, reversibility and positivity -/

/-- The WSK kernel acts by the average of the `C(q,2)` cube averages. -/
theorem markovApply_wskKernel (hx : x ∈ Ω G (unifList q)) (f : (V → ℕ) → ℝ) :
    markovApply (Ω G (unifList q)) (wskKernel G q) f x =
      (∑ p ∈ wskPairs q, pairAvg G p.1 p.2 f x) / (q.choose 2 : ℝ) := by
  unfold markovApply wskKernel
  simp_rw [div_mul_eq_mul_div, sum_mul]
  rw [← sum_div, sum_comm]
  congr 1
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨hab, ha, hb⟩ := pair_ne_lt hp
  exact markovApply_pairKernel hx hab ha hb f

theorem sum_mul_markovApply_wsk (f g : (V → ℕ) → ℝ) :
    ∑ x ∈ Ω G (unifList q), g x * markovApply (Ω G (unifList q)) (wskKernel G q) f x =
      (∑ p ∈ wskPairs q, ∑ x ∈ Ω G (unifList q), g x * pairAvg G p.1 p.2 f x) /
        (q.choose 2 : ℝ) := by
  calc ∑ x ∈ Ω G (unifList q), g x * markovApply (Ω G (unifList q)) (wskKernel G q) f x
      = ∑ x ∈ Ω G (unifList q),
          (∑ p ∈ wskPairs q, g x * pairAvg G p.1 p.2 f x) / (q.choose 2 : ℝ) :=
        sum_congr rfl fun x hx => by
          rw [markovApply_wskKernel hx, mul_div_assoc', mul_sum]
    _ = _ := by rw [← sum_div, sum_comm]

/-- **The WSK kernel is a uniform-reversible chain with nonnegative spectrum**
on proper `q`-colorings, for every `q ≥ 2` (no laziness is added). -/
theorem wsk_isRevPSD (hq : 2 ≤ q) : IsRevPSDChain (Ω G (unifList q)) (wskKernel G q) where
  nonneg x _ y _ :=
    div_nonneg (sum_nonneg fun p _ => pairKernel_nonneg x y) (Nat.cast_nonneg _)
  row_sum x hx := by
    have h := markovApply_wskKernel (G := G) hx (fun _ => 1)
    unfold markovApply at h
    simp only [mul_one] at h
    rw [h, sum_congr rfl fun p _ => pairAvg_const 1 x, sum_const, card_wskPairs,
      nsmul_eq_mul, mul_one, div_self (choose_two_pos hq).ne']
  symm x _ y _ := by
    unfold wskKernel
    congr 1
    exact sum_congr rfl fun p _ => pairKernel_symm x y
  psd f := by
    unfold finInner finE
    refine div_nonneg ?_ (Nat.cast_nonneg _)
    rw [sum_mul_markovApply_wsk]
    refine div_nonneg (sum_nonneg fun p hp => ?_) (Nat.cast_nonneg _)
    obtain ⟨-, ha, hb⟩ := pair_ne_lt hp
    rw [sum_mul_pairAvg ha hb]
    exact sum_nonneg fun x _ => mul_self_nonneg _

/-- The Dirichlet form of the WSK kernel is the average of the pair Dirichlet
forms: `C(q,2) Σ_x f (f - P f) = Σ_{a<b<q} Σ_x f (f - A_{ab} f)`. -/
theorem wsk_dirichlet (hq : 2 ≤ q) (f : (V → ℕ) → ℝ) :
    (q.choose 2 : ℝ) *
        ∑ x ∈ Ω G (unifList q), f x * (f x - markovApply (Ω G (unifList q)) (wskKernel G q) f x) =
      ∑ p ∈ wskPairs q, ∑ x ∈ Ω G (unifList q), f x * (f x - pairAvg G p.1 p.2 f x) := by
  have hC := (choose_two_pos hq).ne'
  have h1 := sum_mul_markovApply_wsk (G := G) (q := q) f f
  simp only [mul_sub, sum_sub_distrib]
  rw [h1, mul_div_cancel₀ _ hC, sum_const, card_wskPairs, nsmul_eq_mul]

end

end Potts.WSK
