import Potts.Mixing.EdgeEnergy
import Potts.Model.Weight

/-! # The flag model without blanks (`lam = 0`)

With blank probabilities `lam = 0` and palette bound `q` (all lists inside
`range q`, so every blank label is at least `q`), only flag configurations
without enabled blanks have positive prior; their instances are hard
list-coloring problems with the public lists `A`. Consequently the spin
weight is the List Potts weight `pw` (zero on states with a blank), the
averaged generator vanishes off `piFinset A` and only looks at values on
`piFinset A`, and it is linear in the function.
-/

open Finset ColoringFiveQuarters

namespace Potts

namespace EdgeProj

noncomputable section

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem flagList_empty (A : V → Finset ℕ) (p : ℕ) : flagList A p ∅ = A := by
  funext v
  simp [flagList]

theorem blank_ge (p : ℕ) (v : V) : p ≤ blank p v := by
  simp [blank]

theorem piFinset_subset_states (A : V → Finset ℕ) (p : ℕ) :
    Fintype.piFinset A ⊆ states A p :=
  Fintype.piFinset_subset _ _ fun _ => subset_insert _ _

theorem inst_subset_states (A : V → Finset ℕ) (p : ℕ) (F : Finset (Sym2 V) × Finset V) :
    inst A p F ⊆ states A p := by
  intro x hx
  have hx' := (mem_filter.mp hx).1
  simp only [states, Fintype.mem_piFinset] at hx' ⊢
  intro v
  have h := hx' v
  unfold flagList at h
  split_ifs at h
  · exact h
  · exact mem_insert_of_mem h

theorem inst_subset_piFinset (A : V → Finset ℕ) (p : ℕ) {F : Finset (Sym2 V) × Finset V}
    (hF : F.2 = ∅) : inst A p F ⊆ Fintype.piFinset A := by
  intro x hx
  have hx' := (mem_filter.mp hx).1
  rwa [hF, flagList_empty] at hx'

section Linear

variable (H : SimpleGraph V) [DecidableRel H.Adj] (L : V → Finset ℕ) (w : V → ℝ)

theorem hat_add (f g : (V → ℕ) → ℝ) (x : V → ℕ) (a b : ℕ) (S : Finset (Finset V)) :
    hat H L (f + g) x a b S = hat H L f x a b S + hat H L g x a b S := by
  unfold hat
  rw [← add_div, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun T _ => ?_
  simp only [Pi.add_apply]
  ring

theorem hat_smul (c : ℝ) (f : (V → ℕ) → ℝ) (x : V → ℕ) (a b : ℕ) (S : Finset (Finset V)) :
    hat H L (c • f) x a b S = c * hat H L f x a b S := by
  unfold hat
  rw [mul_div_assoc', mul_sum]
  congr 1
  refine sum_congr rfl fun T _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem gen_add (f g : (V → ℕ) → ℝ) (x : V → ℕ) :
    gen H L w (f + g) x = gen H L w f x + gen H L w g x := by
  simp only [gen, pairOp, hat_add, add_div, sum_add_distrib]

theorem gen_smul (c : ℝ) (f : (V → ℕ) → ℝ) (x : V → ℕ) :
    gen H L w (c • f) x = c * gen H L w f x := by
  simp only [gen, pairOp, hat_smul, mul_div_assoc, ← mul_sum]

/-- The generator at a proper coloring only sees values at proper colorings. -/
theorem gen_congr {f g : (V → ℕ) → ℝ} (hfg : ∀ y ∈ Ω H L, f y = g y) {x : V → ℕ}
    (hx : x ∈ Ω H L) : gen H L w f x = gen H L w g x := by
  unfold gen pairOp hat
  refine sum_congr rfl fun p _ => sum_congr rfl fun S _ => ?_
  congr 2
  refine sum_congr rfl fun T hT => ?_
  rw [hfg _ (flip_mem hx (mem_powerset.mp hT))]

end Linear

section Flags

variable (G : SimpleGraph V) [DecidableRel G.Adj] (β : Sym2 V → ℝ) (lam : V → ℝ)
  (A : V → Finset ℕ) (q : ℕ) (w : V → ℝ)

theorem avgGen_add (f g : (V → ℕ) → ℝ) (x : V → ℕ) :
    avgGen G β lam A q w (f + g) x = avgGen G β lam A q w f x + avgGen G β lam A q w g x := by
  simp only [avgGen, ← sum_add_distrib]
  refine sum_congr rfl fun F _ => ?_
  split_ifs
  · rw [gen_add]
    ring
  · ring

theorem avgGen_smul (c : ℝ) (f : (V → ℕ) → ℝ) (x : V → ℕ) :
    avgGen G β lam A q w (c • f) x = c * avgGen G β lam A q w f x := by
  simp only [avgGen, mul_sum]
  refine sum_congr rfl fun F _ => ?_
  split_ifs
  · rw [gen_smul]
    ring
  · ring

/-- Without blanks, flag configurations with an enabled blank have zero prior. -/
theorem prior_zero_of_ne {F : Finset (Sym2 V) × Finset V} (hF : F.2 ≠ ∅) :
    prior G β 0 F = 0 := by
  obtain ⟨v, hv⟩ := nonempty_iff_ne_empty.mpr hF
  unfold prior
  rw [prod_eq_zero (mem_univ v) (by simp [hv]), mul_zero]

theorem avgGen_congr {f g : (V → ℕ) → ℝ} (hfg : ∀ y ∈ Fintype.piFinset A, f y = g y)
    (x : V → ℕ) : avgGen G β 0 A q w f x = avgGen G β 0 A q w g x := by
  unfold avgGen
  refine sum_congr rfl fun F _ => ?_
  by_cases hF : F.2 = ∅
  · split_ifs with hx
    · congr 1
      exact gen_congr _ _ _ (fun y hy => hfg y (inst_subset_piFinset A q hF hy)) hx
    · rfl
  · rw [prior_zero_of_ne G β hF, zero_mul, zero_mul]

theorem avgGen_eq_zero_off {x : V → ℕ} (hx : x ∉ Fintype.piFinset A) (f : (V → ℕ) → ℝ) :
    avgGen G β 0 A q w f x = 0 := by
  unfold avgGen
  refine sum_eq_zero fun F _ => ?_
  by_cases hF : F.2 = ∅
  · rw [if_neg (fun hx' => hx (inst_subset_piFinset A q hF hx')), mul_zero]
  · rw [prior_zero_of_ne G β hF, zero_mul]

/-- Sums against the averaged generator live on `piFinset A`. -/
theorem sum_states_avgGen (φ f : (V → ℕ) → ℝ) :
    ∑ x ∈ states A q, φ x * avgGen G β 0 A q w f x =
      ∑ x ∈ Fintype.piFinset A, φ x * avgGen G β 0 A q w f x := by
  symm
  apply sum_subset (piFinset_subset_states A q)
  intro x _ hx
  rw [avgGen_eq_zero_off G β A q w hx, mul_zero]

theorem pw_nonneg (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e) (x : V → ℕ) : 0 ≤ pw G β A x := by
  unfold pw
  exact mul_nonneg (by split_ifs <;> norm_num)
    (prod_nonneg fun e he => hβ e (mem_filter.mp he).1)

theorem pw_pos (hβ : ∀ e ∈ G.edgeFinset, 0 < β e) {x : V → ℕ}
    (hx : x ∈ Fintype.piFinset A) : 0 < pw G β A x := by
  unfold pw
  rw [if_pos hx, one_mul]
  exact prod_pos fun e he => hβ e (mem_filter.mp he).1

theorem pw_eq_zero {x : V → ℕ} (hx : x ∉ Fintype.piFinset A) : pw G β A x = 0 := by
  unfold pw
  rw [if_neg hx, zero_mul]

/-- Without blanks the spin marginal of the flag model is the List Potts weight. -/
theorem weight_zero_eq_pw (hA : ∀ v, A v ⊆ range q) (x : V → ℕ) :
    weight G β 0 A q x = pw G β A x := by
  rw [weight_eq_potts G β 0 A q hA x]
  unfold potts pw
  by_cases hx : x ∈ Fintype.piFinset A
  · have hs : x ∈ states A q := piFinset_subset_states A q hx
    have hb : blanks q x = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro i _ hi
      have h1 := mem_range.mp (hA i (Fintype.mem_piFinset.mp hx i))
      have h2 := blank_ge q i
      omega
    rw [if_pos hs, if_pos hx, hb, prod_empty]
    ring
  · rw [if_neg hx, zero_mul]
    by_cases hs : x ∈ states A q
    · obtain ⟨i, hi⟩ : ∃ i, x i ∉ A i := by
        simpa [Fintype.mem_piFinset] using hx
      have hxi : x i ∈ fullList A q i := Fintype.mem_piFinset.mp hs i
      have hib : i ∈ blanks q x := by
        simp only [blanks, mem_filter, mem_univ, true_and]
        rcases mem_insert.mp hxi with h | h
        · exact h
        · exact absurd h hi
      rw [prod_eq_zero hib (by simp)]
      ring
    · rw [if_neg hs]
      ring

/-- Averaging a per-instance sum over the prior gives a `pw`-weighted sum. -/
theorem sum_prior_inst (hA : ∀ v, A v ⊆ range q) (h : (V → ℕ) → ℝ) :
    ∑ F ∈ flags G, prior G β 0 F * ∑ x ∈ inst A q F, h x =
      ∑ x ∈ Fintype.piFinset A, pw G β A x * h x := by
  have h1 : ∀ F ∈ flags G, prior G β 0 F * ∑ x ∈ inst A q F, h x =
      ∑ x ∈ states A q, (prior G β 0 F * if x ∈ inst A q F then 1 else 0) * h x := by
    intro F _
    rw [mul_sum, ← sum_subset (inst_subset_states A q F)
      (f := fun x => (prior G β 0 F * if x ∈ inst A q F then 1 else 0) * h x)
      (fun x _ hx => by simp [hx])]
    exact sum_congr rfl fun x hx => by simp [hx]
  rw [sum_congr rfl h1, sum_comm]
  have h2 : ∀ x ∈ states A q, ∑ F ∈ flags G,
      (prior G β 0 F * if x ∈ inst A q F then 1 else 0) * h x = pw G β A x * h x := by
    intro x _
    rw [← sum_mul, ← weight_zero_eq_pw G β A q hA x]
    rfl
  rw [sum_congr rfl h2]
  symm
  apply sum_subset (piFinset_subset_states A q)
  intro x _ hx
  rw [pw_eq_zero G β A hx, zero_mul]

theorem genNormSq_zero_eq (hA : ∀ v, A v ⊆ range q) (f : (V → ℕ) → ℝ) :
    genNormSq G β 0 A q w f =
      ∑ x ∈ Fintype.piFinset A, avgGen G β 0 A q w f x ^ 2 / pw G β A x := by
  unfold genNormSq
  simp_rw [weight_zero_eq_pw G β A q hA]
  symm
  apply sum_subset (piFinset_subset_states A q)
  intro x _ hx
  rw [avgGen_eq_zero_off G β A q w hx]
  simp

end Flags

end

end EdgeProj

end Potts
