import Potts.Hardness.Ports.AsymConcAux1

/-!
# Layer (ii), §2: the stub counts of the configuration model

Deterministic facts about the joint stub counts `N_ab = #{s | X(s) = a, Y(σ s) = b}` of a
configuration `σ : Cfg n Δ` and two vertex colourings `X, Y` (the numerator of
`edgeTable`), used by the core type bound `typeSum_le` (`AsymConcAux3.lean`):

* `prod_weight_eq`: the product weight is `∏_a ∏_b T_ab^{N_ab}`;
* `row_sum_stubCount`, `col_sum_stubCount`: row sums are `Δ · #X⁻¹(a)` and column sums
  are `Δ · #Y⁻¹(b)` (the latter because `σ` is a bijection);
* `card_perm_stubCount_le`: the configurations with joint counts `N` number at most
  `#{c | joint counts of (X, c) are N} · ∏_b (Δ #Y⁻¹(b))!` (coset count).
-/

open Finset
open scoped Classical

namespace Potts.Hardness.Ports.AsymConc

noncomputable section

variable {ι : Type*} [Fintype ι] {n Δ : ℕ}

/-- Joint stub counts: the numerator of `edgeTable`. -/
def stubCount (σ : Cfg n Δ) (X Y : Fin n → ι) : ι → ι → ℕ :=
  fun a b => #{s | X s.1 = a ∧ Y (σ s).1 = b}

theorem edgeTable_eq_stubCount (σ : Cfg n Δ) (X Y : Fin n → ι) :
    edgeTable σ X Y = fun a b => (stubCount σ X Y a b : ℝ) / ((n : ℝ) * Δ) := rfl

/-- The product weight in terms of the joint counts. -/
theorem prod_weight_eq (T : ι → ι → ℝ) (σ : Cfg n Δ) (X Y : Fin n → ι) :
    ∏ s, T (X s.1) (Y (σ s).1) = ∏ a, ∏ b, T a b ^ stubCount σ X Y a b := by
  rw [prod_comp_eq_prod_pow_card (fun s => (X s.1, Y (σ s).1)) (fun x => T x.1 x.2),
    Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun b _ => ?_
  unfold stubCount
  congr 2
  ext s
  simp [Prod.ext_iff]

omit [Fintype ι] in
theorem stubCount_le (σ : Cfg n Δ) (X Y : Fin n → ι) (a b : ι) :
    stubCount σ X Y a b ≤ n * Δ := by
  unfold stubCount
  refine (Finset.card_le_univ _).trans_eq ?_
  simp

omit [Fintype ι] in
/-- A vertex fibre of size `k` carries `Δ k` stubs. -/
theorem card_stub_fiber (Z : Fin n → ι) (a : ι) :
    #{s : Fin n × Fin Δ | Z s.1 = a} = Δ * #{v | Z v = a} := by
  have : (univ.filter fun s : Fin n × Fin Δ => Z s.1 = a) =
      (univ.filter fun v => Z v = a) ×ˢ (univ : Finset (Fin Δ)) := by
    ext s; simp
  rw [this, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]

theorem sum_card_fiber {α : Type*} [Fintype α] (Z : α → ι) :
    ∑ a, #{v | Z v = a} = Fintype.card α := by
  rw [← Finset.card_univ]
  exact (Finset.card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := Z)
    (fun _ _ => mem_univ _)).symm

theorem row_sum_stubCount (σ : Cfg n Δ) (X Y : Fin n → ι) (a : ι) :
    ∑ b, stubCount σ X Y a b = Δ * #{v | X v = a} := by
  rw [← card_stub_fiber X a,
    Finset.card_eq_sum_card_fiberwise (f := fun s => Y (σ s).1) (t := univ)
      (fun _ _ => mem_univ _)]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold stubCount
  rw [Finset.filter_filter]

theorem col_sum_stubCount (σ : Cfg n Δ) (X Y : Fin n → ι) (b : ι) :
    ∑ a, stubCount σ X Y a b = Δ * #{w | Y w = b} := by
  rw [← card_stub_fiber Y b]
  have h1 : ∑ a, stubCount σ X Y a b = #{s : Fin n × Fin Δ | Y (σ s).1 = b} := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun s => X s.1) (t := univ)
      (fun _ _ => mem_univ _)]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold stubCount
    rw [Finset.filter_filter]
    congr 1
    ext s
    simp [and_comm]
  rw [h1, Finset.card_filter, Finset.card_filter]
  exact Equiv.sum_comp σ (fun t => if Y t.1 = b then 1 else 0)

theorem sum_stubCount (σ : Cfg n Δ) (X Y : Fin n → ι) :
    ∑ a, ∑ b, stubCount σ X Y a b = n * Δ := by
  simp_rw [row_sum_stubCount, ← Finset.mul_sum, sum_card_fiber, Fintype.card_fin, mul_comm]

/-- **Configurations of a given joint type** (coset count): at most the number of right
colourings of the stubs with the right joint counts, times `∏_b (Δ #Y⁻¹(b))!`. -/
theorem card_perm_stubCount_le (X Y : Fin n → ι) (N : ι → ι → ℕ) :
    #{σ : Cfg n Δ | stubCount σ X Y = N} ≤
      #{c : Fin n × Fin Δ → ι | ∀ a b, #{s | X s.1 = a ∧ c s = b} = N a b} *
        ∏ b, (Δ * #{w | Y w = b}).factorial := by
  set g : Fin n × Fin Δ → ι := fun t => Y t.1 with hg
  set A := (univ : Finset (Cfg n Δ)).filter fun σ => stubCount σ X Y = N with hA
  have hfib : ∀ c ∈ A.image (fun σ : Cfg n Δ => g ∘ σ),
      #(A.filter fun σ : Cfg n Δ => g ∘ ⇑σ = c) ≤ ∏ b, (Δ * #{w | Y w = b}).factorial := by
    intro c _
    refine (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ A))).trans ?_
    refine (card_perm_comp_eq_le g c).trans_eq (Finset.prod_congr rfl fun b _ => ?_)
    rw [Fintype.card_subtype, ← card_stub_fiber Y b]
  have himg : #(A.image (fun σ : Cfg n Δ => g ∘ σ)) ≤
      #{c : Fin n × Fin Δ → ι | ∀ a b, #{s | X s.1 = a ∧ c s = b} = N a b} := by
    refine Finset.card_le_card (Finset.image_subset_iff.2 fun σ hσ => ?_)
    have h := (Finset.mem_filter.1 hσ).2
    refine Finset.mem_filter.2 ⟨mem_univ _, fun a b => ?_⟩
    exact congrFun (congrFun h a) b
  calc #A ≤ (∏ b, (Δ * #{w | Y w = b}).factorial) * #(A.image (fun σ : Cfg n Δ => g ∘ σ)) :=
        Finset.card_le_mul_card_image A _ hfib
    _ ≤ (∏ b, (Δ * #{w | Y w = b}).factorial) *
          #{c : Fin n × Fin Δ → ι | ∀ a b, #{s | X s.1 = a ∧ c s = b} = N a b} :=
        Nat.mul_le_mul_left _ himg
    _ = _ := mul_comm _ _

end

end Potts.Hardness.Ports.AsymConc
