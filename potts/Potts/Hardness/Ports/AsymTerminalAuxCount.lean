import Mathlib

/-!
# Layer (ii), §3 helpers: exact type counts

Finite counting used for the concentration of the deficient model (02 §1, formula (1)).

* `card_fun_fiber_mul`: the number of maps `α → β` with the fibre sizes of `f₀` times
  `∏_b (#f₀⁻¹ b)!` is `(#α)!` (the multinomial coefficient).
* `card_jointCount_mul`: relative version: the number of maps `f` whose joint counts with a
  fixed colouring `c` are those of `f₀`, times `∏ N_ib!`, is `∏_i (#c⁻¹ i)!`.
* `card_perm_type_mul`: the number of permutations `σ` of the stubs with joint type
  `N_ij = #{a | cL a = i ∧ cR (σ a) = j}`, times `∏ N_ij!`, is `∏ (#cL⁻¹ i)! ∏ (#cR⁻¹ j)!`
  whenever the margins of `N` are those of `cL` and `cR` (in particular such `σ` exist).

The proofs count fibres of `g ↦ f₀ ∘ g` on (stabilisers in) the permutation group, using
`DomMulAct.stabilizer_card` and `Equiv.ofFiberEquiv`.
-/

open Finset

namespace Potts.Hardness.Ports.AsymTerminal

section TypeCount

variable {α κ β : Type*} [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]
  [Fintype β] [DecidableEq β]

/-- Joint counts `#{a | c a = i ∧ f a = b}`. -/
def jointCount (c : α → κ) (f : α → β) (i : κ) (b : β) : ℕ := #{a | c a = i ∧ f a = b}

omit [DecidableEq α] in
theorem card_filter_perm (π : Equiv.Perm α) (p : α → Prop) [DecidablePred p] :
    #{a | p (π a)} = #{a | p a} :=
  Finset.card_equiv π (fun a => by simp)

omit [DecidableEq α] [Fintype κ] in
/-- If two maps have equal fibre cardinalities, they differ by a permutation. -/
theorem exists_perm_comp_eq (c f : α → κ) (h : ∀ k, #{a | f a = k} = #{a | c a = k}) :
    ∃ π : Equiv.Perm α, c ∘ π = f := by
  have e : ∀ k, {a // f a = k} ≃ {a // c a = k} := fun k =>
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype, h])
  exact ⟨Equiv.ofFiberEquiv e, funext fun a => Equiv.ofFiberEquiv_map e a⟩

/-- The fibre of `g ↦ c ∘ g` over a reachable map has the size of the stabiliser of `c`. -/
theorem card_perm_comp_eq (c f : α → κ) (π₁ : Equiv.Perm α) (h : c ∘ π₁ = f) :
    #{g : Equiv.Perm α | c ∘ g = f} = ∏ k, (#{a | c a = k}).factorial := by
  have hstab := DomMulAct.stabilizer_card c
  rw [Fintype.card_subtype] at hstab
  have e2 : ∀ k, Fintype.card {a // c a = k} = #{a | c a = k} := fun k =>
    Fintype.card_subtype _
  simp_rw [e2] at hstab
  rw [← hstab]
  refine card_nbij' (fun g => g * π₁⁻¹) (fun g => g * π₁) ?_ ?_ ?_ ?_
  · intro g hg
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hg ⊢
    funext a
    have h1 := congr_fun hg (π₁⁻¹ a)
    have h2 := congr_fun h (π₁⁻¹ a)
    simp only [Function.comp, Equiv.Perm.coe_mul, Equiv.Perm.coe_inv,
      Equiv.apply_symm_apply] at h1 h2 ⊢
    rw [h1, ← h2]
  · intro g hg
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hg ⊢
    funext a
    have h1 := congr_fun hg (π₁ a)
    simp only [Function.comp, Equiv.Perm.mul_apply] at h1 ⊢
    rw [h1, ← h]; rfl
  · intro g _; simp
  · intro g _; simp

/-- The multinomial count: maps with the fibre sizes of `f₀`. -/
theorem card_fun_fiber_mul (f₀ : α → β) :
    #{f : α → β | ∀ b, #{a | f a = b} = #{a | f₀ a = b}} * ∏ b, (#{a | f₀ a = b}).factorial =
      (Fintype.card α).factorial := by
  rw [← Fintype.card_perm, ← Finset.card_univ]
  rw [card_eq_sum_card_fiberwise (f := fun g : Equiv.Perm α => f₀ ∘ g)
    (t := univ.filter fun f : α → β => ∀ b, #{a | f a = b} = #{a | f₀ a = b})]
  · rw [sum_const_nat (m := ∏ b, (#{a | f₀ a = b}).factorial)]
    intro f hf
    simp only [mem_filter, mem_univ, true_and] at hf
    obtain ⟨π₁, hπ₁⟩ := exists_perm_comp_eq f₀ f hf
    rw [← card_perm_comp_eq f₀ f π₁ hπ₁]
  · intro g _
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, Function.comp]
    intro b
    exact card_filter_perm g (fun a => f₀ a = b)

omit [DecidableEq α] [Fintype κ] in
theorem sum_jointCount_left (c : α → κ) (f : α → β) (i : κ) :
    ∑ b, jointCount c f i b = #{a | c a = i} := by
  rw [card_eq_sum_card_fiberwise (f := f) (t := univ) (fun _ _ => mem_coe.2 (mem_univ _))]
  refine sum_congr rfl fun b _ => ?_
  unfold jointCount; rw [filter_filter]

omit [DecidableEq α] [Fintype β] in
theorem sum_jointCount_right (c : α → κ) (f : α → β) (b : β) :
    ∑ i, jointCount c f i b = #{a | f a = b} := by
  rw [card_eq_sum_card_fiberwise (f := c) (t := univ) (fun _ _ => mem_coe.2 (mem_univ _))]
  refine sum_congr rfl fun i _ => ?_
  unfold jointCount; rw [filter_filter]
  congr 1; ext a; simp [and_comm]

/-- Relative multinomial count: maps with prescribed joint counts against `c`. -/
theorem card_jointCount_mul (c : α → κ) (f₀ : α → β) :
    #{f : α → β | jointCount c f = jointCount c f₀} *
        ∏ i, ∏ b, (jointCount c f₀ i b).factorial = ∏ i, (#{a | c a = i}).factorial := by
  rw [← card_perm_comp_eq c c 1 rfl]
  rw [card_eq_sum_card_fiberwise (f := fun g : Equiv.Perm α => f₀ ∘ g)
    (t := univ.filter fun f : α → β => jointCount c f = jointCount c f₀)]
  · rw [sum_const_nat (m := ∏ i, ∏ b, (jointCount c f₀ i b).factorial)]
    intro f hf
    simp only [mem_filter, mem_univ, true_and] at hf
    set p : α → κ × β := fun a => (c a, f₀ a) with hp
    have hfib : ∀ k : κ × β, #{a | (c a, f a) = k} = #{a | p a = k} := by
      rintro ⟨i, b⟩
      have := congr_fun (congr_fun hf i) b
      simp only [jointCount] at this
      simp only [hp, Prod.mk.injEq]
      exact this
    obtain ⟨π₁, hπ₁⟩ := exists_perm_comp_eq p (fun a => (c a, f a)) hfib
    have hcard := card_perm_comp_eq p (fun a => (c a, f a)) π₁ hπ₁
    have hprod : ∏ k : κ × β, (#{a | p a = k}).factorial =
        ∏ i, ∏ b, (jointCount c f₀ i b).factorial := by
      rw [Fintype.prod_prod_type]
      refine prod_congr rfl fun i _ => prod_congr rfl fun b _ => ?_
      simp only [hp, Prod.mk.injEq, jointCount]
    rw [← hprod, ← hcard, filter_filter]
    congr 1
    ext g
    simp only [mem_filter, mem_univ, true_and, hp]
    constructor
    · rintro ⟨h1, h2⟩
      funext a
      have e1 := congr_fun h1 a
      have e2 := congr_fun h2 a
      simp only [Function.comp] at e1 e2 ⊢
      rw [e1, e2]
    · intro h1
      refine ⟨funext fun a => ?_, funext fun a => ?_⟩
      · have := congr_fun h1 a
        simp only [Function.comp, Prod.mk.injEq] at this ⊢
        exact this.1
      · have := congr_fun h1 a
        simp only [Function.comp, Prod.mk.injEq] at this ⊢
        exact this.2
  · intro g hg
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hg ⊢
    funext i b
    simp only [jointCount, Function.comp]
    rw [← card_filter_perm g (fun a => c a = i ∧ f₀ a = b)]
    congr 1; ext a
    simp only [mem_filter, mem_univ, true_and]
    rw [show c (g a) = c a from congr_fun hg a]

omit [DecidableEq α] in
/-- Maps with prescribed fibre sizes exist. -/
theorem exists_fun_card_fiber {S : Type*} [Fintype S] (A : β → ℕ)
    (h : ∑ b, A b = Fintype.card S) : ∃ f : S → β, ∀ b, Fintype.card {x // f x = b} = A b := by
  classical
  have hc : Fintype.card S = Fintype.card (Σ b, Fin (A b)) := by
    rw [Fintype.card_sigma]; simp only [Fintype.card_fin]; exact h.symm
  let e := Fintype.equivOfCardEq hc
  refine ⟨fun x => (e x).1, fun b => ?_⟩
  rw [Fintype.card_subtype]
  rw [show #{x : S | (e x).1 = b} = #{y : Σ b, Fin (A b) | y.1 = b} from
    Finset.card_equiv e (fun x => by simp)]
  rw [card_filter, Fintype.sum_sigma, Finset.sum_eq_single b]
  · simp
  · intro b' _ hb'; simp [hb']
  · intro hb; exact absurd (mem_univ b) hb

omit [DecidableEq α] [Fintype κ] in
/-- Maps with prescribed joint counts against `c` exist when the row sums match. -/
theorem exists_fun_jointCount (c : α → κ) (N : κ → β → ℕ)
    (h : ∀ i, ∑ b, N i b = #{a | c a = i}) : ∃ f : α → β, jointCount c f = N := by
  have hg : ∀ i, ∃ g : {a // c a = i} → β, ∀ b, Fintype.card {x // g x = b} = N i b :=
    fun i => exists_fun_card_fiber (N i) (by rw [h i, Fintype.card_subtype])
  choose g hg using hg
  have hcast : ∀ a i (h : c a = i), g (c a) ⟨a, rfl⟩ = g i ⟨a, h⟩ := by
    intro a i h; subst h; rfl
  refine ⟨fun a => g (c a) ⟨a, rfl⟩, ?_⟩
  funext i b
  rw [← hg i b, Fintype.card_subtype, jointCount]
  refine Finset.card_bij' (fun a ha => ⟨a, (mem_filter.1 ha).2.1⟩) (fun x _ => x.1) ?_ ?_ ?_ ?_
  · intro a ha
    simp only [mem_filter, mem_univ, true_and] at ha ⊢
    rw [← hcast a i ha.1]; exact ha.2
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    refine ⟨x.2, ?_⟩
    rw [hcast x.1 i x.2]; exact hx
  · intro a ha; rfl
  · intro x hx; rfl

/-- **Exact count of permutations of a given joint type.** -/
theorem card_perm_type_mul (cL : α → κ) (cR : α → β) (N : κ → β → ℕ)
    (hrow : ∀ i, ∑ b, N i b = #{a | cL a = i}) (hcol : ∀ b, ∑ i, N i b = #{a | cR a = b}) :
    #{σ : Equiv.Perm α | jointCount cL (cR ∘ σ) = N} * ∏ i, ∏ b, (N i b).factorial =
      (∏ i, (#{a | cL a = i}).factorial) * ∏ b, (#{a | cR a = b}).factorial := by
  obtain ⟨f₀, hf₀⟩ := exists_fun_jointCount cL N hrow
  have hS := card_jointCount_mul cL f₀
  rw [hf₀] at hS
  have hfib : #{σ : Equiv.Perm α | jointCount cL (cR ∘ σ) = N} =
      #{f : α → β | jointCount cL f = N} * ∏ b, (#{a | cR a = b}).factorial := by
    rw [card_eq_sum_card_fiberwise (f := fun σ : Equiv.Perm α => cR ∘ σ)
      (t := univ.filter fun f : α → β => jointCount cL f = N)]
    · rw [sum_const_nat (m := ∏ b, (#{a | cR a = b}).factorial)]
      intro f hf
      simp only [mem_filter, mem_univ, true_and] at hf
      have hcnt : ∀ b, #{a | f a = b} = #{a | cR a = b} := fun b => by
        rw [← sum_jointCount_right cL f b, ← hcol b, hf]
      obtain ⟨π₁, hπ₁⟩ := exists_perm_comp_eq cR f hcnt
      rw [← card_perm_comp_eq cR f π₁ hπ₁, filter_filter]
      congr 1; ext σ
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨by rw [h]; exact hf, h⟩
    · intro σ hσ
      simpa using hσ
  rw [hfib, mul_right_comm, hS]

end TypeCount

end Potts.Hardness.Ports.AsymTerminal
