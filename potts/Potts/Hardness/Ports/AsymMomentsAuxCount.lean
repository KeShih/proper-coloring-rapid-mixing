import Potts.Hardness.Ports.AsymDefs

/-!
# Exact type counts for the configuration model (helpers for `AsymMoments`)

All counts are exact identities in `ℕ`, proved with `DomMulAct.stabilizer_card` (the
stabilizer of a colouring `g : S → κ` in `Perm S` has order `∏_b (#g⁻¹ b)!`) and with the
existence of a permutation transporting one colouring to another with the same fibre sizes
(`Equiv.ofFiberEquiv`).

* `card_perm_comp_eq`: `#{σ | g ∘ ⇑σ = c} = ∏_b (#g⁻¹ b)!` when `g, c` have the same fibres;
* `card_type_eq`: `#{x : S → ι of type A} · ∏ A_i! = |S|!`;
* `card_joint_mul`: colourings `c` with prescribed joint counts against `f` number
  `∏_a (#f⁻¹ a)! / ∏_{ab} N_ab!`;
* `card_cfg_table_eq`: permutations `σ` with joint counts `N` of `(f, g ∘ ⇑σ)` number
  `∏_a (#f⁻¹ a)! ∏_b (#g⁻¹ b)! / ∏_{ab} N_ab!` (formula (3) of 01 before Stirling).
-/

open Finset
open scoped Classical

namespace Potts.Hardness.Ports.AsymMoments

noncomputable section

set_option linter.unusedSectionVars false

variable {S ι κ : Type*} [Fintype S] [Fintype ι] [Fintype κ]
  [DecidableEq S] [DecidableEq ι] [DecidableEq κ]

/-- Joint counts `N_ab = #{s | f s = a ∧ c s = b}` of two colourings. -/
def jc (f : S → ι) (c : S → κ) (a : ι) (b : κ) : ℕ := #{s | f s = a ∧ c s = b}

theorem card_comp_perm (ρ : Equiv.Perm S) (p : S → Prop) :
    #{s | p (ρ s)} = #{s | p s} :=
  Finset.card_equiv ρ fun s => by simp

theorem jc_comp_perm (f : S → ι) (c : S → κ) (ρ : Equiv.Perm S) :
    jc (f ∘ ρ) (c ∘ ρ) = jc f c := by
  funext a b
  unfold jc
  exact Finset.card_equiv ρ fun s => by simp

theorem sum_jc_right (f : S → ι) (c : S → κ) (a : ι) :
    ∑ b, jc f c a b = #{s | f s = a} := by
  rw [Finset.card_eq_sum_card_fiberwise (f := c) (t := univ) (fun _ _ => mem_univ _)]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold jc
  rw [Finset.filter_filter]

theorem sum_jc_left (f : S → ι) (c : S → κ) (b : κ) :
    ∑ a, jc f c a b = #{s | c s = b} := by
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := univ) (fun _ _ => mem_univ _)]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold jc
  rw [Finset.filter_filter]
  congr 1
  ext s
  simp [and_comm]

/-- A permutation transports a colouring to any colouring with the same fibre sizes. -/
theorem exists_perm_comp_eq (g c : S → κ) (h : ∀ b, #{s | g s = b} = #{s | c s = b}) :
    ∃ σ : Equiv.Perm S, g ∘ ⇑σ = c := by
  have e : ∀ b, {s // c s = b} ≃ {s // g s = b} := fun b =>
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype, h])
  exact ⟨Equiv.ofFiberEquiv e, funext fun s => Equiv.ofFiberEquiv_map e s⟩

/-- The order of the stabilizer of a colouring. -/
theorem card_stab (g : S → κ) :
    #{σ : Equiv.Perm S | g ∘ ⇑σ = g} = ∏ b, (#{s | g s = b}).factorial := by
  have h := DomMulAct.stabilizer_card g
  rw [Fintype.card_subtype] at h
  rw [h]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [Fintype.card_subtype]

/-- **Exact coset count**: `#{σ | g ∘ ⇑σ = c} = ∏_b (#g⁻¹ b)!` when the fibres agree. -/
theorem card_perm_comp_eq (g c : S → κ) (h : ∀ b, #{s | g s = b} = #{s | c s = b}) :
    #{σ : Equiv.Perm S | g ∘ ⇑σ = c} = ∏ b, (#{s | g s = b}).factorial := by
  obtain ⟨σ₀, hσ₀⟩ := exists_perm_comp_eq g c h
  rw [← card_stab g]
  refine Finset.card_nbij' (fun σ => σ * σ₀⁻¹) (fun τ => τ * σ₀) ?_ ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hσ ⊢
    funext s
    have h1 := congrFun hσ (σ₀⁻¹ s)
    have h2 := congrFun hσ₀ (σ₀⁻¹ s)
    simp only [Function.comp_apply] at h1 h2
    simp only [Function.comp_apply, Equiv.Perm.mul_apply]
    rw [h1, ← h2]
    simp
  · intro τ hτ
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hτ ⊢
    funext s
    have h1 := congrFun hτ (σ₀ s)
    simp only [Function.comp_apply] at h1
    simp only [Function.comp_apply, Equiv.Perm.mul_apply]
    rw [h1, ← hσ₀, Function.comp_apply]
  · intro σ _
    simp
  · intro τ _
    simp

/-- Fibre sizes of a colouring are invariant under precomposition with a permutation. -/
theorem card_fiber_comp_perm (x : S → ι) (ρ : Equiv.Perm S) (i : ι) :
    #{s | (x ∘ ρ) s = i} = #{s | x s = i} :=
  Finset.card_equiv ρ fun s => by simp

/-- **Type classes**: `#{x of type A} · ∏ A_i! = |S|!`, relative to a reference `x₀`. -/
theorem card_type_mul (x₀ : S → ι) :
    #{x : S → ι | ∀ i, #{s | x s = i} = #{s | x₀ s = i}} *
      ∏ i, (#{s | x₀ s = i}).factorial = (Fintype.card S).factorial := by
  set T := (univ : Finset (S → ι)).filter (fun x => ∀ i, #{s | x s = i} = #{s | x₀ s = i})
  have hall : #(univ : Finset (Equiv.Perm S)) = (Fintype.card S).factorial := by
    rw [Finset.card_univ, Fintype.card_perm]
  rw [← hall, Finset.card_eq_sum_card_fiberwise (f := fun ρ : Equiv.Perm S => x₀ ∘ ρ) (t := T)]
  · rw [Finset.sum_const_nat (m := ∏ i, (#{s | x₀ s = i}).factorial)]
    intro x hx
    have hx' := (Finset.mem_filter.1 hx).2
    exact card_perm_comp_eq x₀ x fun i => (hx' i).symm
  · intro ρ _
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, T]
    intro i
    exact card_fiber_comp_perm x₀ ρ i

/-- Colourings with prescribed fibre sizes exist when the sizes add up. -/
theorem exists_fiber_card (k : κ → ℕ) (h : ∑ b, k b = Fintype.card S) :
    ∃ c : S → κ, ∀ b, #{s | c s = b} = k b := by
  have hcard : Fintype.card S = Fintype.card (Σ b, Fin (k b)) := by
    rw [Fintype.card_sigma]; simp [h]
  let e : S ≃ Σ b, Fin (k b) := Fintype.equivOfCardEq hcard
  refine ⟨fun s => (e s).1, fun b => ?_⟩
  have h1 : #{s | (e s).1 = b} = #{t : Σ b, Fin (k b) | t.1 = b} :=
    Finset.card_equiv e fun s => by simp
  rw [h1, Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_sigma]
  rw [Finset.sum_eq_single b]
  · simp
  · intro b' _ hb'
    simp [hb']
  · intro hb; exact absurd (mem_univ b) hb

theorem card_type_eq (A : ι → ℕ) (hA : ∑ i, A i = Fintype.card S) :
    #{x : S → ι | ∀ i, #{s | x s = i} = A i} * ∏ i, (A i).factorial =
      (Fintype.card S).factorial := by
  obtain ⟨x₀, hx₀⟩ := exists_fiber_card (S := S) A hA
  have := card_type_mul x₀
  simp only [hx₀] at this
  exact this

theorem card_type_le (A : ι → ℕ) :
    #{x : S → ι | ∀ i, #{s | x s = i} = A i} * ∏ i, (A i).factorial ≤
      (Fintype.card S).factorial := by
  rcases ((univ : Finset (S → ι)).filter
      (fun x => ∀ i, #{s | x s = i} = A i)).eq_empty_or_nonempty with he | ⟨x₀, hx₀⟩
  · rw [he]; simp
  · have hx₀' := (Finset.mem_filter.1 hx₀).2
    have := card_type_mul x₀
    simp only [hx₀'] at this
    exact this.le

/-- **Joint counts against a fixed colouring**, relative to a reference `c₀`. -/
theorem card_joint_mul (f : S → ι) (c₀ : S → κ) :
    #{c : S → κ | jc f c = jc f c₀} * ∏ a, ∏ b, (jc f c₀ a b).factorial =
      ∏ a, (#{s | f s = a}).factorial := by
  set T := (univ : Finset (S → κ)).filter (fun c => jc f c = jc f c₀)
  rw [← card_stab f, Finset.card_eq_sum_card_fiberwise
    (f := fun ρ : Equiv.Perm S => c₀ ∘ ρ) (t := T)]
  · rw [Finset.sum_const_nat (m := ∏ a, ∏ b, (jc f c₀ a b).factorial)]
    intro c hc
    have hc' : jc f c = jc f c₀ := (Finset.mem_filter.1 hc).2
    have hfib : ((univ : Finset (Equiv.Perm S)).filter fun ρ : Equiv.Perm S => f ∘ ⇑ρ = f).filter
        (fun ρ : Equiv.Perm S => c₀ ∘ ⇑ρ = c) = (univ : Finset (Equiv.Perm S)).filter
          (fun ρ : Equiv.Perm S => (fun s => (f s, c₀ s)) ∘ ⇑ρ = (fun s => (f s, c s))) := by
      rw [Finset.filter_filter]
      refine Finset.filter_congr fun ρ _ => ?_
      simp only [funext_iff, Function.comp_apply, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2⟩ s; exact ⟨h1 s, h2 s⟩
      · intro h; exact ⟨fun s => (h s).1, fun s => (h s).2⟩
    rw [hfib]
    have key := card_perm_comp_eq (fun s => (f s, c₀ s)) (fun s => (f s, c s)) ?_
    · refine (Finset.card_equiv (Equiv.refl _) fun _ => by simp).trans (key.trans ?_)
      rw [Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun b _ => ?_
      congr 1
      unfold jc
      exact Finset.card_equiv (Equiv.refl _) fun s => by simp [Prod.ext_iff]
    · intro p
      have e1 : #{s | (f s, c₀ s) = p} = jc f c₀ p.1 p.2 := by
        unfold jc; exact Finset.card_equiv (Equiv.refl _) fun s => by simp [Prod.ext_iff]
      have e2 : #{s | (f s, c s) = p} = jc f c p.1 p.2 := by
        unfold jc; exact Finset.card_equiv (Equiv.refl _) fun s => by simp [Prod.ext_iff]
      refine (Finset.card_equiv (Equiv.refl _) fun _ => by simp).trans
        (e1.trans ?_)
      rw [← hc', ← e2]
  · intro ρ hρ
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, T] at hρ ⊢
    have := jc_comp_perm f c₀ ρ
    rw [hρ] at this
    exact this

/-- **Configurations with a prescribed table**, relative to a reference `σ₀`. -/
theorem card_cfg_table_mul (f : S → ι) (g : S → κ) (σ₀ : Equiv.Perm S) :
    #{σ : Equiv.Perm S | jc f (g ∘ ⇑σ) = jc f (g ∘ ⇑σ₀)} *
        ∏ a, ∏ b, (jc f (g ∘ ⇑σ₀) a b).factorial =
      (∏ a, (#{s | f s = a}).factorial) * ∏ b, (#{s | g s = b}).factorial := by
  set T := (univ : Finset (S → κ)).filter (fun c => jc f c = jc f (g ∘ ⇑σ₀))
  have hcnt : #{σ : Equiv.Perm S | jc f (g ∘ ⇑σ) = jc f (g ∘ ⇑σ₀)} =
      #T * ∏ b, (#{s | g s = b}).factorial := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun σ : Equiv.Perm S => g ∘ ⇑σ) (t := T)]
    · rw [Finset.sum_const_nat]
      intro c hc
      have hc' : jc f c = jc f (g ∘ ⇑σ₀) := (Finset.mem_filter.1 hc).2
      have hfib : ((univ : Finset (Equiv.Perm S)).filter
          fun σ : Equiv.Perm S => jc f (g ∘ ⇑σ) = jc f (g ∘ ⇑σ₀)).filter
          (fun σ : Equiv.Perm S => g ∘ ⇑σ = c) =
            (univ : Finset (Equiv.Perm S)).filter (fun σ : Equiv.Perm S => g ∘ ⇑σ = c) := by
        ext σ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · exact fun h => h.2
        · intro h; exact ⟨by rw [h, hc'], h⟩
      rw [hfib]
      refine card_perm_comp_eq g c fun b => ?_
      rw [← sum_jc_left f c b, hc', sum_jc_left]
      exact (card_fiber_comp_perm g σ₀ b).symm
    · intro σ hσ
      simpa [T] using hσ
  rw [hcnt, mul_right_comm, card_joint_mul]

/-- Colourings with prescribed joint counts exist when the row sums match. -/
theorem exists_jc_eq (f : S → ι) (N : ι → κ → ℕ) (hrow : ∀ a, ∑ b, N a b = #{s | f s = a}) :
    ∃ c : S → κ, jc f c = N := by
  have hsum : ∑ p : ι × κ, N p.1 p.2 = Fintype.card S := by
    rw [Fintype.sum_prod_type]
    simp_rw [hrow]
    rw [← Finset.card_eq_sum_card_fiberwise (f := f) (t := univ) (fun _ _ => mem_univ _),
      Finset.card_univ]
  obtain ⟨h₀, hh₀⟩ := exists_fiber_card (S := S) (fun p : ι × κ => N p.1 p.2) hsum
  have hfst : ∀ a, #{s | (fun s => (h₀ s).1) s = a} = #{s | f s = a} := by
    intro a
    rw [← hrow a]
    rw [Finset.card_eq_sum_card_fiberwise (f := fun s => (h₀ s).2) (t := univ)
      (fun _ _ => mem_univ _)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.filter_filter, ← hh₀ (a, b)]
    congr 1; ext s; simp [Prod.ext_iff]
  obtain ⟨ρ, hρ⟩ := exists_perm_comp_eq _ _ hfst
  refine ⟨fun s => (h₀ (ρ s)).2, ?_⟩
  funext a b
  unfold jc
  have hf : ∀ s, f s = (h₀ (ρ s)).1 := fun s => (congrFun hρ s).symm
  simp_rw [hf]
  refine (Finset.card_equiv ρ (t := univ.filter fun t => (h₀ t).1 = a ∧ (h₀ t).2 = b)
    fun s => by simp).trans ?_
  rw [← hh₀ (a, b)]
  congr 1; ext s; simp [Prod.ext_iff]

/-- **Exact configuration count** with prescribed consistent table `N`. -/
theorem card_cfg_table_eq (f : S → ι) (g : S → κ) (N : ι → κ → ℕ)
    (hrow : ∀ a, ∑ b, N a b = #{s | f s = a}) (hcol : ∀ b, ∑ a, N a b = #{s | g s = b}) :
    #{σ : Equiv.Perm S | jc f (g ∘ ⇑σ) = N} * ∏ a, ∏ b, (N a b).factorial =
      (∏ a, (#{s | f s = a}).factorial) * ∏ b, (#{s | g s = b}).factorial := by
  obtain ⟨c, hc⟩ := exists_jc_eq f N hrow
  have hfib : ∀ b, #{s | g s = b} = #{s | c s = b} := by
    intro b; rw [← sum_jc_left f c b, hc, hcol]
  obtain ⟨σ₀, hσ₀⟩ := exists_perm_comp_eq g c hfib
  have := card_cfg_table_mul f g σ₀
  rw [hσ₀, hc] at this
  exact this

theorem card_cfg_table_le (f : S → ι) (g : S → κ) (N : ι → κ → ℕ) :
    #{σ : Equiv.Perm S | jc f (g ∘ ⇑σ) = N} * ∏ a, ∏ b, (N a b).factorial ≤
      (∏ a, (#{s | f s = a}).factorial) * ∏ b, (#{s | g s = b}).factorial := by
  rcases ((univ : Finset (Equiv.Perm S)).filter
      (fun σ : Equiv.Perm S => jc f (g ∘ ⇑σ) = N)).eq_empty_or_nonempty with he | ⟨σ₀, hσ₀⟩
  · rw [he]; simp
  · have hσ₀' := (Finset.mem_filter.1 hσ₀).2
    have := card_cfg_table_mul f g σ₀
    rw [hσ₀'] at this
    exact this.le

/-- Stub counts: a vertex class of size `k` carries `Δ k` stubs. -/
theorem card_stubs {n Δ : ℕ} (x : Fin n → ι) (i : ι) :
    #{s : Fin n × Fin Δ | x s.1 = i} = Δ * #{v | x v = i} := by
  have : (univ.filter fun s : Fin n × Fin Δ => x s.1 = i) =
      (univ.filter fun v => x v = i) ×ˢ (univ : Finset (Fin Δ)) := by
    ext s; simp
  rw [this, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]

end

end Potts.Hardness.Ports.AsymMoments
