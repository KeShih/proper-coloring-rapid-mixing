import Endpoint.MultiSignsCoordinates

/-! # Identification with at most one active component at the two sites -/

open Finset ColoringFiveQuarters Endpoint.Walsh Endpoint.Identify
open scoped Classical

namespace Endpoint.Multi.Signs

noncomputable section

universe u

variable {V I : Type u} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {M : Multi V} {L : V → Finset ℕ} {σ : V → ℕ} {a b : ℕ} {w : V → ℝ} {x y : V}
    {f P : ↥(Ω M.support L) → ℝ}

/-- If the two colors are fixed, the action is unchanged and the merged
vertex cannot win a mark. -/
theorem both_fixed {n : I → Finset V} {u : (I → Bool) → ↥(Ω M.support L)}
    (m : Model M L a b id n u) (c : Comparison M L σ a b w x y f P)
    (he : (u (fun _ => false)).val x = (u (fun _ => false)).val y)
    (hx : ∀ i, x ∉ n i) (hy : ∀ i, y ∉ n i) : Bound M L σ a b w x y f P u := by
  have h : Restriction M L a b x y n u := by
    refine ⟨fun t => (m.fixed hx t).trans (he.trans (m.fixed hy t).symm),
      m.inj,?_,m.at_turn⟩
    intro t D
    rw [merged.congr (m.has t)]
    constructor
    · rintro (⟨hd,_⟩|⟨A,B,⟨i,rfl⟩,_,hi,_⟩)
      · exact hd
      · exact (hx i hi).elim
    · rintro ⟨i,rfl⟩
      exact .inl ⟨⟨i,rfl⟩,hx i,hy i⟩
  refine sum_le_sum fun t _ => ?_
  rw [c.on h x (.inl rfl),m.base c,winner_zero hx]
  simp only [sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,add_zero]
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

variable {n : Option I → Finset V} {u : (Option I → Bool) → ↥(Ω M.support L)}

omit [Fintype I] in
private theorem tail_turn (z : Bool) (t : I → Bool) (i : I) :
    bit z (turn i t) = turn (some i) (bit z t) := by
  funext j
  cases j with
  | none => simp [bit,turn]
  | some j =>
    by_cases h : j = i <;> simp [bit,turn,h]

omit [Fintype I] in
/-- Freezing the bit through the first site deletes exactly its own label. -/
private theorem restricted (m : Model M L a b id n u)
    (hx : x ∈ n none) (hy : ∀ i, y ∉ n (some i))
    (z : Bool) (he : ∀ t, (u (bit z t)).val x = (u (bit z t)).val y) :
    Restriction M L a b x y (fun i => n (some i)) (fun t => u (bit z t)) := by
  refine ⟨he,m.inj.comp (Option.some_injective I),?_,?_⟩
  · intro t D
    rw [merged.congr (m.has _)]
    constructor
    · rintro (⟨⟨i,rfl⟩,hi,_⟩|⟨A,B,⟨i,rfl⟩,⟨j,rfl⟩,hi,hj,hne,_⟩)
      · cases i with
        | none => exact (hi hx).elim
        | some i => exact ⟨i,rfl⟩
      · have hei : i = none := m.unique hi hx
        cases j with
        | none => exact (hne (congrArg n hei)).elim
        | some j => exact (hy j hj).elim
    · rintro ⟨i,rfl⟩
      exact .inl ⟨⟨some i,rfl⟩,(fun hi => by cases m.unique hi hx),hy i⟩
  · intro t i j
    rw [tail_turn,m.at_turn]

private theorem pin_loss (m : Model M L a b id n u) (c : Comparison M L σ a b w x y f P)
    (hx : x ∈ n none) (hy : ∀ i, y ∉ n (some i))
    (z : Bool) (he : ∀ t, (u (bit z t)).val x = (u (bit z t)).val y) :
    (∑ t, P (u (bit z t))) ≤ ∑ t, (charged M L σ w {a,b} f x (u t)) ^ 2 := by
  have hx' : ∀ i, x ∉ n (some i) := fun _ hi => by cases m.unique hi hx
  have hr := restricted m hx hy z he
  have H (t) := c.on hr x (.inl rfl) t
  simp only [m.base c,rate_option c.hw m.nonempty,winner_zero hx',show (0 : ℝ) ^ 2 = 0 by norm_num,
    mul_zero,add_zero] at H
  simp_rw [H,m.charge c]
  rw [winning_option c.hw m.nonempty c.hg hx hx',← mul_sum]
  exact
    (pin_one (∑ i ∈ n none, w i) (rate_nonneg c.hw (fun i => n (some i)))
      (fun t => f (u t)) z)

/-- A single active bit gives one contributing orientation if the other
site is frozen, and two if the sites belong to the same active component. -/
theorem one_bit (m : Model M L a b id n u) (c : Comparison M L σ a b w x y f P)
    (he : (u (fun _ => false)).val x = (u (fun _ => false)).val y)
    (hx : x ∈ n none) (hy : ∀ i, y ∉ n (some i)) : Bound M L σ a b w x y f P u := by
  have he₀ (t : I → Bool) : (u (bit false t)).val x = (u (bit false t)).val y := by
    rw [m.depends hx]
    by_cases h : y ∈ n none
    · rw [m.depends h]
      exact he
    · rw [m.fixed (x := y) (by rintro (_|i); exact h; exact hy i)]
      exact he
  have h₀ := pin_loss m c hx hy false he₀
  unfold Bound
  rw [sum_add_distrib,sum_bit,sum_add_distrib]
  refine add_le_add h₀ ?_
  by_cases h : y ∈ n none
  · have hx' : ∀ i, x ∉ n (some i) := fun _ hi => by cases m.unique hi hx
    apply pin_loss m c.symm h hx' true
    intro t
    rw [m.depends hx,m.depends h]
    exact congrArg (Equiv.swap a b) he.symm
  · have hf : ∀ i, y ∉ n i := by rintro (_|i); exact h; exact hy i
    have hz (t : I → Bool) : P (u (bit true t)) = 0 := by
      apply c.off
      rw [m.depends hx,m.fixed hf,← he]
      exact m.changed c.hab hx _
    simp_rw [hz]
    rw [sum_const_zero]
    exact sum_nonneg fun _ _ => sq_nonneg _

end

end Endpoint.Multi.Signs
