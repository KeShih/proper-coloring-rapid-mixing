import Endpoint.MultiSignsCoordinates

/-! # Two distinct active components become a diagonal of the orientation cube -/

open Finset ColoringFiveQuarters Endpoint.Walsh Endpoint.Identify
open scoped Classical

namespace Endpoint.Multi.Signs

noncomputable section

universe u

variable {V I : Type u} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {M : Multi V} {L : V → Finset ℕ} {σ : V → ℕ} {a b : ℕ} {w : V → ℝ} {x y : V}
    {f P : ↥(Ω M.support L) → ℝ} {n : Option (Option I) → Finset V}
    {u : (Option (Option I) → Bool) → ↥(Ω M.support L)}

private def diag (t : Option I → Bool) : Option (Option I) → Bool := bit (t none) t

private def joinedName (n : Option (Option I) → Finset V) : Option I → Finset V
  | none => n none ∪ n (some none)
  | some i => n (some (some i))

omit [Fintype I] in
private theorem diag_turn (t : Option I → Bool) :
    diag (turn none t) = turn none (turn (some none) (diag t)) := by
  funext j
  rcases j with _|(_|i) <;> simp [diag,turn,bit]

omit [Fintype I] in
private theorem diag_tail (t : Option I → Bool) (i : I) :
    diag (turn (some i) t) = turn (some (some i)) (diag t) := by
  funext j
  rcases j with _|(_|j)
  · simp [diag,turn,bit]
  · simp [diag,turn,bit]
  · by_cases h : j = i <;> simp [diag,turn,bit,h]

omit [Fintype I] in
private theorem separate (m : Model M L a b id n u) :
    Disjoint (n none) (n (some none)) :=
  disjoint_left.mpr fun _ h k => by cases m.unique h k

private theorem diagonal_model (m : Model M L a b id n u)
    (he : (u (fun _ => false)).val x = (u (fun _ => false)).val y)
    (hx : x ∈ n none) (hy : y ∈ n (some none)) :
    Restriction M L a b x y (joinedName n) (fun t => u (diag t)) := by
  have h₁ (i : I) : x ∉ n (some (some i)) := fun h => by cases m.unique hx h
  have h₂ (i : I) : y ∉ n (some (some i)) := fun h => by cases m.unique hy h
  have h₃ (i : I) : n none ∪ n (some none) ≠ n (some (some i)) := by
    intro h
    exact h₁ i (h ▸ mem_union_left _ hx)
  refine ⟨?_,?_,?_,?_⟩
  · intro t
    rw [m.depends hx,m.depends hy,he]
    rfl
  · rintro (_|i) (_|j) h
    · rfl
    · exact (h₃ j h).elim
    · exact (h₃ i h.symm).elim
    · exact Option.some.inj (m.inj h)
  · intro t D
    rw [merged.congr (m.has _)]
    constructor
    · rintro (⟨⟨i,rfl⟩,h,k⟩|⟨A,B,⟨i,rfl⟩,⟨j,rfl⟩,hi,hj,_,rfl⟩)
      · rcases i with _|(_|i)
        · exact (h hx).elim
        · exact (k hy).elim
        · exact ⟨some i,rfl⟩
      · rw [m.unique hi hx,m.unique hj hy]
        exact ⟨none,rfl⟩
    · rintro ⟨(_|i),rfl⟩
      · exact .inr ⟨_,_,⟨none,rfl⟩,⟨some none,rfl⟩,hx,hy,
          (fun h => by cases m.inj h),rfl⟩
      · exact .inl ⟨⟨some (some i),rfl⟩,h₁ i,h₂ i⟩
  · rintro t (_|i) j
    · rw [diag_turn,m.at_turn,m.at_turn]
      by_cases hj : j ∈ n none
      · simp [joinedName,hj,disjoint_left.mp (separate m) hj]
      · simp [joinedName,hj]
    · rw [diag_tail,m.at_turn]
      rfl

private theorem sum_diagonal (m : Model M L a b id n u) (c : Comparison M L σ a b w x y f P)
    (he : (u (fun _ => false)).val x = (u (fun _ => false)).val y)
    (hx : x ∈ n none) (hy : y ∈ n (some none)) :
    (∑ t, P (u t)) = ∑ t, P (u (diag t)) := by
  rw [sum_bit]
  refine sum_congr rfl fun t _ => ?_
  have h (z : Bool) (hz : z ≠ t none) : P (u (bit z t)) = 0 := by
    apply c.off
    rw [m.depends hx,m.depends hy,← he]
    have hn := m.changed c.hab hx (fun _ => false)
    cases z <;> cases ht : t none <;> simp [bit,ht,hn,Ne.symm hn] at hz ⊢
  cases ht : t none with
  | false => rw [h true (by simp [ht]),add_zero,diag,ht]
  | true => rw [h false (by simp [ht]),zero_add,diag,ht]

/-- A mode marking either of the distinguished components contributes
to the right side according to which component has smaller mass. -/
theorem two_bits (m : Model M L a b id n u) (c : Comparison M L σ a b w x y f P)
    (he : (u (fun _ => false)).val x = (u (fun _ => false)).val y)
    (hx : x ∈ n none) (hy : y ∈ n (some none))
    (hst : (∑ i ∈ n none, w i) < ∑ i ∈ n (some none), w i) :
    Bound M L σ a b w x y f P u := by
  have hr := diagonal_model m he hx hy
  have hn : ∀ i, (joinedName n i).Nonempty := by
    rintro (_|i)
    · exact ⟨x,mem_union_left _ hx⟩
    · exact m.nonempty _
  have hm : (∑ i ∈ joinedName n none, w i) =
      (∑ i ∈ n none, w i) + ∑ i ∈ n (some none), w i := sum_union (separate m)
  have hs : 0 < ∑ i ∈ n none, w i := sum_pos (fun _ _ => c.hw _) (m.nonempty _)
  have hx' : ∀ i, x ∉ n (some i) := fun _ h => by cases m.unique hx h
  have hy' : ∀ i, y ∉ n (some (some i)) := fun _ h => by cases m.unique hy h
  have hy₀ : y ∉ n none := fun h => by cases m.unique hy h
  have hx₀ : x ∈ joinedName n none := mem_union_left _ hx
  have hx₁ : ∀ i, x ∉ joinedName n (some i) := fun i => hx' (some i)
  have htail : ∀ i, (n (some i)).Nonempty := fun _ => m.nonempty _
  unfold Bound
  rw [sum_diagonal m c he hx hy]
  simp_rw [c.on hr x (.inl rfl),m.base c,m.charge c]
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib,
    winning_option c.hw hn c.hg hx₀ hx₁,winning_option c.hw m.nonempty c.hg hx hx',
    winning_second c.hw m.nonempty c.hg hy hy₀ hy',rate_option c.hw hn,hm,
    rate_option c.hw m.nonempty,rate_option c.hw htail,add_comm]
  exact Identify.signs hs hst (rate_nonneg c.hw (fun i => n (some (some i))))
    (fun t => f (u t))

end

end Endpoint.Multi.Signs
