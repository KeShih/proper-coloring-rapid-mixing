import Endpoint.TwoLeafChargeDef
import Endpoint.LeafEnergyOperator

/-! # Counting norms of pair rows restricted to one orientation -/

open Finset ColoringFiveQuarters Endpoint.Pinning Endpoint.Pinning.Cube Endpoint.Forest
open Endpoint.Palette.LeafEnergy Endpoint.Palette.Isolated
open scoped Classical

namespace Endpoint.Palette.TwoLeaf

noncomputable section

private lemma half_sum {X : Type*} [Fintype X] (P : X → Prop) [DecidablePred P] (F : X → ℝ)
    (τ : X → X) (ht : Function.Involutive τ) (hp : ∀ x, P (τ x) ↔ ¬ P x)
    (hf : ∀ x, F (τ x) = F x) :
    2 * (∑ x, if P x then F x else 0) = ∑ x, F x := by
  have he := Equiv.sum_comp (ht.toPerm τ) (fun x => if P x then F x else 0)
  rw [two_mul]
  conv_lhs => rhs; rw [← he]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  change (if P x then F x else 0) + (if P (τ x) then F (τ x) else 0) = _
  by_cases h : P x <;> simp [h, hp, hf]

private theorem half_extend {X A : Type*} [Fintype X] [DecidableEq X]
    [Fintype A] [DecidableEq A] (P : X → Prop) [DecidablePred P]
    (lift : (A → Bool) → X) (hinj : Function.Injective lift)
    (m n : Walsh.Mask A) (D : A) (hm : m.val D = true) (hn : n.val D = true)
    (hp : ∀ t, P (lift (Walsh.turn D t)) ↔ ¬ P (lift t)) :
    2 * (∑ x with P x, Walsh.extend lift m x * Walsh.extend lift n x) =
      ∑ x, Walsh.extend lift m x * Walsh.extend lift n x := by
  let F := fun x => if P x then Walsh.extend lift n x else 0
  have hs : (∑ x with P x, Walsh.extend lift m x * Walsh.extend lift n x) =
      coeff (Walsh.extend lift) F m := by
    simp only [sum_filter, coeff, F, mul_ite, mul_zero]
  rw [hs]
  change 2 * coeff (Walsh.extend lift) F m =
    coeff (Walsh.extend lift) (Walsh.extend lift n) m
  have hr (t : A → Bool) : Walsh.extend lift n (lift t) = Walsh.row n.val t := by
    simp [Walsh.extend, hinj.eq_iff, sum_filter]
  rw [Walsh.coeff_extend, Walsh.coeff_extend]
  simp only [coeff, F, hr, mul_ite, mul_zero]
  refine half_sum (fun t => P (lift t)) (fun t => Walsh.row m.val t * Walsh.row n.val t)
    (Walsh.turn D) (Walsh.turn_twice D) hp ?_
  intro t
  rw [Walsh.row_turn, Walsh.row_turn, hm, hn]
  simp

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset ℕ}
  {s : Finset V} {σ : V → ℕ} {T p : Finset ℕ} {e : V → Option ℕ}
  {i : V} {γ : ℕ}

local notation "W" => B G L s σ
local notation "M" => Walsh.Mode W
local notation "S" => {x // x ∈ pinned G L s σ}

private theorem on_cube (j : Cube.J G L s σ) (m n : Walsh.Mask (Cube.I G L s σ j))
    (hγ : γ ∈ ({j.val.2.1,j.val.2.2} : Finset ℕ))
    (D : Cube.I G L s σ j) (hi : i ∈ D.val) (hm : m.val D = true)
    (hn : n.val D = true) :
    2 * (∑ x : S with x.val i = γ, Walsh.rows W ⟨j,m⟩ x * Walsh.rows W ⟨j,n⟩ x) =
      ∑ x : S, Walsh.rows W ⟨j,m⟩ x * Walsh.rows W ⟨j,n⟩ x := by
  refine half_extend (fun x : S => x.val i = γ) (liftJ j) (injective_lift j)
    m n D hm hn ?_
  intro t
  change Cube.orient (Cube.toggle t D) i = γ ↔ ¬ Cube.orient t i = γ
  have hne := (Cube.spec j).2.1
  rw [mem_insert, mem_singleton] at hγ
  rcases Cube.on_toggle t D hi with h | h <;> grind

private theorem cross_half {k l : M} (hp : pair k = pair l)
    (hγ : γ ∈ pair k)
    (hk : ∃ d ∈ Walsh.trees W k, i ∈ d)
    (hl : ∃ d ∈ Walsh.trees W l, i ∈ d) :
    2 * (∑ x : S with x.val i = γ, Walsh.rows W k x * Walsh.rows W l x) =
      if k = l then (1 : ℝ) else 0 := by
  rw [← orthogonal hp]
  obtain ⟨j, m⟩ := k
  obtain ⟨j', n⟩ := l
  by_cases hj : j = j'
  · subst j'
    obtain ⟨d, hd, hi⟩ := hk
    obtain ⟨d', hd', hi'⟩ := hl
    obtain ⟨D, hm, rfl⟩ := mem_map.mp hd
    obtain ⟨E, hn, rfl⟩ := mem_map.mp hd'
    have he : D = E := Subtype.ext (Subset.antisymm
      ((Cube.act D).sub (Cube.act E) hi hi') ((Cube.act E).sub (Cube.act D) hi' hi))
    subst E
    exact on_cube j m n hγ D hi (mem_filter.mp hm).2 (mem_filter.mp hn).2
  have hz (x : S) : Walsh.rows W ⟨j,m⟩ x * Walsh.rows W ⟨j',n⟩ x = 0 := by
    by_contra h
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp h
    obtain ⟨t, ht, _⟩ := exists_ne_zero_of_sum_ne_zero h₁
    obtain ⟨u, hu, _⟩ := exists_ne_zero_of_sum_ne_zero h₂
    have he : Cube.orient t = Cube.orient u :=
      congrArg Subtype.val ((mem_filter.mp ht).2.trans (mem_filter.mp hu).2.symm)
    exact hj (same_cube (j := j) (l := j') hp he)
  simp only [hz, sum_const_zero, mul_zero]

private theorem half_norm {X K : Type*} [DecidableEq K] (U : Finset X) (P : Finset K)
    (ψ : K → X → ℝ) (a : K → ℝ)
    (h : ∀ k ∈ P, ∀ l ∈ P, 2 * (∑ x ∈ U, ψ k x * ψ l x) =
      if k = l then (1 : ℝ) else 0) :
    2 * (∑ x ∈ U, (∑ k ∈ P, ψ k x * a k) ^ 2) = ∑ k ∈ P, (a k) ^ 2 := by
  simp only [sq, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  rw [sum_comm]
  have hterm (l : K) (hl : l ∈ P) :
      (∑ x ∈ U, 2 * (ψ l x * a l * (ψ k x * a k))) =
        (if k = l then (1 : ℝ) else 0) * (a k * a l) := by
    rw [← h k hk l hl, mul_sum, sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  rw [sum_congr rfl hterm]
  simp [hk]

/-- All modes assigned to a component through i have half their total
counting norm on each of the two orientations of that component. -/
theorem pin_norm (P : Finset M) (a : M → ℝ) (hγ : γ ∈ p)
    (hp : ∀ k ∈ P, pair k = p) (hi : ∀ k ∈ P, ∃ d ∈ Walsh.trees W k, i ∈ d) :
    2 * (∑ x : S with x.val i = γ, (∑ k ∈ P, Walsh.rows W k x * a k) ^ 2) =
      ∑ k ∈ P, (a k) ^ 2 := by
  refine half_norm _ P _ a fun k hk l hl => ?_
  exact cross_half ((hp k hk).trans (hp l hl).symm) ((hp k hk).symm ▸ hγ) (hi k hk) (hi l hl)

end

end Endpoint.Palette.TwoLeaf
