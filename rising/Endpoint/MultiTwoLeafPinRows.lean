import Endpoint.MultiProject

/-! # Counting norms on one orientation of a live multigraph component -/

open Finset ColoringFiveQuarters Endpoint.Pinning Endpoint.Forest
open scoped Classical

namespace Endpoint.Multi

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
  {M : Multi V} {L : V → Finset ℕ} {σ : V → ℕ}
  {i : V} {γ : ℕ} {p : Finset ℕ}

local notation "K" => M.Mode L σ
local notation "S" => {x // x ∈ Ω M.support L}

/-- The two factors change sign together when the component containing
the pin is flipped. Frozen orientations are unchanged. -/
private theorem half_slice (j : M.Slice L σ) (m n : Walsh.Mask (M.Direction L σ j))
    (hγ : γ ∈ ({j.1.val.2.1,j.1.val.2.2} : Finset ℕ))
    (D : M.Direction L σ j) (hi : i ∈ D.val.val) (hm : m.val D = true)
    (hn : n.val D = true) :
    2 * (∑ x : S with x.val i = γ, M.rows L σ ⟨j,m⟩ x * M.rows L σ ⟨j,n⟩ x) =
      ∑ x : S, M.rows L σ ⟨j,m⟩ x * M.rows L σ ⟨j,n⟩ x := by
  let F (x : S) := if x.val i = γ then Walsh.extend (lift j) n x else 0
  have h : (∑ x : S with x.val i = γ, M.rows L σ ⟨j,m⟩ x * M.rows L σ ⟨j,n⟩ x) =
      coeff (Walsh.extend (lift j)) F m := by
    simp only [sum_filter, coeff, F, mul_ite, mul_zero, rows]
  rw [h]
  change 2 * coeff (Walsh.extend (lift j)) F m =
    coeff (Walsh.extend (lift j)) (Walsh.extend (lift j) n) m
  have hr (t : M.Direction L σ j → Bool) :
      Walsh.extend (lift j) n (lift j t) = Walsh.row n.val t := by
    simp [Walsh.extend, (slice_injective j).eq_iff, sum_filter]
  have hp (t : M.Direction L σ j → Bool) :
      (lift j (Walsh.turn D t)).val i = γ ↔ ¬ (lift j t).val i = γ := by
    change Cube.orient (join j (Function.update t D (!t D))) i = γ ↔
      ¬ Cube.orient (join j t) i = γ
    rw [join_toggle]
    have hne := (Cube.spec j.1).2.1
    rw [mem_insert, mem_singleton] at hγ
    rcases Cube.on_toggle (join j t) D.val hi with h | h <;> grind
  rw [Walsh.coeff_extend, Walsh.coeff_extend]
  simp only [coeff, F, hr, mul_ite, mul_zero]
  let A (t : M.Direction L σ j → Bool) :=
    if (lift j t).val i = γ then Walsh.row m.val t * Walsh.row n.val t else 0
  have ht : Function.Involutive (Walsh.turn D) := Walsh.turn_twice D
  have he := Equiv.sum_comp (ht.toPerm (Walsh.turn D)) A
  rw [two_mul]
  conv_lhs => rhs; rw [← he]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  change A t + A (Walsh.turn D t) = _
  simp only [A,hp,Walsh.row_turn,hm,hn]
  by_cases ht : (lift j t).val i = γ <;> simp [ht]

private theorem cross_half {k l : K} (hp : pair k = pair l)
    (hγ : γ ∈ pair k)
    (hk : ∃ d ∈ M.trees L σ k, i ∈ d)
    (hl : ∃ d ∈ M.trees L σ l, i ∈ d) :
    2 * (∑ x : S with x.val i = γ, M.rows L σ k x * M.rows L σ l x) =
      if k = l then (1 : ℝ) else 0 := by
  rw [← M.orthogonal L σ hp]
  obtain ⟨j,m⟩ := k
  obtain ⟨j',n⟩ := l
  by_cases hj : j = j'
  · subst j'
    obtain ⟨d,hd,hi⟩ := hk
    obtain ⟨d',hd',hi'⟩ := hl
    obtain ⟨D,hm,rfl⟩ := mem_map.mp hd
    obtain ⟨E,hn,rfl⟩ := mem_map.mp hd'
    have he : D = E := Subtype.ext (Subtype.ext (Subset.antisymm
      ((Cube.act D.val).sub (Cube.act E.val) hi hi')
      ((Cube.act E.val).sub (Cube.act D.val) hi' hi)))
    subst E
    exact half_slice j m n hγ D hi (mem_filter.mp hm).2 (mem_filter.mp hn).2
  have hz (x : S) : M.rows L σ ⟨j,m⟩ x * M.rows L σ ⟨j',n⟩ x = 0 := by
    by_contra h
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp h
    obtain ⟨t,ht,_⟩ := exists_ne_zero_of_sum_ne_zero h₁
    obtain ⟨u,hu,_⟩ := exists_ne_zero_of_sum_ne_zero h₂
    exact hj (same_slice hp ((mem_filter.mp ht).2.trans (mem_filter.mp hu).2.symm))
  simp only [hz, sum_const_zero, mul_zero]

/-- Half of the counting norm lies on each orientation. -/
theorem pin_norm (P : Finset K) (a : K → ℝ) (hγ : γ ∈ p)
    (hp : ∀ k ∈ P, pair k = p) (hi : ∀ k ∈ P, ∃ d ∈ M.trees L σ k, i ∈ d) :
    2 * (∑ x : S with x.val i = γ, (∑ k ∈ P, M.rows L σ k x * a k) ^ 2) =
      ∑ k ∈ P, (a k) ^ 2 := by
  simp only [sq, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  rw [sum_comm]
  have hterm (l : K) (hl : l ∈ P) :
      (∑ x : S with x.val i = γ, 2 * (M.rows L σ l x * a l * (M.rows L σ k x * a k))) =
        (if k = l then (1 : ℝ) else 0) * (a k * a l) := by
    have he := cross_half ((hp k hk).trans (hp l hl).symm)
      ((hp k hk).symm ▸ hγ) (hi k hk) (hi l hl)
    rw [← he,mul_sum,sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  rw [sum_congr rfl hterm]
  simp [hk]

end

end Endpoint.Multi
