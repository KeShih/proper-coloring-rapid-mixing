import Endpoint.Walsh

/-! # Projection onto Walsh modes marking a single coordinate -/

open Finset Endpoint.Forest

namespace Endpoint.Walsh

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem bit_projection_row (f : (I → Bool) → ℝ) (i : I) (x : I → Bool) :
    (∑ T : Mask I with T.val i = true, row T.val x * coeff row f T.val) =
      (f x - f (turn i x)) / 2 := by
  calc
    _ = ∑ T : I → Bool with T i = true, row T x * coeff row f T := by
      refine sum_bij (fun T _ => T.val) ?_ ?_ ?_ (fun _ _ => rfl)
      · exact fun T hT => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hT).2⟩
      · exact fun _ _ _ _ he => Subtype.ext he
      · intro T hT
        have hi := (mem_filter.mp hT).2
        exact ⟨⟨T, i, hi⟩, mem_filter.mpr ⟨mem_univ _, hi⟩, rfl⟩
    _ = _ := by
      rw [← congrFun (inversion f) x, ← congrFun (inversion f) (turn i x)]
      unfold total
      rw [sum_filter, ← sum_sub_distrib, sum_div]
      refine sum_congr rfl fun T _ => ?_
      rw [row_turn]
      cases ht : T i <;> simp

/-- The projection sums the half-differences across bit `i` over the entire
preimage of `z`. No injectivity assumption on the lift is needed. -/
theorem bit_projection {S : Type*} [Fintype S] [DecidableEq S]
    (lift : (I → Bool) → S) (f : S → ℝ) (i : I) (z : S) :
    (∑ T : Mask I with T.val i = true, extend lift T z * coeff (extend lift) f T) =
      ∑ x : I → Bool, if lift x = z then (f (lift x) - f (lift (turn i x))) / 2 else 0 := by
  simp_rw [coeff_extend, extend, sum_mul]
  rw [sum_comm, ← sum_filter]
  exact sum_congr rfl fun x _ => bit_projection_row (fun y => f (lift y)) i x

end Endpoint.Walsh
