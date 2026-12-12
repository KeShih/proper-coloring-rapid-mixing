import Endpoint.PaletteFloorRare
import Endpoint.PaletteWeightsApplication
import Endpoint.OrderProjection

/-! # Transferring a conditional attachment bound to the original test -/

open Finset ColoringFiveQuarters Endpoint.Pinning

namespace Endpoint.PaletteFloor.Attach

private theorem weighted_second {α : Type*} {T : Finset α} (ht : T.Nonempty)
    (f w : α → ℝ) (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1) {p : ℝ} (hp : 0 ≤ p)
    (hm : finE T w ≤ p) :
    finE T (fun x => f x ^ 2 * w x) ≤
      2 * p * finNormSq T f + 2 * finVar T f := by
  let a := finE T f
  have h (x : α) : f x ^ 2 * w x ≤
      2 * a ^ 2 * w x + 2 * ((f x - a) * (f x - a)) := by
    have h₁ : f x ^ 2 ≤ 2 * a ^ 2 + 2 * (f x - a) ^ 2 := by
      nlinarith only [sq_nonneg (f x - 2 * a)]
    linear_combination mul_le_mul_of_nonneg_right h₁ (hw x).1 +
      2 * mul_le_mul_of_nonneg_left (hw x).2 (sq_nonneg (f x - a))
  refine (finE_mono T fun x _ => h x).trans ?_
  rw [finE_add, finE_smul, finE_smul]
  refine add_le_add ?_ le_rfl
  refine (mul_le_mul_of_nonneg_left hm (show 0 ≤ 2 * a ^ 2 by positivity)).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_left (finE_sq_le T ht f) (by positivity)

variable {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ} {Y : Finset V}
    {s : V} {f : (V → ℕ) → ℝ} {r : ℝ}

local notation "L" => (unifList q)
local notation "X" => (Ω G (unifList q))

theorem transfer_mem (hf : finNormSq X f = 1)
    (hw : ∀ z ∈ X, finE (pinned G L Y z) (fun x => siteWeight G (range q) r x s) ≤
      2 * Real.exp (-r)) :
    finE X (fun x => f x ^ 2 * siteWeight G (range q) r x s) ≤
      4 * Real.exp (-r) + 2 * blockVar G (range q) Y f := by
  rw [← Order.average_fiber G L Y]
  refine (finE_mono X fun z hz => weighted_second (pinned_nonempty hz Y) f _
    (fun x => ⟨(attenuate_pos _).le, attenuate_le _⟩) (by positivity) (hw z hz)).trans ?_
  rw [finE_add, finE_smul, finE_smul]
  refine add_le_add ?_ le_rfl
  have h : finE X (fun z => finNormSq (pinned G L Y z) f) = 1 :=
    (Order.average_fiber G L Y (fun x => f x * f x)).trans hf
  rw [h]
  exact le_of_eq (by ring)

theorem transfer (hf : finNormSq X f = 1)
    (hw : ∀ z, finE (pinned G L Y z) (fun x => siteWeight G (range q) r x s) ≤
      2 * Real.exp (-r)) :
    finE X (fun x => f x ^ 2 * siteWeight G (range q) r x s) ≤
      4 * Real.exp (-r) + 2 * blockVar G (range q) Y f :=
  transfer_mem hf (fun z _ => hw z)

end Endpoint.PaletteFloor.Attach
