import Endpoint.TreeBudgetMovesLaw
import Endpoint.TreeBudgetMovesCount

/-! # Total incidence of the child inversion law -/

open Finset

namespace Endpoint.History.Frame

variable {V C S : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {t : ℕ} (A : Frame V C) (d : C) (j : S ↪ V)
    (k : Record S V C (t+1)) (hn : (A.childSpace d j k).Nonempty)

theorem childMoves_count (x : ↥(A.childSpace d j k)) :
    (∑ y ∈ (A.childMoves d j k hn).trees x, (A.childMoves d j k hn).k x y) ≤
      (Fintype.card C : ℝ)^2 :=
  A.order_k_count d j k x.val

end Endpoint.History.Frame
