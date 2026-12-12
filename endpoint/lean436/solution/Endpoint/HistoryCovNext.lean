import Endpoint.HistoryCovMean
import Endpoint.HistoryLoss

/-! # Ordered posterior variance under the actual reveal law -/

open Finset ColoringFiveQuarters
open scoped Classical

namespace Endpoint.History.Frame

variable {V C S : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    [Fintype S] [DecidableEq S] {t : ℕ} (A : Frame V C) (d : C) (j : S ↪ V)

theorem marked_Vnext (ht : t < Fintype.card S) (f : (V → C) → ℝ) :
    (A.markedPairing d j ht).Vnext ((A.markedChannel d j t).F f) =
      A.varianceSeq d j f (t+1) := by
  unfold Insertion.Pairing.Vnext varianceSeq ordered
  refine sum_congr rfl fun h _ => ?_
  change A.ord d j h * (A.childLaw d j h).variance ((A.markedChannel d j t).F f h) = _
  by_cases hp : A.mass d (schedule j h) h.2 = 0
  · simp [ord,hp]
  have hn : (A.childSpace d j h).Nonempty := by
    by_contra hem
    have hz : (A.finish d (schedule j h) h.2).space = ∅ :=
      not_nonempty_iff_eq_empty.mp hem
    exact hp (by simp [history_mass,hz])
  apply congrArg (A.ord d j h * ·)
  rw [Insertion.Law.variance_eq]
  simp only [Insertion.Law.second, childLaw, padded_mean _ _ hn, spread, moment]
  refine congrArg₂ (· - ·) ?_ (congrArg (· ^ 2) ?_)
  · exact finE_congr _ fun x hx => congrArg (· ^ 2) (A.markedChannel_F d j h f hp hx)
  · exact finE_congr _ fun x hx => A.markedChannel_F d j h f hp hx

end Endpoint.History.Frame
