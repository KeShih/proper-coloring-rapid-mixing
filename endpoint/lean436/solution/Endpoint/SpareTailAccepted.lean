import Endpoint.SpareTailCap
import Endpoint.ForestApplications
import Endpoint.OrderCurvature
import Endpoint.HistoryLossTerminal

/-! # True pins after accepting a history -/

open Finset ColoringFiveQuarters
open scoped Classical
noncomputable section

namespace Endpoint.History.Frame

variable {V C S : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  [Fintype S] [DecidableEq S] {t : ℕ} (A : Frame V C) (d : C) (j : S ↪ V)
  (F : (V → C) → ℝ)

section Candidates

variable (H : Finset V) (h : Record S V C t)

omit [Fintype S] [DecidableEq S] in
theorem end_admissible (hp : A.FixedPins)
    (hmargin : ∀ i, (A.original i).card + 2 ≤ Fintype.card C) :
    TruePin.Admissible (A.endFrame d j h).graph (A.endFrame d j h).palette :=
  A.finish_lists d hp hmargin (schedule j h) h.2

def pinCandidates : Finset V := H.filter (A.endFrame d j h).live

omit [Fintype S] in
/-- The subtraction defining the spare is exact at a surviving vertex. -/
theorem accepted_good {D b c : ℝ} (hc : 0 < c) (hb : c * Fintype.card C ≤ b)
    (ha : A.accept d j D H b t h) :
    TruePin.Good (A.endFrame d j h).graph (A.endFrame d j h).palette
      (A.pinCandidates d j H h) c := by
  let B := A.endFrame d j h
  let _ : Nonempty C := ⟨d⟩
  apply TruePin.good_of_spare (q := Fintype.card C) (by positivity) hc
  · intro i _
    exact_mod_cast card_le_univ (B.palette i)
  · intro i hi
    obtain ⟨hi, hlive⟩ := mem_filter.mp hi
    have he := ha.2 i hi hlive
    rw [initialSpare, Nat.cast_sub (B.live_positive hlive).le] at he
    exact hb.trans he

/-- The variance after all but k candidates have been pinned, averaged
over random candidate order and observed colors. -/
def pinVariance (k : ℕ) : ℝ :=
  let B := A.endFrame d j h
  TruePin.remaining B.graph B.palette (A.pinCandidates d j H h) (A.endMean d j F h) k

omit [Fintype S] [DecidableEq S] in
theorem pinVariance_nonneg (k : ℕ) : 0 ≤ A.pinVariance d j F H h k :=
  TruePin.run_nonneg _ _ _

omit [Fintype S] [DecidableEq S] in
theorem pinVariance_top :
    A.pinVariance d j F H h (A.pinCandidates d j H h).card =
      (A.endFrame d j h).spread (A.endMean d j F h) := by
  let B := A.endFrame d j h
  let f := A.endMean d j F h
  simp only [pinVariance, TruePin.remaining, Nat.sub_self, TruePin.run]
  change finVar B.space f = B.spread f
  rw [spread, moment_eq]
  rcases B.space.eq_empty_or_nonempty with he|he
  · simp [he,finVar,finNormSq,finInner,finE]
  · exact finVar_eq_sub_sq _ he _

omit [Fintype S] [DecidableEq S] in
private lemma pinVariance_empty (he : (A.endFrame d j h).space = ∅) (k : ℕ) :
    A.pinVariance d j F H h k = 0 := by
  rw [space] at he
  unfold pinVariance TruePin.remaining
  cases (A.pinCandidates d j H h).card - k <;>
    simp [TruePin.run,he,finVar,finNormSq,finInner,finE]

omit [Fintype S] in
theorem pinVariance_step {D b c : ℝ} (hp : A.FixedPins)
    (hmargin : ∀ i, (A.original i).card + 2 ≤ Fintype.card C)
    (hc : 0 < c) (hb : c * Fintype.card C ≤ b) (ha : A.accept d j D H b t h)
    (k : ℕ) (hk : k < (A.pinCandidates d j H h).card) :
    (1 - 1 / (c * ((k : ℝ) + 1))) * A.pinVariance d j F H h (k+1) ≤
      A.pinVariance d j F H h k := by
  rcases (A.endFrame d j h).space.eq_empty_or_nonempty with he|he
  · simp only [A.pinVariance_empty d j F H h he, mul_zero, le_refl]
  exact TruePin.remaining_step (root_tree_bound (A.endFrame d j h).graph)
    (A.end_admissible d j h hp hmargin) he hc (A.accepted_good d j H h hc hb ha)
    (A.endMean d j F h) k hk

end Candidates

section Profile

variable (D : ℝ) (H : Finset V) (b : ℝ) (n : ℕ)

/-- Expectations use the original history mass, restricted to acceptance.
The variance at each reveal time is still the unconditional mean variance. -/
def acceptedProfile : RevealProfile (Record S V C n) where
  T := n
  V := A.varianceSeq d j F
  μ h := if A.accept d j D H b n h then A.ord d j h else 0
  count h := if A.accept d j D H b n h then (A.pinCandidates d j H h).card else 0
  W h k := if A.accept d j D H b n h then A.pinVariance d j F H h k else 0
  loss h := if A.accept d j D H b n h then A.historyError d j F h else 0

local notation "P" => (A.acceptedProfile d j F D H b n)

theorem acceptedProfile_top :
    (∑ h, (P).μ h * (P).W h ((P).count h)) =
      ∑ h : Record S V C n with A.accept d j D H b n h,
        A.ord d j h * (A.endFrame d j h).spread (A.endMean d j F h) := by
  rw [sum_filter]
  refine sum_congr rfl fun h _ => ?_
  by_cases ha : A.accept d j D H b n h <;> simp [acceptedProfile,ha,pinVariance_top]

theorem acceptedProfile_count (h : Record S V C n) : (P).count h ≤ Fintype.card V := by
  simp only [acceptedProfile]
  split
  · exact card_le_univ _
  · exact Nat.zero_le _

theorem acceptedProfile_nonneg (h : Record S V C n) (k : ℕ) : 0 ≤ (P).W h k :=
  ite_nonneg (A.pinVariance_nonneg d j F H h k) le_rfl

theorem acceptedProfile_pin {c : ℝ} (hp : A.FixedPins)
    (hmargin : ∀ i, (A.original i).card + 2 ≤ Fintype.card C)
    (hc : 0 < c) (hb : c * Fintype.card C ≤ b)
    (h : Record S V C n) (k : ℕ) (hk : k < (P).count h) :
    (1 - 1 / (c * ((k : ℝ) + 1))) * (P).W h (k+1) ≤ (P).W h k := by
  by_cases ha : A.accept d j D H b n h
  · simp only [acceptedProfile, if_pos ha] at hk ⊢
    exact A.pinVariance_step d j F H h hp hmargin hc hb ha k hk
  · simp [acceptedProfile,ha]

theorem acceptedProfile_loss (h : Record S V C n) : 0 ≤ (P).loss h :=
  ite_nonneg (A.historyError_nonneg d j F h) le_rfl

theorem acceptedProfile_mass (h : Record S V C n) : 0 ≤ (P).μ h :=
  ite_nonneg (A.ord_nonneg d j h) le_rfl

theorem acceptedProfile_projection :
    (P).projectionLoss ≤ ∑ h : Record S V C n, A.ord d j h * A.historyError d j F h := by
  refine sum_le_sum fun h _ => ?_
  by_cases ha : A.accept d j D H b n h
  · simp [acceptedProfile,ha]
  · simp only [acceptedProfile,if_neg ha,zero_mul]
    exact mul_nonneg (A.ord_nonneg d j h) (A.historyError_nonneg d j F h)

end Profile

end Endpoint.History.Frame
