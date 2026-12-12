import Endpoint.ErrScoreScalarForest
import Endpoint.ErrScoreScalarForestFrequency

/-! # Restricted mass and parent probabilities -/

open Finset ColoringFiveQuarters
open scoped Classical
noncomputable section

namespace Endpoint.History.Frame

open ReportLaw JointReport

variable {V C S W : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    [Fintype S] [DecidableEq S] [Fintype W] {t : ℕ}

def scalarRaw (A : Frame V C) (i : V) (ρ : ℝ) (x : ↥A.space) (z : Index V C) : ℝ :=
  Thinning.u (A.original i) ρ (slots (A.memo i) A.graph i x.val)
    (A.graph.neighborFinset i) z / Fintype.card C

namespace Draws

variable {A : Frame V C} {d : C} {j : S ↪ V} {good : Record S V C t → Prop}
  (P : A.Draws d j good W) (f : (V → C) → ℝ) (w : A.Chosen d j good)


omit [Fintype S] [DecidableEq S] in
lemma scalar_scale (x : ↥(A.endFrame d j w.val.1).space) (z : Index V C) :
    (A.endFrame d j w.val.1).scalarRaw (j w.val.2.val) P.ρ x z =
      (availCard (A.endFrame d j w.val.1).graph (A.endFrame d j w.val.1).palette x.val (j w.val.2.val) / (Fintype.card C : ℝ)) *
        ((P.raw f w).p x z * (P.raw f w).t x z) := by
  let a := A.endFrame d j w.val.1
  let i := j w.val.2.val
  let u := slots (a.memo i) a.graph i x.val
  let q := (Fintype.card C : ℝ)
  let n := (availCard a.graph a.palette x.val i : ℝ)
  change Thinning.u (a.original i) P.ρ u (a.graph.neighborFinset i) z / q =
    (n/q) * (chance (a.original i) (a.memo i) a.graph a.palette i z x.val *
      ratio u (a.graph.neighborFinset i) (a.original i) P.ρ z)
  rw [chance_eq, ratio]
  let m := ReportLaw.mass (a.original i) u z
  let k := Thinning.u (a.original i) P.ρ u (a.graph.neighborFinset i) z
  change k / q = n / q * (m / n * (k / m))
  have hn : 0 < n := Nat.cast_pos.mpr (availCard_pos x.property i)
  by_cases hm : m = 0
  · have hb : 0 ≤ k ∧ k ≤ m :=
      Thinning.restricted_bounds _ _ _ _ P.hρ P.small.le z
    have hz : k = 0 := le_antisymm (hb.2.trans_eq hm) hb.1
    simp [hz]
  calc
    _ = (n / q) * (k / n) := by rw [div_mul_div_comm, mul_comm n k, mul_div_mul_right _ _ hn.ne']
    _ = _ := by
      apply congrArg ((n / q) * ·)
      rw [div_mul_div_comm,mul_comm m k,mul_div_mul_right _ _ hm]

omit [Fintype S] [DecidableEq S] in
lemma scalar_scaled :
    ∃ a : ↥(A.endFrame d j w.val.1).space → ℝ, ∀ x z, (A.endFrame d j w.val.1).scalarRaw (j w.val.2.val) P.ρ x z = a x * ((P.raw f w).p x z * (P.raw f w).t x z) :=
  ⟨_, P.scalar_scale f w⟩

omit [Fintype S] [DecidableEq S] in
include f in
lemma scalar_nonneg (x : ↥(A.endFrame d j w.val.1).space) (z : Index V C) :
    0 ≤ (A.endFrame d j w.val.1).scalarRaw (j w.val.2.val) P.ρ x z := by
  rw [P.scalar_scale f w]
  exact mul_nonneg (by positivity)
    (mul_nonneg ((P.raw f w).p_nonneg x z) ((P.raw f w).t_nonneg x z))

omit [Fintype S] [DecidableEq S] in
lemma scalar_le (x : ↥(A.endFrame d j w.val.1).space) (z : Index V C) :
    (A.endFrame d j w.val.1).scalarRaw (j w.val.2.val) P.ρ x z ≤ (P.raw f w).p x z * (P.raw f w).t x z := by
  rw [P.scalar_scale f w]
  refine mul_le_of_le_one_left
    (mul_nonneg ((P.raw f w).p_nonneg x z) ((P.raw f w).t_nonneg x z))
    (div_le_one_of_le₀ ?_ (Nat.cast_nonneg _))
  exact Nat.cast_le.mpr (card_le_univ _)

end Draws
end Endpoint.History.Frame
end
