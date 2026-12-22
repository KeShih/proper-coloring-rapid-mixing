import Endpoint.ErrScorePairParent
import Endpoint.HistoryCov

/-! # The order-averaged comparison of insertable report means -/

open Finset ColoringFiveQuarters
open scoped Classical
noncomputable section

namespace Endpoint.History.Frame.Draws

open ReportLaw JointReport Masks

variable {V C S W : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  [Fintype S] [DecidableEq S] [Fintype W] {t : ℕ}
  {A : Frame V C} {d : C} {j : S ↪ V} {good : Record S V C t → Prop}
  (P : A.Draws d j good W) (f : (V → C) → ℝ)

local notation "I" => (A.Chosen d j good)
local notation "B" => (A.endFrame d j)
local notation "ν" => (A.parentWeight d j good)

def pairParent (w : I) : Parent ↥(B w.val.1).space (Index V C) := { P.raw f w with
  H σ := compareScore (P.pairRow w σ) ((P.raw f w).p σ) (P.raw f w).e
  regular _ := false
  t _ _ := 1
  t_nonneg _ _ := zero_le_one
  t_le _ _ := le_rfl
  support _ _ h := (one_ne_zero h).elim
  exact_on_regular _ h := by contradiction }

omit [Fintype S] [DecidableEq S] in
theorem pair_push (hd : P.PairDisjoint) (w : I) :
    let b := B w.val.1
    let i := j w.val.2.val
    (P.pairParent f w).covariance = ∑ z, b.eventMass i (some z) *
      b.eventCov d (A.endMean d j f w.val.1) i (some z) (P.pairScore f w z) ∧
    (∑ z, b.eventMass i (some z) * b.eventSq d i (some z) (P.pairScore f w z)) ≤
      (P.pairParent f w).cost :=
  ((B w.val.1).parent_local d _ _ (P.pairParent f w) w.property.2.2
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (P.pairScore f w)
    (fun z σ hs => (P.pairScore_eq f hd w z σ hs).symm)).2

omit [Fintype S] [DecidableEq S] in
theorem pair_parent_cov (hs : P.PairSymmetric) (w : I) :
    (P.pairParent f w).covariance = P.pairJ f w / 2 := by
  apply (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr
  unfold Parent.covariance pairJ avg
  rw [mul_comm, mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [mul_left_comm 2]
  refine congrArg ((P.raw f w).μ σ * ·) ?_
  apply Masks.pair_covariance (P.pairRow w σ)
  · exact (P.D w).pairK_symm _ _ _ (hs w)
  · intro z y
    change (B w.val.1).likelihood (j w.val.2.val) z σ.val = 0 → _
    rw [likelihood,chance_eq]
    exact (P.D w).pairK_support _ _ _ P.hρ P.small z y

omit [Fintype S] [DecidableEq S] in
theorem pair_parent_Q {M : ℝ} (hM : 0 ≤ M) (hb : P.PairBound M) (w : I) :
    (P.pairParent f w).cost ≤ M * P.pairJ f w := by
  unfold Parent.cost pairJ avg
  rw [mul_sum]
  refine sum_le_sum fun σ _ => ?_
  rw [mul_left_comm M]
  apply mul_le_mul_of_nonneg_left _ ((P.raw f w).μ_nonneg σ)
  change avg ((P.raw f w).p σ) (fun z =>
    compareScore (P.pairRow w σ) ((P.raw f w).p σ) (P.raw f w).e z ^ 2 / 1) ≤ _
  simp only [div_one]
  apply compare_sq (P.pairRow w σ) _ _ _ ((P.raw f w).p_nonneg σ)
  · intro z
    change _ ≤ M * (B w.val.1).likelihood (j w.val.2.val) z σ.val
    rw [likelihood,chance_eq]
    exact (P.D w).pairK_row _ _ _ P.hρ P.small (Nat.cast_nonneg _) hM (hb w σ) z
  · exact (P.D w).pairK_nonneg _ _ _ P.hρ P.small (Nat.cast_nonneg _)

theorem pair_covariance (ht : t < Fintype.card S) (hs : P.PairSymmetric) (hd : P.PairDisjoint) :
    (A.markedPairing d j ht).bracket ((A.markedChannel d j t).F f)
      (A.markedScore d j (A.selectedScore d j good (P.pairScore f))) (Fin.last t) =
      avg ν (P.pairJ f) / 2 := by
  rw [A.selected_bracket d j f good _ (P.pairOnMarks f) ht]
  unfold avg
  rw [sum_div]
  refine sum_congr rfl fun w _ => ?_
  rw [mul_div_assoc]
  exact congrArg (ν w * ·) ((P.pair_push f hd w).1.symm.trans (P.pair_parent_cov f hs w))

theorem pair_Q (ht : t < Fintype.card S) (hd : P.PairDisjoint)
    {M : ℝ} (hM : 0 ≤ M) (hb : P.PairBound M) :
    (A.markedPairing d j ht).Q (A.markedScore d j (A.selectedScore d j good (P.pairScore f))) ≤
      M * avg ν (P.pairJ f) := by
  rw [A.selected_Q d j good _ (P.pairOnMarks f) ht]
  unfold avg
  rw [mul_sum]
  refine sum_le_sum fun w _ => ?_
  rw [mul_left_comm M]
  exact mul_le_mul_of_nonneg_left ((P.pair_push f hd w).2.trans (P.pair_parent_Q f hM hb w))
    (A.parentWeight_nonneg d j good w)

end Endpoint.History.Frame.Draws

namespace Endpoint.History.Frame

open JointReport

universe u

variable {V S : Type u} {C : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    [Fintype S] [DecidableEq S] {t : ℕ}
    (A : Frame V C) (d : C) (j : S ↪ V) (good : Record S V C t → Prop)
    {ρ : ℝ} (hρ : 0 < ρ) (hs : 9 * ρ ≤ 1 / 8) (c₁ : ℝ)
    (center : A.Chosen d j good → ℝ)
    (reg : A.Chosen d j good → (V → Option C) → Bool)

omit [Fintype S] [DecidableEq S] in
theorem eight_pairSymmetric : (A.eightDraws d j good hρ hs c₁ center reg).PairSymmetric :=
  fun w => categorical_swap ((A.endFrame d j w.val.1).original (j w.val.2.val)) hρ.le hs

omit [Fintype S] [DecidableEq S] in
theorem eight_pairDisjoint : (A.eightDraws d j good hρ hs c₁ center reg).PairDisjoint :=
  fun w u _ => (categorical_disjoint ((A.endFrame d j w.val.1).original (j w.val.2.val))
    hρ.le hs u).2 0 (by decide) 1 (by decide) (by decide)

end Endpoint.History.Frame
end
