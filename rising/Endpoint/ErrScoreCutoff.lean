import Endpoint.HistoryCovBounds
import Endpoint.ScoreExceptional

/-! # The exceptional cutoff as a score on marked children -/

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

variable {L : ∀ w : A.Chosen d j good, (P.raw f w).Lift ↥A.space}
    (b : ∀ w : A.Chosen d j good, Parent.Cutoff (L w))

/-- Only assignments on which the report passes need to agree. -/
def CutoffLocal : Prop :=
  ∀ (w : I) y (σ τ : ↥(B w.val.1).space),
    (P.raw f w).p σ y ≠ 0 → (P.raw f w).p τ y ≠ 0 →
    (∀ k, (B w.val.1).graph.Adj (j w.val.2.val) k → tests y k = .any →
      σ.val k = τ.val k) → (b w).π σ y = (b w).π τ y

def fits (w : I) (y : Index V C) (x : V → C) (σ : ↥(B w.val.1).space) : Prop :=
  (P.raw f w).p σ y ≠ 0 ∧ ∀ k, (B w.val.1).graph.Adj (j w.val.2.val) k →
    tests y k = .any → σ.val k = x k

def cutoffWeight (w : I) (y : Index V C) (x : V → C) : ℝ :=
  if h : ∃ σ, P.fits f w y x σ then
    (P.raw f w).t h.choose y * (b w).π h.choose y
  else 0

def cutoffScore (w : I) (y : Index V C) (x : V → C) : ℝ :=
  P.cutoffWeight f b w y x * (P.raw f w).e y

def cutoffPrice (w : I) (y : Index V C) (x : V → C) : ℝ :=
  P.cutoffWeight f b w y x * (P.raw f w).e y ^ 2

omit [Fintype S] [DecidableEq S] in
theorem cutoffWeight_bounds (w : I) (y : Index V C) (x : V → C) :
    0 ≤ P.cutoffWeight f b w y x ∧ P.cutoffWeight f b w y x ≤ 1 := by
  unfold cutoffWeight
  split
  · exact ⟨mul_nonneg ((P.raw f w).t_nonneg _ _) ((b w).lower _ _),
      mul_le_one₀ ((P.raw f w).t_le _ _) ((b w).lower _ _) ((b w).upper _ _)⟩
  exact ⟨le_rfl, zero_le_one⟩

omit [Fintype S] [DecidableEq S] in
theorem cutoff_local (w : I) (z : Index V C) (x y : V → C)
    (he : ∀ k, (B w.val.1).graph.Adj (j w.val.2.val) k → tests z k = .any → x k = y k) :
    P.cutoffScore f b w z x = P.cutoffScore f b w z y := by
  have hh : P.fits f w z x = P.fits f w z y := by
    funext σ
    apply propext
    exact and_congr_right fun _ =>
      ⟨fun h k ha ht => (h k ha ht).trans (he k ha ht),
       fun h k ha ht => (h k ha ht).trans (he k ha ht).symm⟩
  unfold cutoffScore cutoffWeight
  rw [hh]

omit [Fintype S] [DecidableEq S] in
theorem cutoffOnMarks : A.OnMarks d j good (P.cutoffScore f b) := by
  intro w y he hm
  funext x
  unfold cutoffScore cutoffWeight
  split
  · rename_i hy
    have ht : (P.raw f w).t hy.choose y = 0 :=
      A.ratio_zero_of_not_marked d j _ _ _ _ _ w.property.2.1 he hm
    rw [ht,zero_mul,zero_mul]
    rfl
  rw [zero_mul]
  rfl

omit [Fintype S] [DecidableEq S] in
theorem ratio_on_pass (w : I) (y : Index V C) (σ τ : ↥(B w.val.1).space)
    (hs : (P.raw f w).p σ y ≠ 0) (ht : (P.raw f w).p τ y ≠ 0) :
    (P.raw f w).t σ y = (P.raw f w).t τ y := by
  let b' := B w.val.1
  let i := j w.val.2.val
  have eq (x : ↥b'.space) (h : (P.raw f w).p x y ≠ 0) :
      (P.raw f w).t x y =
        Thinning.avg (b'.original i) P.ρ (fun T =>
          Thinning.restrictedWeight (b'.original i) P.ρ (b'.graph.neighborFinset i) T y) /
          weight (b'.original i) y := by
    have pass : ∀ k, (tests y k).check (slots (b'.memo i) b'.graph i x.val k) = true := by
      by_contra hn
      apply h
      change b'.likelihood i y x.val = 0
      rw [likelihood,chance_eq,ReportLaw.mass,if_neg hn,zero_div]
    exact (Thinning.restricted_ratios (b'.original i) P.ρ
      (slots (b'.memo i) b'.graph i x.val) _ ∅ y pass).2
  exact (eq σ hs).trans (eq τ ht).symm

omit [Fintype S] [DecidableEq S] in
theorem cutoff_eval (hl : P.CutoffLocal f b) (w : I) (y : Index V C)
    (σ : ↥(B w.val.1).space) (hs : (P.raw f w).p σ y ≠ 0) :
    P.cutoffWeight f b w y (outcome (j w.val.2.val) d (some y) σ.val) =
      (P.raw f w).t σ y * (b w).π σ y := by
  let x := outcome (j w.val.2.val) d (some y) σ.val
  have hf : P.fits f w y x σ := by
    refine ⟨hs,fun k ha _ => ?_⟩
    simp [x,outcome,Erasure.project,recolor,ha.ne.symm]
  have hh : ∃ τ, P.fits f w y x τ := ⟨σ,hf⟩
  rw [cutoffWeight,dif_pos hh]
  exact congrArg₂ (· * ·) (P.ratio_on_pass f w y hh.choose σ hh.choose_spec.1 hs)
    (hl w y hh.choose σ hh.choose_spec.1 hs fun k ha hk =>
      (hh.choose_spec.2 k ha hk).trans (hf.2 k ha hk).symm)

end Endpoint.History.Frame.Draws
end
