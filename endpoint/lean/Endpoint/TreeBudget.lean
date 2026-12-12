import Endpoint.TreeBudgetEight
import Endpoint.TreeBudgetEstSlope

/-! # The actual tree cost in the eight-mask reveal bound -/

open Finset ColoringFiveQuarters Endpoint.Order
open scoped Classical
noncomputable section

namespace Endpoint.History.Frame

open ReportLaw JointReport Thinning

universe u

variable {V S : Type u} {C : Type} [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] [Fintype S] [DecidableEq S] {t : ℕ}
    (A : Frame V C) (d : C) (j : S ↪ V) (good : Record S V C t → Prop)
    {ρ : ℝ} (hρ : 0 < ρ) (hs : 9 * ρ ≤ 1 / 8) (c₁ : ℝ)
    (center : A.Chosen d j good → ℝ)
    (reg : A.Chosen d j good → (V → Option C) → Bool)

local notation "q" => (Fintype.card C : ℝ)


omit [Fintype S] in
theorem eight_tree_budget (f : (V → C) → ℝ) {a : ℝ} {K : ℕ}
    (horig : ∀ k, A.original k = A.graph.neighborFinset k)
    (hmargin : ∀ k, (A.original k).card + 2 ≤ Fintype.card C)
    (hsel : ∀ h, good h → Small A.graph j (a * q) (selected h.1))
    (hreg : ∀ (w : A.Chosen d j good) (x : V → Option C), reg w x →
      4 * a * q ≤ ((Reports.legal (A.original (j w.val.2.val)) x).card : ℝ))
    (hc : 0 < c₁) (hsmall : c₁ ≤ ρ * (4*a) / 8)
    (hK : treeConstant c₁ ρ ≤ K) :
    (A.eightDraws d j good hρ hs c₁ center reg).TreeBudget f K := by
  apply A.eight_tree_of_passed d j good hρ hs c₁ center reg f horig hmargin hsel
    hreg hc hsmall hK
  intro w z he _ hn a₀ m hw
  let b := A.endFrame d j w.val.1
  let i := j w.val.2.val
  let D := categorical (b.original i) hρ.le hs
  have hL : 2 * (4 / ρ ^ 2 + 4 / ρ ^ 3) ≤ restrictedConstant ρ :=
    le_add_of_nonneg_left (by positivity)
  have h := A.child_estimates_max d j w.val.1 w.val.2 z hn D 8 a₀ m
    w.property.2.1 he (categorical_separated (b.original i) hρ.le hs) hw hρ
    (by linarith) (by positivity : 0 < c₁/2) (restrictedConstant_ge hρ) hL
    (filter_subset _ _) (fun k _ => D.subset _ k)
  simp only [div_mul_eq_mul_div] at h
  exact h

/-- Once the error on the exceptional region is bounded, both score costs
follow from the same choice of masks and regularity threshold. -/
theorem eight_score_of_error (f : (V → C) → ℝ) {a E : ℝ} {K : ℕ}
    (ht : t < Fintype.card S)
    (hg : good = fun h => Small A.graph j (a * q) (selected h.1))
    (horig : ∀ k, A.original k = A.graph.neighborFinset k)
    (hmargin : ∀ k, (A.original k).card + 2 ≤ Fintype.card C)
    (hreg : ∀ (w : A.Chosen d j good) (x : V → Option C), reg w x →
      4 * a * q ≤ ((Reports.legal (A.original (j w.val.2.val)) x).card : ℝ))
    (hc : 0 < c₁) (hsmall : c₁ ≤ ρ * (4*a) / 8)
    (hK : max (treeConstant c₁ ρ) (drawConstant c₁ ρ) ≤ K)
    (he : Masks.avg (A.parentWeight d j good) (fun w =>
        ((A.eightDraws d j good hρ hs c₁ center reg).raw f w).error) ≤
      K * (Fintype.card S : ℝ) * (A.varianceSeq d j f (t+1) / (t + 1 : ℝ) + E)) :
    Nonempty (A.ScoreBounds d j f ht a E (Fintype.card C) K) := by
  have hsel : ∀ h, good h → Small A.graph j (a * q) (selected h.1) := by
    rw [hg]
    exact fun _ h => h
  exact A.eight_score_bounds d j good hρ hs c₁ center reg f ht hg
    (A.eight_budget d j good hρ hs c₁ center reg horig hmargin hsel hreg hc hsmall
      (max_le_iff.mp hK).2)
    (A.eight_tree_budget d j good hρ hs c₁ center reg f horig hmargin hsel hreg hc hsmall
      (max_le_iff.mp hK).1) he

end Endpoint.History.Frame
