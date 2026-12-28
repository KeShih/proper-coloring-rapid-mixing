import Proofs.PertCmp
import Proofs.RRCrit

/-! The local hypotheses of the restriction criterion for weighted list Potts laws with
overlapping perturbations, and Proposition C.1. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset Function
namespace Forest.Pert

open Forest.RR
open Forest.Low (op redraw_nn redraw_row)

variable {n q : ℕ}

theorem vr_scale {X : Type} [Fintype X] (c : ℝ) (w f : X → ℝ) :
    vr (fun x => w x / c) f = vr w f / c := by
  unfold vr
  have e : ∀ g : X → ℝ, ∑ x, w x / c * g x = (∑ x, w x * g x) / c := fun g => by
    rw [sum_div]; exact sum_congr rfl fun x _ => by ring
  rw [e, e, ← sum_div]
  by_cases hc : c = 0
  · simp [hc]
  · by_cases hw : ∑ x, w x = 0
    · simp [hw]
    · field_simp

/-- Conditional laws and pinned weights have the same variances. -/
theorem var_redraw {W : Weight n q} (hW : ∀ x, 0 ≤ W x) (U : Finset (Fin n)) {x : Coloring n q}
    (hx : 0 < W x) (f : Weight n q) :
    var (redraw W U x) f = vr (pin W U x) f / mass (pin W U x) := by
  have hs : ∀ y, agreeOff U x y ↔ agreeOff U y x := fun y => ⟨agree_symm, agree_symm⟩
  have e : redraw W U x = fun y => pin W U x y / mass (pin W U x) := by
    funext y
    unfold redraw pin mass
    simp only [hs]
    by_cases hy : agreeOff U y x
    · rw [if_pos hy, if_pos hy]
    · rw [if_neg hy, if_neg hy, zero_div]
  have h1 : mass (redraw W U x) = 1 := redraw_row hW U hx
  rw [var_eq (redraw_nn hW U x), h1, div_one, e, vr_scale]

namespace Good
variable {A : ListModel n q} {B : Perturb n q} {S ζ η : ℝ} (h : Good A B S ζ η)
include h

theorem si (hNL : Forest.NonlinearGeneral) (U : Finset (Fin n)) (x : Coloring n q)
    (hx : 0 < B.tilt A.weight x) (u : Fin n → Fin q → ℝ) :
    var (redraw (B.tilt A.weight) U x) (fun y => ∑ i ∈ U, u i (y i)) ≤
      2 * (1 + 1/ζ) * ∑ i ∈ U, var (redraw (B.tilt A.weight) U x) (fun y => u i (y i)) := by
  have hW := h.weight_nn
  have hAx : 0 < A.weight x := lt_of_le_of_ne (Pert.weight_nn h.data x) fun hc => by
    rw [Perturb.tilt, ← hc, zero_mul] at hx; exact lt_irrefl _ hx
  have hp := pin_nn hW U x
  let u' : Fin n → Fin q → ℝ := fun i a => if i ∈ U then u i a else 0
  have key := h.visible hNL U hAx u'
  have e1 : (fun y : Coloring n q => ∑ i, u' i (y i)) = fun y => ∑ i ∈ U, u i (y i) := by
    funext y
    simp only [u', sum_ite_mem, univ_inter]
  have e2 : ∑ i, 2 * (1 + 1/ζ) * vr (pin (B.tilt A.weight) U x) (fun y => u' i (y i)) =
      2 * (1 + 1/ζ) * ∑ i ∈ U, vr (pin (B.tilt A.weight) U x) (fun y => u i (y i)) := by
    rw [mul_sum, ← sum_subset (subset_univ U)]
    · exact sum_congr rfl fun i hi => by simp only [u', hi, if_true]
    · intro i _ hi
      simp only [u', hi, if_false]
      rw [vr_const hp, mul_zero]
  rw [e1, e2] at key
  simp only [var_redraw hW U hx]
  rw [← sum_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right key (pin_mass hW U hx).le

/-- The hypotheses of the restriction criterion, with constants from ζ and η only. -/
theorem isLocal (hNL : Forest.NonlinearGeneral) :
    Local (B.tilt A.weight) (Jf A B S) (2 * (1 + 1/ζ)) ((1 + 1/ζ) / b₀ ζ η)
      (b₀ ζ η / (1 + 1/ζ)) (1/ζ) where
  nn := h.weight_nn
  pos := h.mass_pos
  si := h.si hNL
  dom := fun U x y hx hy hxy _ hi a => h.dom U x y hx hy hxy hi a
  cmp := fun F j hj hF x y hx hy hxy a => h.cmp F j hF hj x y hx hy hxy a
  low := fun U x hx _ hi c a => h.low U x hx hi c a
  jnn := h.Jf_nn
  jsymm := h.Jf_symm
  jrow := h.Jf_row

end Good

theorem b₀_le {ζ η : ℝ} (hζ : 0 < ζ) (hη : 0 < η) : b₀ ζ η ≤ 1 := by
  have : Real.exp (-(1/(ζ*η))) ≤ 1 := Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (one_div_nonneg.mpr (mul_pos hζ hη).le))
  unfold b₀; linarith

/-- One constant for all systems with the same ζ and η. -/
theorem uniform (hNL : Forest.NonlinearGeneral) (hC : Forest.RR.Criterion) {ζ η : ℝ}
    (hζ : 0 < ζ) (hη : 0 < η) : ∃ C : ℝ, 0 < C ∧
      ∀ (n q : ℕ) (A : ListModel n q) (B : Perturb n q) (S : ℝ), Good A B S ζ η →
        0 < mass (B.tilt A.weight) ∧ pinnedBounds (B.tilt A.weight) C := by
  have h1 : 0 < 1/ζ := one_div_pos.mpr hζ
  have hb := b₀_pos ζ η
  have hb1 := b₀_le hζ hη
  obtain ⟨C, hC0, hC1⟩ := hC (2 * (1 + 1/ζ)) ((1 + 1/ζ) / b₀ ζ η) (b₀ ζ η / (1 + 1/ζ)) (1/ζ)
    (by linarith) (by rw [le_div_iff₀ hb]; linarith) (by positivity)
    (by rw [div_le_one (by linarith)]; linarith) h1.le
  exact ⟨C, hC0, fun n q A B S hG => ⟨hG.mass_pos, hC1 n q _ _ (hG.isLocal hNL)⟩⟩

/-- Proposition C.1. -/
theorem c1_of (hNL : Forest.NonlinearGeneral) (hC : Forest.RR.Criterion) :
    Forest.WeightedPerturbations := by
  intro ζ η hζ hη hη1
  obtain ⟨C, hC0, hC1⟩ := uniform hNL hC hζ hη
  refine ⟨C, hC0, fun n q hn A B hA hB => ?_⟩
  intro d S D hS hD hE
  have hfin : (Set.range fun i => A.activity i - d i).Finite := Set.finite_range _
  have hfin' : (Set.range d).Finite := Set.finite_range _
  refine hC1 n q A B S ⟨hA, hB, hS, hζ, hη, hη1, fun i => csInf_le hfin.bddBelow ⟨i, rfl⟩,
    fun i => ?_, fun i j hij => ?_⟩
  · exact (mul_le_mul_of_nonneg_left (le_csSup hfin'.bddAbove ⟨i, rfl⟩) hζ.le).trans hD
  · rcases lt_or_gt_of_ne hij.ne with hlt | hlt
    · exact hE (i,j) (by simp [edges, hlt, hij])
    · rw [(hA.2 i j hij).1]
      exact hE (j,i) (by simp [edges, hlt, hij.symm])

end Forest.Pert
