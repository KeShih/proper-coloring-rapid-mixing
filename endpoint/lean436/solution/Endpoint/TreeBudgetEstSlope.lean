import Endpoint.TreeBudgetEst
import Endpoint.TreeBudgetEstRestricted
import Endpoint.TreeBudgetEstScalar
import Endpoint.DrawEstimateRaw

/-! # Tree bounds for a truncated denominator -/

open Finset ColoringFiveQuarters Endpoint.Pinning
open scoped Classical
noncomputable section

namespace Endpoint.History.Frame

open ReportLaw JointReport ScoreSlots

variable {V C S W : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    [Fintype W] {t : ℕ} (A : Frame V C) (d : C) (j : S ↪ V)
    (h : Record S V C t) (i : Free h) (z : Index V C)

local notation "B" => (endFrame A d j h)
local notation "r" => (SimpleGraph.neighborFinset (Frame.graph B) (j i.val))
local notation "k" => (snoc h i (some z))
local notation "s" => (original B (j i.val))
local notation "v₀" => (memo B (j i.val))
local notation "X" => (childSpace A d j k)
local notation "x" => (childSlots A d j h i z)
local notation "q" => (Fintype.card C : ℝ)
variable (hn : (A.childSpace d j (snoc h i (some z))).Nonempty) {ρ : ℝ}
    (D : Draw ((A.endFrame d j h).original (j i.val)) ρ W)

local notation "M₀" => (childMoves A d j k hn)

open Masks

theorem child_estimates_max (n : ℕ) (σ₀ : ↥X) (w : W × Fin n)
    (hmass : 0 < A.mass d (schedule j h) h.2)
    (he : (B).eventMass (j i.val) (some z) ≠ 0)
    (hsep : D.Separated n)
    (hw : D.mix r z (x σ₀) n w ≠ 0)
    (hrho : 0 < ρ) (hrho' : ρ < 1)
    {a L : ℝ} (ha : 0 < a) (hL : 1 + 2 / ρ ^ 2 ≤ L)
    (hL' : 2 * (4 / ρ ^ 2 + 4 / ρ ^ 3) ≤ L)
    (hQ : D.Q w.1 ⊆ s) (hR : ∀ m ≤ n, D.R w.1 m ⊆ s) :
    (M₀).Estimates (D.full x w.1) ScoreSlots.length
      (D.mult x r (fun τ b => max (total (D.U (x τ) r b) n) (a * q)) n w) q 304
      ((multiplierConst a L n / q)^2) ((multiplierConst a L n / q^2)^2) := by
  have hL0 : 0 ≤ L := le_trans (by positivity) hL
  have hq : 0 < q := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨d⟩)
  let u (τ : ↥X) := D.U (x τ) r w.1
  have hu (τ : ↥X) (m : ℕ) (hm : m ≤ n) :
      0 ≤ total (u τ) m ∧ total (u τ) m ≤ L * q := by
    refine ⟨sum_nonneg (fun y _ => D.U_nonneg (x τ) r hrho hrho' _ _ y), ?_⟩
    exact (Thinning.restricted_raw_bound s (D.R w.1 m) (x τ) r
      ((B).slack (j i.val)).le (hR m hm) hrho hrho'.le).trans
        (mul_le_mul_of_nonneg_right hL hq.le)
  refine A.child_estimates d j h i z hn D
    (fun u b => max (total (D.U u r b) n) (a * q)) n σ₀ w hmass he hsep hw le_rfl ?_ ?_ ?_
  · intro τ
    exact (Thinning.full_raw_bound s (D.Q w.1) (x τ) ((B).slack (j i.val)).le hQ).trans
      (mul_le_mul_of_nonneg_right (by norm_num) hq.le)
  · intro τ
    have hv := (multiplier_bounds (u τ) (u τ) ha hL0 hq (le_refl (0 : ℝ))
      w.2.isLt (hu τ) (hu τ) (by simp)).1
    exact (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) hv 2)
  · intro τ y hy
    let τ' := (M₀).flip τ y
    have hd (m : ℕ) (hm : m < w.2.val ∨ m = n) :
        |total (u τ') m - total (u τ) m| ≤ L * (M₀).k τ y := by
      obtain ⟨_, hn', hpre⟩ := hsep w.1 (D.mix_positive hw) w.2.val w.2.isLt
      let R := D.R w.1 m
      have hm' : m ≤ n := by omega
      have hdr : Disjoint R (D.R w.1 w.2) := by
        rcases hm with hm | rfl
        · exact hpre m hm
        · exact hn'
      have hqv := D.mix_untested hw hdr
      have happ : ∀ v, v ∉ r → x τ' v = x τ v := by
        intro v hv
        simp only [SimpleGraph.mem_neighborFinset] at hv
        simp [childSlots, slots, hv]
      have hsub : ((R ∩ r).filter fun v => x τ' v ≠ x τ v) ⊆ changed (R ∩ r) τ.val y := by
        intro v hv
        obtain ⟨hv, hne⟩ := mem_filter.mp hv
        refine mem_filter.mpr ⟨hv, fun e => hne ?_⟩
        simp [childSlots,slots,τ',A.childMoves_flip d j k hn τ y hy,e]
      refine (Thinning.restricted_variation s r R (x τ') (x τ) (hR m hm') hrho
        hrho'.le happ).trans ?_
      exact mul_le_mul hL' ((Nat.cast_le.mpr (card_le_card hsub)).trans
        (A.changed_read_le d j h i z hmass he R hqv τ.val y)) (Nat.cast_nonneg _) hL0
    have hΔ := (multiplier_bounds (u τ') (u τ) ha hL0 hq
      ((M₀).nonneg τ y) w.2.isLt (hu τ') (hu τ) hd).2
    exact (sq_abs _).symm.le.trans ((pow_le_pow_left₀ (abs_nonneg _) hΔ 2).trans_eq
      (mul_pow _ _ _))

end Endpoint.History.Frame
