import Endpoint.DrawEstimateScalar

/-! # The three bounds needed by the parent law -/

open Finset
open scoped Classical
noncomputable section

namespace Endpoint.JointReport.Draw
open ReportLaw Thinning Masks

variable {V C W : Type*} [DecidableEq V] [Fintype V] [Fintype C] [DecidableEq C]
  [Fintype W] {s : Finset V} {ρ : ℝ}
  (D : Draw s ρ W) (x : V → Option C) (r : Finset V)

local notation "q" => (Fintype.card C : ℝ)

/-- The marginal sixteenth moment suffices. The joint mask law need not
be independent. -/
def Concentrated (c T : ℝ) : Prop :=
  ∃ m : ℝ, c * q / 2 ≤ m ∧
    Thinning.avg s ρ (fun R => |(∑ y, restrictedMass s ρ x r R y) - m| ^ 16) ≤ T * q^12

def factorC (c ρ : ℝ) := productC c (1 + 2 / ρ ^ 2)
def correctionC (c T : ℝ) := 12 * residualC c T

theorem factorC_nonneg {c : ℝ} (hc : 0 < c) (ρ : ℝ) : 0 ≤ factorC c ρ := by
  unfold factorC productC
  positivity

theorem correctionC_nonneg {c T : ℝ} (hT : 0 ≤ T) : 0 ≤ correctionC c T := by
  unfold correctionC residualC
  positivity

theorem eight_bounds {c T : ℝ} {reg : Bool} (hc : 0 < c) (hT : 0 ≤ T)
    (hρ : 0 < ρ) (hρ' : ρ < 1) (hs : s.card + 2 ≤ Fintype.card C)
    (hQ : ∀ w, D.Q w ⊆ s) (hreg : reg → Concentrated (s := s) (ρ := ρ) x r c T) :
    D.Bounds x r (fun w => max (total (D.U x r w) 8) (c * q / 2)) 8 reg
      (factorC c ρ) (12 * q) (correctionC c T) := by
  have hcard : s.card ≤ Fintype.card C := by omega
  have hq : 1 ≤ q := by exact_mod_cast (show 1 ≤ Fintype.card C by omega)
  have hM (w : W) : (∑ y, D.M x w y) ≤ 12 * q := full_raw_bound s (D.Q w) x hcard (hQ w)
  refine ⟨hM, ?_, ?_⟩
  · intro w j hj
    exact bounded_product hc (zero_lt_one.trans_le hq) (by positivity : 0 ≤ 1 + 2 / ρ ^ 2)
      (hM w) (le_max_right _ _) hj
      (b := total (D.U x r w))
      (fun k => sum_nonneg fun y _ => D.U_nonneg x r hρ hρ' w k y)
      (fun k => restricted_raw_bound s _ x r hcard (D.subset w k) hρ hρ'.le)
  · intro hr
    obtain ⟨m, hm, ht⟩ := hreg hr
    have h := D.mean_eight x r hc (zero_lt_one.trans_le hq) hm ht
    refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 12 * q)).trans ?_
    have hu := one_le_u_base x r hρ hρ' hs
    have hpos : 0 < q := zero_lt_one.trans_le hq
    have hn : 0 ≤ residualC c T := by unfold residualC; positivity
    calc
      _ = correctionC c T * (q / q^4) := by unfold correctionC; ring
      _ ≤ correctionC c T * u s ρ x r base := by
        refine mul_le_mul_of_nonneg_left (le_trans ?_ hu) (correctionC_nonneg hT)
        exact div_le_one_of_le₀ (le_self_pow₀ hq (by decide)) (by positivity)

end Endpoint.JointReport.Draw
end
