import Endpoint.Thinning
import Endpoint.Masks

/-! # Masked scores on the actual erasure experiment

The algebra in §8.1 uses only marginal mask laws. We prove support,
reconstruction and the correction identity for the concrete reports.
-/

open Finset

noncomputable section

namespace Endpoint.JointReport

open ReportLaw Thinning

variable {V C W : Type*} [DecidableEq V] [Fintype V] [Fintype C] [DecidableEq C]
  [Fintype W] {s : Finset V} {ρ : ℝ}

/-- The full mask and each restricted mask have the indicated product
distribution. Their joint law can enforce disjointness. -/
structure Draw (s : Finset V) (ρ : ℝ) (W : Type*) [Fintype W] where
  μ : W → ℝ
  Q : W → Finset V
  R : W → ℕ → Finset V
  nonneg : ∀ w, 0 ≤ μ w
  subset : ∀ w j, R w j ⊆ s
  full_marginal : ∀ f, Masks.avg μ (fun w => f (Q w)) = Thinning.avg s (7/8) f
  restricted_marginal : ∀ j f, Masks.avg μ (fun w => f (R w j)) = Thinning.avg s ρ f

namespace Draw

variable (D : Draw s ρ W) (x : V → Option C) (realSlots : Finset V)

def M (w : W) (y : Index V C) := fullMass s (7/8) x (D.Q w) y
def U (w : W) (j : ℕ) (y : Index V C) := restrictedMass s ρ x realSlots (D.R w j) y

omit [Fintype V] in
lemma normalized : ∑ w, D.μ w = 1 := by
  simpa [Masks.avg,avg_const] using D.full_marginal (fun _ => 1)

lemma full_avg (y : Index V C) : Masks.avg D.μ (fun w => D.M x w y) = mass s x y :=
  (D.full_marginal (fun Q => fullMass s (7/8) x Q y)).trans (full_representation s x y)

lemma restricted_avg (j : ℕ) (y : Index V C) :
    Masks.avg D.μ (fun w => D.U x realSlots w j y) = u s ρ x realSlots y :=
  D.restricted_marginal j (fun R => restrictedMass s ρ x realSlots R y)

lemma ratio_avg (j : ℕ) (y : Index V C) :
    Masks.avg D.μ (fun w => D.U x realSlots w j y / mass s x y) =
      u s ρ x realSlots y / mass s x y := by
  rw [← D.restricted_avg x realSlots j]
  simp only [Masks.avg, sum_div, mul_div_assoc]

lemma M_nonneg (w : W) (y : Index V C) : 0 ≤ D.M x w y := by
  unfold M fullMass
  split
  · exact fullWeight_nonneg _ _ (by norm_num) _ _
  · exact le_rfl

lemma U_nonneg (hρ : 0 < ρ) (hρ' : ρ < 1) (w : W) (j : ℕ) (y : Index V C) :
    0 ≤ D.U x realSlots w j y := by
  unfold U restrictedMass
  split
  · exact (restrictedWeight_bounds s ρ realSlots hρ hρ'.le _ _).1
  · exact le_rfl

lemma U_support (hρ : 0 < ρ) (hρ' : ρ < 1) (w : W) (j : ℕ) (y : Index V C)
    (h : u s ρ x realSlots y = 0) : D.U x realSlots w j y = 0 := by
  have hn (R : Finset V) (_ : R ∈ s.powerset) :
      0 ≤ prob s ρ R * restrictedMass s ρ x realSlots R y := by
    apply mul_nonneg (prob_nonneg s ρ hρ.le hρ'.le R)
    unfold restrictedMass
    split
    · exact (restrictedWeight_bounds s ρ realSlots hρ hρ'.le _ _).1
    · exact le_rfl
  have hz := (sum_eq_zero_iff_of_nonneg hn).mp h (D.R w j) (mem_powerset.mpr (D.subset w j))
  have hp : 0 < prob s ρ (D.R w j) :=
    mul_pos (pow_pos hρ _) (pow_pos (sub_pos.mpr hρ') _)
  exact (mul_eq_zero.mp hz).resolve_left hp.ne'

lemma U_mass_support (hρ : 0 < ρ) (hρ' : ρ < 1) (w : W) (j : ℕ) (y : Index V C)
    (h : mass s x y = 0) : D.U x realSlots w j y = 0 := by
  obtain ⟨hl, hu⟩ := restricted_bounds s ρ x realSlots hρ hρ'.le y
  exact D.U_support x realSlots hρ hρ' w j y (le_antisymm (hu.trans_eq h) hl)

def K (g : Index V C → ℝ) (Z : W → ℝ) (n : ℕ) : Index V C → ℝ :=
  Masks.score D.μ (mass s x) g (D.M x) (D.U x realSlots) Z n

/-- The telescoping identity in (38), before normalization by availability. -/
theorem reconstruction (hρ : 0 < ρ) (hρ' : ρ < 1) (g : Index V C → ℝ)
    (Z : W → ℝ) (n : ℕ) :
    Masks.avg (mass s x) g - Masks.avg (mass s x) (D.K x realSlots g Z n) =
      Masks.avg D.μ (fun w => Masks.avg (D.M x w) g *
        Masks.remainder (Masks.total (D.U x realSlots w)) (Z w) n) :=
  Masks.reconstruction _ _ _ _ _ _ _ (D.full_avg x) (D.U_mass_support x realSlots hρ hρ')

end Draw

end Endpoint.JointReport
