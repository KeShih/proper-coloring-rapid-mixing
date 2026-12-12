import Endpoint.FineApplicationBound
import Endpoint.SweepClose
import Endpoint.SweepUnion

/-! # Uniform bounds for the actual joint support error -/

open Finset ColoringFiveQuarters Endpoint.Geometry Endpoint.External
  Endpoint.External.JointSupport Endpoint.PaletteFloor
open scoped Classical
noncomputable section

namespace Endpoint.Sweep
universe u

variable {a η b C K κ t ζ : ℝ}

def cleanProb (b : ℝ) := Real.exp (-16 * (10 / b + 2)) / 16
def biasRate (b : ℝ) := cleanProb b / (16 * (1 + kStar) * (1 + Bstar))

theorem cleanProb_pos (b : ℝ) : 0 < cleanProb b := by unfold cleanProb; positivity
theorem biasRate_pos (b : ℝ) : 0 < biasRate b := by
  have h₁ := cleanProb_pos b
  have h₂ : 0 < Bstar := by unfold Bstar wC; positivity
  unfold biasRate
  positivity

def expConstant (b η t : ℝ) : ℝ :=
  max (8 / cleanProb b ^ 3 * momentB 1) (2 * (Real.exp 1 - 1) *
    max (2 / (sepScale b * η)) (1 / min (b * t ^ 2) (η / 8000000)))

theorem expConstant_nonneg (b η t : ℝ) : 0 ≤ expConstant b η t := by
  unfold expConstant
  refine le_trans ?_ (le_max_left _ _)
  exact mul_nonneg (div_nonneg (by norm_num) (pow_nonneg (cleanProb_pos b).le _))
    (momentB_nonneg _)

section
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q : ℕ} {I : Finset V}

lemma fail_sum_le (D : Data G q) (f : (V → ℕ) → ℝ) :
    (∑ s ∈ D.F.S, failMass G q f (roundFloor D) s) ≤ errBound D f := by
  have h : (∑ s ∈ D.F.S, failMass G q f (roundFloor D) s) ≤ sweepErr D f :=
    sum_le_sum fun s _ => le_add_of_nonneg_left (by positivity)
  have hpos : 0 ≤ sweepErr D f :=
    (sum_nonneg (fun s _ => sum_nonneg (fun x _ => nu_nonneg f x))).trans h
  refine h.trans (le_trans (le_mul_of_one_le_left hpos (by simp : 1 ≤ (rounds D : ℝ) + 1)) ?_)
  exact (le_add_of_nonneg_right (by positivity : 0 ≤ (rounds D : ℝ) *
    (4 * Real.sqrt (islandEnergy D f)))).trans (le_add_of_nonneg_right
      (sum_nonneg (fun _ _ => sum_nonneg (fun x _ => nu_nonneg f x))))

theorem actual_error_eq (hJ : Joint G q t η I) (hdeg : ∀ v, G.degree v + 2 ≤ q)
    (ht : 0 < t) (ha : 0 < η) (ha' : η ≤ 1/2000) (hb : 0 < b)
    (hseed : (3 + 2/η) * t^2 ≤ η / 8000000) (ζ : ℝ) (f : (V → ℕ) → ℝ) :
    let D := hJ.data hdeg ht ha ha' hb hseed ζ
    let S := leftover G q t η I
    let low := S.filter (fun s => degreeIn G S s < ζ * q)
    errBound D f = Close.precisionError G q f S low (fun s => siteThreshold G q I t η b s * q)
      (fun s => sepScale b * separation G q I t η s * q) D.F.Y (rounds D) := by
  intro D S low
  have eq : roundFloor D = fun s => siteThreshold G q I t η b s * q :=
    funext (hJ.roundFloor_eq hdeg ht ha ha' hb hseed ζ)
  unfold errBound sweepErr
  rw [eq]
  have he : lowFail D f = ∑ s ∈ low, Close.floorMass G q f
      (fun s => sepScale b * separation G q I t η s * q) s := by
    simp only [D,lowFail, Data.low, Joint.data, Joint.fine_low, Joint.fine_gamma]
    rfl
  rw [he]
  rfl

end

theorem error_precision (h : Coefficients C b K κ)
    (hη : 0 < η) (hη' : η ≤ fineMax b) (ht : 0 < t)
    (ht' : t ≤ seedMax η) (hz : ζ ≤ 1/10) (r : ℕ) :
    ∃ K₀ J : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ)
      (hdeg : ∀ v, G.degree v + 2 ≤ q),
      (K₀ : ℝ) * Real.log (Fintype.card V + (1 : ℝ)) ≤ q → q ≤ 2 * Fintype.card V →
      ∀ (I : Finset V) (hJ : Joint G q t η I),
      let D := hJ.data hdeg ht hη (hη'.trans ((fineMax_le b).trans coarse_le))
        h.base.threshold (seedBound hη ht ht') ζ
      JointSupport.Scale D ∧
      ∀ f : (V → ℕ) → ℝ, finNormSq (Ω G (unifList q)) f = 1 →
      finInner (Ω G (unifList q)) f (Lop G (unifList q) f) ≤
        1 / ((Fintype.card V : ℝ) + 1)^J →
      errBound D f ≤ 1 / ((Fintype.card V : ℝ) + 1)^r := by
  have hc := hη'.trans (fineMax_le b)
  obtain ⟨K₁,J₁,h₁⟩ := Close.two_scale_precision.{u} h hη hc ht
    (ht'.trans (seedMax_le η)) hz (cleanProb_pos b) (biasRate_pos b).le r
  obtain ⟨K₂,_,h₂⟩ := support_inputs.{u} h hη hη' ht ht' hz r
  refine ⟨K₁ + K₂,J₁,?_⟩
  intro V _ _ _ G _ q hdeg hlo hhi I hJ D
  have hL (k : ℕ) (hk : k ≤ K₁ + K₂) :
      (k : ℝ) * Real.log (Fintype.card V + (1 : ℝ)) ≤ q :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hk)
      (Real.log_nonneg (by simp))).trans hlo
  refine ⟨(h₂ V G q hdeg (hL K₂ (by omega)) hhi I hJ).1, ?_⟩
  intro f hf hD
  refine (actual_error_eq hJ hdeg ht hη (hc.trans coarse_le) h.base.threshold
    (seedBound hη ht ht') ζ f).trans_le ?_
  exact h₁ V G q hdeg (hL K₁ (by omega)) hhi I hJ.1 hJ.2.1 hJ.2.2.2.2.1
    D.F.N D.F.Y D.F.disjoint D.F.dense f hf hD

end Endpoint.Sweep
