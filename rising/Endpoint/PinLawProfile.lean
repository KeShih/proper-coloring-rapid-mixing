import Endpoint.PinLaw
import Endpoint.SpareTailAccepted

/-! # The terminal pin law on accepted histories -/

open Finset ColoringFiveQuarters
open scoped Classical
noncomputable section

namespace Endpoint.History.Frame

variable {V C S : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  [Fintype S] [DecidableEq S] (A : Frame V C) (d : C) (j : S ↪ V)
  (F : (V → C) → ℝ) (D : ℝ) (H : Finset V) (b : ℝ) (n k₀ : ℕ)

def pinSpace {t : ℕ} (h : Record S V C t) (z : PinLaw.Pin V C) : Finset (V → C) :=
  PinLaw.space (A.endFrame d j h).graph (A.endFrame d j h).palette z

local notation "P" => (A.acceptedProfile d j F D H b n)

def pinMass (h : Record S V C n) (z : PinLaw.Pin V C) : ℝ :=
  (P).μ h * PinLaw.prob (A.endFrame d j h).graph (A.endFrame d j h).palette
    (A.pinCandidates d j H h) k₀ z

theorem pinMass_nonneg (h : Record S V C n) (z : PinLaw.Pin V C) :
    0 ≤ A.pinMass d j F D H b n k₀ h z :=
  mul_nonneg (A.acceptedProfile_mass d j F D H b n h) (PinLaw.prob_nonneg ..)

theorem pinMass_sum (h : Record S V C n) :
    ∑ z, A.pinMass d j F D H b n k₀ h z = (P).μ h := by
  unfold pinMass
  rw [← mul_sum]
  rcases (A.endFrame d j h).space.eq_empty_or_nonempty with he | he
  · have hm : A.mass d (schedule j h) h.2 = 0 := by
      simp [history_mass, show (A.finish d (schedule j h) h.2).space = ∅ from he]
    simp [acceptedProfile,ord,hm]
  · rw [PinLaw.sum_prob _ _ _ _ he,mul_one]

theorem pinMass_variance (h : Record S V C n) :
    (P).μ h * (P).W h (min ((P).count h) k₀) =
      ∑ z, A.pinMass d j F D H b n k₀ h z *
        finVar (A.pinSpace d j h z) (A.endMean d j F h) := by
  simp only [pinMass,pinSpace,mul_assoc,← mul_sum,← PinLaw.variance]
  by_cases ha : A.accept d j D H b n h
  · simp only [acceptedProfile,if_pos ha,pinVariance,TruePin.remaining]
    rw [show (A.pinCandidates d j H h).card - min (A.pinCandidates d j H h).card k₀ =
      (A.pinCandidates d j H h).card - k₀ by omega]
  · simp [acceptedProfile,ha]

theorem pinMass_conditional (h : Record S V C n) (z : PinLaw.Pin V C)
    (g : (V → C) → ℝ) :
    (P).μ h * finE (A.endFrame d j h).space
      (fun x => PinLaw.kernel (A.pinCandidates d j H h) k₀ x z * g x) =
      A.pinMass d j F D H b n k₀ h z * finE (A.pinSpace d j h z) g := by
  rw [space, PinLaw.kernel_given, pinMass, pinSpace, mul_assoc]

end Endpoint.History.Frame
