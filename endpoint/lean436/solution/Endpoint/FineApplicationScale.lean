import Endpoint.PaletteFloorCoarse
import Endpoint.External.JointSupportDefs

/-! # Uniform scale choices for the support argument

First choose the fine attachment tolerance after the broad-column parameter.
The seed threshold is then chosen after that tolerance. Only the lower bound
on the palette size depends on all three choices.
-/

open Endpoint.External Endpoint.External.JointSupport
namespace Endpoint.PaletteFloor

noncomputable section

private def broad (b : ℝ) : ℝ := Real.exp (-16 * (10 / b + 2)) / 16
private def redrawRate (b : ℝ) : ℝ := broad b / (16 * (1 + kStar) * (1 + Bstar))
private def broadCost (b : ℝ) : ℝ := 8 / broad b ^ 3

private lemma broad_pos (b : ℝ) : 0 < broad b := by unfold broad; positivity

private lemma redrawRate_pos (b : ℝ) : 0 < redrawRate b := by
  have h := broad_pos b
  have hB : 0 < Bstar := by unfold Bstar wC; positivity
  unfold redrawRate
  positivity

private lemma broadCost_pos (b : ℝ) : 0 < broadCost b := by
  have h := broad_pos b
  unfold broadCost
  positivity

private lemma moment_pos : 0 < 2 * momentB 0 := by
  unfold momentB wC
  positivity

def fineMax (b : ℝ) : ℝ :=
  min coarse (min (broad b / 4 / (2 + (2 * wC + 2)))
    (min (redrawRate b / 4 * broad b)
      (broad b / 8 * broad b / (2 * momentB 0 * broadCost b))))

theorem fineMax_pos (b : ℝ) : 0 < fineMax b := by
  have h := broad_pos b
  have hr := redrawRate_pos b
  have hc := broadCost_pos b
  have hm := moment_pos
  have hw : 0 < wC := by unfold wC; norm_num
  exact lt_min coarse_pos (lt_min (by positivity)
    (lt_min (by positivity) (div_pos (by positivity) (mul_pos hm hc))))

theorem fineMax_le (b : ℝ) : fineMax b ≤ coarse := min_le_left _ _

def supportMin (b a t : ℝ) : ℝ :=
  max (max 1000 (4 / min (b * t ^ 2) (a / 8000000))) (8 / broad b)

def seedMax (a : ℝ) : ℝ :=
  min (a / 100) (Real.sqrt (a / 8000000 / (3 + 2 / a)))

variable {a b t : ℝ}

theorem seedMax_pos (ha : 0 < a) : 0 < seedMax a :=
  lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))

theorem seedMax_le (a : ℝ) : seedMax a ≤ a / 100 := min_le_left _ _

theorem seedBound (ha : 0 < a) (ht : 0 < t) (ht' : t ≤ seedMax a) :
    (3 + 2 / a) * t ^ 2 ≤ a / 8000000 := by
  have h := pow_le_pow_left₀ ht.le (ht'.trans (min_le_right _ _)) 2
  rw [Real.sq_sqrt (by positivity)] at h
  exact (le_div_iff₀' (by positivity)).mp h

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q : ℕ}

theorem supportScale (D : JointSupport.Data G q)
    (hb : D.b0 = b) (ha : D.F.η = a) (ht : D.F.χ = t^2)
    (hl : D.bL = a / 8000000) (ha' : a ≤ fineMax b)
    (hq : supportMin b a t ≤ q) : JointSupport.Scale D := by
  obtain ⟨⟨h₀,h₁⟩,h₂⟩ := show (1000 ≤ (q : ℝ) ∧ 4 / min (b * t ^ 2) (a / 8000000) ≤ q) ∧
      8 / broad b ≤ q by simpa only [supportMin, max_le_iff] using hq
  obtain ⟨_,he,hs,hm⟩ := show a ≤ coarse ∧ a ≤ broad b / 4 / (2 + (2 * wC + 2)) ∧
      a ≤ redrawRate b / 4 * broad b ∧
      a ≤ broad b / 8 * broad b / (2 * momentB 0 * broadCost b) by
    simpa only [fineMax, le_min_iff] using ha'
  have hf : D.aMin = min (b * t ^ 2) (a / 8000000) := by
    rw [JointSupport.Data.aMin, hb, ht, hl]
  have hβ : beta D = broad b := by rw [beta, L0, hb, broad]
  have hσ : sigma D = redrawRate b := by rw [sigma, hβ, redrawRate]
  have hD : D0 D = broadCost b := by rw [D0, hβ, broadCost]
  refine ⟨by exact_mod_cast h₀, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hf] at h₁
    exact (div_le_iff₀' D.aMin_pos).mp h₁
  · rw [hβ]
    exact (div_le_iff₀' (broad_pos b)).mp h₂
  · rw [hβ, ha]
    exact (le_div_iff₀' (by unfold wC; positivity)).mp he
  · rw [hβ, hσ, ha]
    exact (div_le_iff₀ (broad_pos b)).mpr hs
  · rw [hβ, hD, ha]
    exact (div_le_iff₀ (broad_pos b)).mpr
      ((le_div_iff₀' (mul_pos moment_pos (broadCost_pos b))).mp hm)

end
end Endpoint.PaletteFloor
