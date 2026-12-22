import Endpoint.FineApplication
import Endpoint.FineApplicationScale

/-! # The two-scale palette law as input to the joint support bound -/

open Finset ColoringFiveQuarters Endpoint.Geometry Endpoint.External Endpoint.External.JointSupport
open scoped Classical
namespace Endpoint.PaletteFloor.Joint

noncomputable section
universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q : ℕ} {I : Finset V} {t a b : ℝ}
  (hJ : Joint G q t a I) (hdeg : ∀ v, G.degree v + 2 ≤ q)
  (ht : 0 < t) (ha : 0 < a) (ha' : a ≤ 1/2000) (hb : 0 < b)
  (hseed : (3 + 2/a) * t^2 ≤ a / 8000000) (ζ : ℝ)

def data : Data G q where
  F := hJ.fine hdeg ht ha ha'
  b0 := b
  bL := a/8000000
  c := sepScale b
  ζ := ζ
  b0_pos := hb
  bL_pos := by positivity
  c_pos := sepScale_pos hb
  hprime := hJ.fine_hprime hdeg ht ha ha'
  seed := hseed

local notation "D" => (data hJ hdeg ht ha ha' hb hseed ζ)

theorem data_scale (hsm : a ≤ fineMax b) (hq : supportMin b a t ≤ q) :
    JointSupport.Scale D := supportScale D rfl rfl rfl rfl hsm hq

theorem data_energy (hq : 1000 ≤ q) (f : (V → ℕ) → ℝ) :
    islandEnergy D f ≤ blockC.{u} * q ^ 80 *
      finInner (Ω G (unifList q)) f (Lop G (unifList q) f) :=
  hJ.fine_energy hdeg ht ha ha' hq f

theorem roundFloor_eq (s : V) : roundFloor D s = siteThreshold G q I t a b s * q := by
  simp only [roundFloor, Data.floor, data, fine_Hprime, siteThreshold]
  rfl

private theorem strict_mass (f : (V → ℕ) → ℝ) (s : V) (r : ℝ) :
    (∑ x : St G q with (palette G q x.val s : ℝ) < r, nu G q f x) ≤
      finE (Ω G (unifList q))
        (fun x => if (availCard G (unifList q) x s : ℝ) ≤ r then f x ^ 2 else 0) := by
  refine (nu_mass_eq f (fun x => (palette G q x s : ℝ) < r)).le.trans ?_
  refine finE_mono _ fun x _ => ?_
  unfold palette
  split
  · rename_i h
    rw [if_pos h.le, mul_one]
  · rw [mul_zero]
    split <;> positivity

theorem fail_le (f : (V → ℕ) → ℝ) :
    let S := leftover G q t a I
    (∑ s ∈ (D).F.S, failMass G q f (roundFloor D) s) + lowFail D f ≤
      varyingMass G q S f (siteThreshold G q I t a b) +
        varyingMass G q (S.filter (fun s => degreeIn G S s < ζ * q)) f
          (fun s => sepScale b * separation G q I t a s) := by
  intro S
  apply add_le_add
  · refine sum_le_sum fun s _ => ?_
    unfold failMass
    rw [roundFloor_eq]
    exact strict_mass f s _
  · simp only [lowFail, Data.low, data, fine_low, fine_gamma]
    exact sum_le_sum fun s _ => strict_mass f s _

end
end Endpoint.PaletteFloor.Joint
