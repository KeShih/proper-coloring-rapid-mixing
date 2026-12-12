import Endpoint.PaletteFloorCoarse
import Endpoint.PaletteFloorStrong

/-! # Separating weak and strongly attached singleton sites -/

open Finset ColoringFiveQuarters Endpoint.Geometry
open scoped Classical
namespace Endpoint.PaletteFloor
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ)

/-- Weighted palette failure summed over sites with individual thresholds. -/
def varyingMass (S : Finset V) (f : (V → ℕ) → ℝ) (g : V → ℝ) : ℝ :=
  ∑ s ∈ S, finE (Ω G (unifList q)) (fun x =>
    if (availCard G (unifList q) x s : ℝ) ≤ g s * q then f x ^ 2 else 0)

def siteThreshold (I : Finset V) (t a b : ℝ) (s : V) : ℝ :=
  if s ∈ weak G q t a I then b * t ^ 2 else a / 8000000

variable {G q} {I : Finset V} {t a b : ℝ} {f : (V → ℕ) → ℝ}

private theorem threshold_mono {u v : ℝ} (h : u ≤ v) (s : V) :
    finE (Ω G (unifList q)) (fun x =>
      if (availCard G (unifList q) x s : ℝ) ≤ u * q then f x ^ 2 else 0) ≤
    finE (Ω G (unifList q)) (fun x =>
      if (availCard G (unifList q) x s : ℝ) ≤ v * q then f x ^ 2 else 0) := by
  refine finE_mono _ fun x _ => ?_
  split
  · rename_i hu
    rw [if_pos (hu.trans (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)))]
  · split <;> positivity

theorem first_split (hP : Partition G q t a I)
    (hweak : weak G q t a I ⊆ leftover G q t coarse I)
    (ha : 0 < a) (ha' : a ≤ 1 / 2000) (hq : 1000 ≤ q) :
    varyingMass G q (leftover G q t a I) f (siteThreshold G q I t a b) ≤
      lowPaletteMass G q (leftover G q t coarse I) f (b * t ^ 2 * q) +
      varyingMass G q (TwoHop.large G q I t a) f
        (fun s => 1 / 4000000 * separation G q I t a s) := by
  have hsub : weak G q t a I ⊆ leftover G q t a I := filter_subset _ _
  unfold varyingMass
  rw [← sum_sdiff hsub, add_comm]
  refine add_le_add ?_ ?_
  · apply le_trans _ (sum_le_sum_of_subset_of_nonneg hweak ?_)
    · refine sum_le_sum fun s hs => ?_
      simp only [siteThreshold, if_pos hs, le_refl]
    · exact fun s _ _ => finE_nonneg _ fun x _ => by split <;> positivity
  · refine sum_le_sum fun s hs => threshold_mono ?_ s
    obtain ⟨hs, hw⟩ := mem_sdiff.mp hs
    rw [siteThreshold, if_neg hw]
    linarith only [(separation_bounds hP ha ha' hq hs).1]

theorem uniform_le :
    lowPaletteMass G q (leftover G q t a I) f (min (b * t ^ 2) (a / 8000000) * q) ≤
      varyingMass G q (leftover G q t a I) f (siteThreshold G q I t a b) := by
  refine sum_le_sum fun s _ => threshold_mono ?_ s
  unfold siteThreshold
  split
  · exact min_le_left _ _
  · exact min_le_right _ _

end
end Endpoint.PaletteFloor
