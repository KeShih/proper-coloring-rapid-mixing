import Endpoint.PaletteFloorSplit
import Endpoint.PaletteFloorAux

/-! # Separating sites with few singleton neighbors at the auxiliary scale -/

open Finset ColoringFiveQuarters Endpoint.Geometry
open scoped Classical
namespace Endpoint.PaletteFloor
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {q : ℕ} {I I' : Finset V} {t a b ζ : ℝ}

def sepScale (b : ℝ) := min (1 / 4000000) (b * (coarse / 100) ^ 2)

theorem sepScale_pos (hb : 0 < b) : 0 < sepScale b := by
  have := coarse_pos
  exact lt_min (by norm_num) (by positivity)

theorem varyingMass_mono {S T : Finset V} {g h : V → ℝ} {f : (V → ℕ) → ℝ}
    (hST : S ⊆ T) (hgh : ∀ s ∈ S, g s ≤ h s) :
    varyingMass G q S f g ≤ varyingMass G q T f h := by
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hST ?_)
  · refine sum_le_sum fun s hs => finE_mono _ fun x _ => ?_
    split
    · rename_i hu
      rw [if_pos (hu.trans (mul_le_mul_of_nonneg_right (hgh s hs) (Nat.cast_nonneg _)))]
    · split <;> positivity
  · exact fun s _ _ => finE_nonneg _ fun x _ => by split <;> positivity

/-- The auxiliary partition can have different island representatives.
Weak sites use its fixed floor, and strongly attached sites use their own gap. -/
theorem lowMass_split (hb : 0 < b) (hP : Partition G q t a I)
    (hP' : Partition G q (coarse / 100) coarse I') (hz : ζ ≤ 1 / 10)
    (hq : 1000 ≤ q) (ha : 0 < a) (ha' : a ≤ coarse) (f : (V → ℕ) → ℝ) :
    varyingMass G q ((leftover G q t a I).filter
      (fun s => degreeIn G (leftover G q t a I) s < ζ * q)) f
      (fun s => sepScale b * separation G q I t a s) ≤
    lowPaletteMass G q (leftover G q (coarse / 100) coarse I') f (b * (coarse / 100)^2 * q) +
      varyingMass G q (TwoHop.large G q I t a) f
        (fun s => (1 / 4000000) * separation G q I t a s) := by
  let S := (leftover G q t a I).filter (fun s => degreeIn G (leftover G q t a I) s < ζ * q)
  let W := S ∩ weak G q t a I
  have h₁ : W ⊆ leftover G q (coarse / 100) coarse I' := by
    intro s hs
    obtain ⟨hl, hw⟩ := mem_inter.mp hs
    exact low_auxiliary hP hP' hq (ha'.trans coarse_le) coarse_le hz hw (mem_filter.mp hl).2
  have h₂ : S \ W ⊆ TwoHop.large G q I t a := by
    intro s hs
    obtain ⟨hl, hw⟩ := mem_sdiff.mp hs
    exact mem_sdiff.mpr ⟨(mem_filter.mp hl).1, fun e => hw (mem_inter.mpr ⟨hl, e⟩)⟩
  unfold varyingMass
  rw [← sum_sdiff (show W ⊆ S from inter_subset_left), add_comm]
  refine add_le_add ?_ ?_
  · refine varyingMass_mono (h := fun _ => b * (coarse / 100) ^ 2) h₁ ?_
    intro s hs
    have hs' := (mem_filter.mp (mem_inter.mp hs).1).1
    have hsep := (separation_bounds hP ha (ha'.trans coarse_le) hq hs').2
    exact (mul_le_of_le_one_right (sepScale_pos hb).le hsep).trans (min_le_right _ _)
  · refine varyingMass_mono h₂ ?_
    intro s hs
    have hs' := (mem_sdiff.mp (h₂ hs)).1
    have hsep := (separation_bounds hP ha (ha'.trans coarse_le) hq hs').1
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)

end
end Endpoint.PaletteFloor
