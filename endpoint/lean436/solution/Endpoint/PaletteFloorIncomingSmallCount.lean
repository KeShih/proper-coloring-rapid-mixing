import Endpoint.PaletteFloorRare

/-! # The rows occupied by heavy colors -/

open Finset ColoringFiveQuarters Endpoint.Release Endpoint.Link
open scoped Classical
namespace Endpoint.PaletteFloor

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset C) (Y : Finset V) (x : V → C)

/-- Every used nonheavy color has at least one row not counted on the left. -/
theorem heavy_rows_le_K :
    (Y.filter fun v => x v ∈ heavy P (exteriorList G P Y x)).card ≤
      K P (exteriorList G P Y x) (fun i : Y => x i.val) := by
  let L := exteriorList G P Y x
  let y := fun i : Y => x i.val
  have h : occupied y \ heavy P L ⊆ (Y.filter (fun v => x v ∉ heavy P L)).image x := by
    intro c hc
    obtain ⟨ho,nh⟩ := mem_sdiff.mp hc
    obtain ⟨v, _, rfl⟩ := mem_image.mp ho
    exact mem_image.mpr ⟨v.val, mem_filter.mpr ⟨v.property, nh⟩, rfl⟩
  have hc := (card_le_card h).trans card_image_le
  have he := K_occupied P L y
  rw [Fintype.card_coe] at he
  have ht := card_filter_add_card_filter_not (s := Y) (fun v => x v ∈ heavy P L)
  change (Y.filter fun v => x v ∈ heavy P L).card ≤ K P L y
  omega

theorem heavy_rows_card
    (hK : K P (exteriorList G P Y x) (fun i : Y => x i.val) ≤
      17 * (vacancies P (exteriorList G P Y x) (fun i : Y => x i.val)).card) :
    (Y.filter fun v => x v ∈ heavy P (exteriorList G P Y x)).card ≤
      17 * (vacancies P (exteriorList G P Y x) (fun i : Y => x i.val)).card :=
  (heavy_rows_le_K G P Y x).trans hK

end Endpoint.PaletteFloor
