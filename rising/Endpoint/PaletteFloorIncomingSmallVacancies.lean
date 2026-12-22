import Endpoint.PaletteFloorIncomingSmallCount
import Endpoint.PaletteFloorTotals

/-! # Vacant light colors and available palettes -/

open Finset ColoringFiveQuarters Endpoint.Release Endpoint.Link
open scoped Classical
namespace Endpoint.PaletteFloor
noncomputable section

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : Finset C} {Y : Finset V}
    {d : ℕ} (hd : Near G P Y d) (x : V → C)

local notation "L" => (exteriorList G P Y x)
local notation "U" => (vacancies P (exteriorList G P Y x) (x ∘ Subtype.val))
local notation "A" => (avail G (fun _ => P) x)

include hd

private theorem vacancy_count (c : C) (hc : c ∈ U) :
    P.card ≤ 3 * (Y.filter fun v => c ∈ A v).card := by
  obtain ⟨hl, hv⟩ := mem_sdiff.mp hc
  obtain ⟨hp, hh⟩ := mem_sdiff.mp hl
  have hlt : 2 * (missing L c).card < P.card :=
    lt_of_not_ge (fun h => hh (mem_filter.mpr ⟨hp,h⟩))
  let T := (univ : Finset ↥Y).filter fun v => c ∈ L v
  have ht : T.card + (missing L c).card = Y.card := by
    rw [← Fintype.card_coe Y, ← card_univ]
    exact card_filter_add_card_filter_not (fun i => c ∈ L i)
  have hs : T.card ≤ (Y.filter fun v => c ∈ A v).card := by
    apply card_le_card_of_injOn Subtype.val
    · intro i hi
      have hm := (exteriorList_mem G P Y x i c).mp (mem_filter.mp hi).2
      refine mem_filter.mpr ⟨i.property, mem_filter.mpr ⟨hp, ?_⟩⟩
      intro v hne hvc
      by_cases hy : v ∈ Y
      · exact hv (mem_image.mpr ⟨⟨v,hy⟩,mem_univ _,hvc⟩)
      · exact hm.2 v hne hy hvc
    · exact Subtype.val_injective.injOn
  have h₁ := hd.lower
  have h₂ := hd.small
  omega

theorem vacancy_mean_le :
    ((U).card : ℝ) ≤ 3 * islandMean G P Y x := by
  have hp : 0 < (P.card : ℝ) := by exact_mod_cast (by have := hd.large; omega : 0 < P.card)
  have hb : ∑ c ∈ U, (Y.filter fun v => c ∈ A v).card ≤
      ∑ v ∈ Y, availCard G (fun _ => P) x v := by
    have hconv (c : C) : (Y.filter fun v => c ∈ A v).card =
        ∑ v ∈ Y, if c ∈ A v then 1 else 0 := by simp
    simp_rw [hconv]
    rw [sum_comm]
    refine sum_le_sum fun v _ => ?_
    rw [sum_boole, Nat.cast_id]
    exact card_le_card (fun _ h => (mem_filter.mp h).2)
  have h := sum_le_sum (vacancy_count hd x)
  rw [sum_const, smul_eq_mul, ← mul_sum] at h
  rw [islandMean, ← mul_div_assoc, le_div_iff₀ hp]
  exact_mod_cast (h.trans (Nat.mul_le_mul_left 3 hb))

omit [DecidableEq V] in
theorem one_le_islandMean : 1 ≤ islandMean G P Y x := by
  have hp : 0 < (P.card : ℝ) := by exact_mod_cast (by have := hd.large; omega : 0 < P.card)
  have hm : P.card ≤ 2 * Y.card := by
    have := hd.lower
    have := hd.small
    omega
  have h (v : V) (_hv : v ∈ Y) : 2 ≤ availCard G (fun _ => P) x v :=
    le_trans (by have := hd.spare v; omega) (availCard_ge_sub_degree G _ x v)
  have hs := sum_le_sum h
  rw [sum_const, smul_eq_mul, mul_comm] at hs
  rw [islandMean, le_div_iff₀ hp, one_mul]
  exact_mod_cast hm.trans hs

end
end Endpoint.PaletteFloor
