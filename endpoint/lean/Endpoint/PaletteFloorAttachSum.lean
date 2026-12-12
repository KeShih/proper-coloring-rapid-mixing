import Endpoint.PaletteFloorGeometry
import Endpoint.PaletteFloorAttachTransfer

/-! # Summing the attachment bounds over singleton sites -/

open Finset ColoringFiveQuarters Endpoint.Geometry Endpoint.External
open scoped Classical

namespace Endpoint.PaletteFloor.Attach

variable {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ} {I : Finset V} {t a : ℝ}

private theorem incident_card (hdeg : ∀ v, G.degree v + 2 ≤ q) (Y : Finset V)
    (hy : Y.card ≤ 2 * q) :
    (Y.biUnion fun v => G.neighborFinset v).card ≤ 2 * q ^ 2 := by
  calc
    _ ≤ ∑ v ∈ Y, (G.neighborFinset v).card := card_biUnion_le
    _ ≤ ∑ _v ∈ Y, q := sum_le_sum fun v _ => by
      rw [G.card_neighborFinset_eq_degree]
      exact (Nat.le_add_right _ _).trans (hdeg v)
    _ = Y.card * q := by simp
    _ ≤ (2 * q) * q := Nat.mul_le_mul_right _ hy
    _ = 2 * q ^ 2 := by ring

theorem sum_large (hP : Partition G q t a I) (hq : 1000 ≤ q)
    (hdeg : ∀ v, G.degree v + 2 ≤ q) (ha : a ≤ 1 / 2000) (f : (V → ℕ) → ℝ)
    (r : ℝ) (hw : ∀ s ∈ TwoHop.large G q I t a, ∀ i ∈ I,
      (q : ℝ) / 100 ≤ ((G.neighborFinset s ∩ island G q t a i).card : ℝ) →
      finE (Ω G (unifList q)) (fun x => f x ^ 2 * siteWeight G (range q) r x s) ≤
        4 * Real.exp (-r) + 2 * blockVar G (range q) (island G q t a i) f) :
    paletteMoment G q (TwoHop.large G q I t a) f r ≤
      4 * Fintype.card V * Real.exp (-r) +
      4 * (q : ℝ)^2 * blockError (ofPartition t a I hP ha) f := by
  let S := TwoHop.large G q I t a
  let Y := fun i : ↥I => island G q t a i.val
  let B := fun i : ↥I => blockVar G (range q) (Y i) f
  let T := fun i : ↥I => (Y i).biUnion fun v => G.neighborFinset v
  have hb (i : ↥I) : 0 ≤ B i := finE_nonneg _ fun _ _ => finVar_nonneg _ _
  have hT (i : ↥I) : (T i).card ≤ 2 * q ^ 2 := by
    have hd := near_of_partition hP hdeg hq ha i.property
    have hu : (Y i).card ≤ (range q).card + ⌊2 * a * q⌋₊ := hd.upper
    have hs := hd.small
    rw [card_range] at hu hs
    exact incident_card hdeg _ (by omega)
  have hone (s : V) (hs : s ∈ S) :
      finE (Ω G (unifList q)) (fun x => f x ^ 2 * siteWeight G (range q) r x s) ≤
        4 * Real.exp (-r) + ∑ i, if s ∈ T i then 2 * B i else 0 := by
    obtain ⟨hs₀, hn⟩ := mem_sdiff.mp hs
    have h : ¬ ∀ v ∈ I, degreeIn G (island G q t a v) s < q / 100 :=
      fun h => hn (mem_filter.mpr ⟨hs₀,h⟩)
    push Not at h
    obtain ⟨v,hv,hc⟩ := h
    let i : ↥I := ⟨v,hv⟩
    have hq₀ : 0 < q := by omega
    have hpos : (0 : ℝ) < ((G.neighborFinset s ∩ Y i).card : ℝ) :=
      lt_of_lt_of_le (by positivity) hc
    obtain ⟨l,hl⟩ := card_pos.mp (Nat.cast_pos.mp hpos)
    have hmem : s ∈ T i := mem_biUnion.mpr ⟨l, (mem_inter.mp hl).2,
      (G.mem_neighborFinset ..).mpr ((G.mem_neighborFinset ..).mp (mem_inter.mp hl).1).symm⟩
    refine (hw s hs v hv hc).trans (add_le_add le_rfl ?_)
    have hn (j : ↥I) (_ : j ∈ univ) : 0 ≤ if s ∈ T j then 2 * B j else 0 := by
      split
      · exact mul_nonneg (by norm_num) (hb j)
      · exact le_rfl
    have hsingle := single_le_sum hn (mem_univ i)
    rw [if_pos hmem] at hsingle
    exact hsingle
  obtain ⟨e,he⟩ := (boundary_of_partition hP hdeg hq ha).blocks
  refine (sum_le_sum hone).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_comm]
  apply add_le_add
  · rw [← mul_assoc, mul_comm _ (4 : ℝ)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by exact_mod_cast card_le_univ S) (by norm_num)) (Real.exp_pos _).le
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (island_vars_le _ e he f) (by positivity))
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hc : (S.filter (· ∈ T i)).card ≤ 2 * q ^ 2 :=
      (card_le_card (show S.filter (· ∈ T i) ⊆ T i from fun _ h => (mem_filter.mp h).2)).trans
        (hT i)
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hb i))).trans_eq ?_
    change ((2 * q ^ 2 : ℕ) : ℝ) * (2 * B i) = 4 * (q : ℝ)^2 * B i
    push_cast
    ring

end Endpoint.PaletteFloor.Attach
