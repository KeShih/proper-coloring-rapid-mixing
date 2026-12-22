import Endpoint.PaletteFloorAbsorbGraph

/-! # Comparing the sum of single-site energies to the block error -/

open Finset ColoringFiveQuarters Endpoint.External Endpoint.Pinning

namespace Endpoint.PaletteFloor

private lemma variance_le_center {α : Type*} {T : Finset α} (hT : T.Nonempty)
    (f : α → ℝ) (c : ℝ) :
    finVar T f ≤ finE T (fun y => (f y - c) ^ 2) := by
  have he : (fun y => (f y - c) ^ 2) = (fun y => f y * f y - 2 * c * f y + c ^ 2) := by
    funext y
    ring
  rw [he, finE_add, finE_sub, finE_smul, finE_const T hT, finVar_eq_sub_sq T hT]
  unfold finNormSq finInner
  linarith only [sq_nonneg (finE T f - c)]

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {q : ℕ}

/-- The single-site conditional expectation minimizes the squared residual
over all functions fixed along that site's recoloring fibers. -/
theorem site_le_blockVar {Y : Finset V} {v : V} (hv : v ∈ Y) (f : (V → ℕ) → ℝ) :
    finNormSq (Ω G (unifList q)) (Qv G (unifList q) v f) ≤
      blockVar G (range q) Y f := by
  let L : V → Finset ℕ := unifList q
  let g := Order.project G L Y f
  change finE (Ω G L) (fun y => Qv G L v f y * Qv G L v f y) ≤
    finE (Ω G L) (fun y => finVar (pinned G L Y y) f)
  rw [← Order.project_variance, ← Order.average_fiber G L {v},
    ← Order.average_fiber G L {v} (fun y => (f y - g y) ^ 2)]
  refine finE_mono _ fun x hx => ?_
  change finNormSq (pinned G L {v} x) (Qv G L v f) ≤ _
  rw [← variance_singleton]
  refine (variance_le_center (pinned_nonempty hx {v}) f (g x)).trans_eq ?_
  refine finE_congr _ fun y hy => ?_
  have he : g y = g x := Order.project_eq G L Y f fun w hw =>
    (mem_filter.mp hy).2 w (fun h => hw ((mem_singleton.mp h).symm ▸ hv))
  change (f y - g x) ^ 2 = (f y - g y) ^ 2
  rw [he]

/-- Every block is counted once per site and contains at most two palettes'
worth of sites. -/
theorem energy_le_blockError {P : BlockPartition G q} (hP : P.Covers) (hq : 0 < q)
    (f : (V → ℕ) → ℝ) :
    finInner (Ω G (unifList q)) f (Lop G (unifList q) f) ≤
      2 * q * blockError P f := by
  have he : (univ.biUnion P.part) = (univ : Finset V) := by
    ext v
    obtain ⟨b,hb⟩ := hP v
    exact iff_of_true (mem_biUnion.mpr ⟨b,mem_univ _,hb⟩) (mem_univ _)
  have hcard (b) : (P.part b).card ≤ 2 * q := by
    rcases P.shape b with ⟨v,hv⟩ | hd
    · rw [hv, card_singleton]
      omega
    · have := hd.2.1
      omega
  rw [finInner_Lop_eq_sum_normSq, ← he, sum_biUnion
    (fun b _ b' _ hne => P.disjoint b b' hne), blockError, mul_sum]
  refine sum_le_sum fun b _ => ?_
  refine (sum_le_sum fun v hv => site_le_blockVar hv f).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard b)
    (finE_nonneg _ fun _ _ => finVar_nonneg _ _)

end Endpoint.PaletteFloor
