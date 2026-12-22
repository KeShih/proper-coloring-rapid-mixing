import Endpoint.PaletteFloorIncomingAggregate
import Endpoint.PaletteFloorGraph

/-! # The incoming estimate at the extracted island partition -/

open Finset ColoringFiveQuarters Endpoint.Geometry Endpoint.External
open scoped Classical

namespace Endpoint.PaletteFloor
noncomputable section

private def cutoff₁ : ℕ := ⌈68000 * Real.exp 9⌉₊
private def cutoff₂ : ℕ := ⌈20000000 * Real.exp 9⌉₊

def incomingC : ℝ := Inbound.scalarCost cutoff₁ (pairCost cutoff₂)

def incomingQ : ℕ := max 1000 (2 * cutoff₁)

def incomingA : ℝ :=
  min (1 / (768000 * Real.exp 9)) (1 / (80 * ((cutoff₂ : ℝ) + 1)))

theorem incomingQ_large : 1000 ≤ incomingQ := le_max_left _ _

theorem incomingA_pos : 0 < incomingA := by unfold incomingA; positivity

private theorem tolerances {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ incomingA) (q : ℕ) :
    let d := ⌊2*a*q⌋₊
    384000 * Real.exp 9 * d ≤ q ∧ 20 * (cutoff₂ * (2*d)) ≤ q := by
  intro d
  obtain ⟨hx,hy⟩ := le_min_iff.mp ha'
  have h₁ := (le_div_iff₀ (by positivity : 0 < 768000 * Real.exp 9)).mp hx
  have h₂ := (le_div_iff₀ (by positivity : 0 < 80 * ((cutoff₂ : ℝ) + 1))).mp hy
  have hl : (d : ℝ) ≤ 2*a*q := Nat.floor_le (by positivity)
  constructor
  · linear_combination (384000 * Real.exp 9) * hl + (q : ℝ) * h₁
  · have ht : 20 * (cutoff₂ * (2*(d : ℝ))) ≤ q := by
      linear_combination 40 * (cutoff₂ : ℝ) * hl + (q : ℝ) * h₂ + 80 * mul_nonneg ha (Nat.cast_nonneg q)
    exact_mod_cast ht

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q : ℕ} {t a C b K κ : ℝ} {I : Finset V}

/-- Only the graph partition and the numerical parameter inequalities are
required. The same test is used in the boundary weights and block variance. -/
theorem incoming_bound (hP : Partition G q t a I) (ha : a ≤ 1 / 2000)
    (ha' : a ≤ incomingA) (hq : incomingQ ≤ q)
    (hdeg : ∀ v, G.degree v + 2 ≤ q)
    (hp : Parameters C a (3 + 2 / a) b K κ) (hC : incomingC ≤ C)
    (f : (V → ℕ) → ℝ) :
    let x := partitionTotals G q I t a κ b f
    x.incoming ≤ 8 / 1000 * (x.P + x.Γ) + x.Γ / 4 +
      C * (1 + K + 1 / (K * κ)) * x.R +
      C * (q : ℝ) ^ 2 * blockError (ofPartition t a I hP ha) f := by
  let Y := fun i : ↥I => island G q t a i.val
  let S := TwoHop.middle G q I t a
  have hq₀ := incomingQ_large.trans hq
  have hq' : 0 < q := by omega
  have h := boundary_of_partition hP hdeg hq₀ ha
  obtain ⟨e,he⟩ := h.blocks
  have hY : Pairwise fun i j => Disjoint (Y i) (Y j) := by
    intro i j hij
    exact hP.disjoint _ i.property _ j.property (fun e => hij (Subtype.ext e))
  have hS (i) : Disjoint S (Y i) := by
    refine disjoint_left.mpr fun v hv hi => ?_
    have hs := h.sub₁ hv
    rw [h.outside] at hs
    exact (mem_compl.mp hs) (mem_biUnion.mpr ⟨i, mem_univ _, hi⟩)
  have hag : IsAggregator (aggregate G Y S (range q).card κ) (244 * κ * a) := by
    rw [card_range]
    exact aggregate_isAggregator G Y S (by exact_mod_cast hq') hp.weight hp.tilt
      hp.contraction hY hS h.row
  obtain ⟨hd,hs⟩ := tolerances hp.tilt ha' q
  have hbound := Inbound.estimate_all (f := f) (r := 10 * b * t^2 * q)
    hag hY hS (Inbound.boundary_row h (by linarith)) Inbound.middle_contact
    hq' hdeg h.islands hs hp.cutoff (ofPartition t a I hP ha) e he
    (ofPartition_covers hP ha) hd (Nat.le_ceil _)
    ((le_max_right 1000 (2 * cutoff₁)).trans hq)
    (Nat.le_ceil _) hp.weight hC
  rw [edge_mean] at hbound
  exact hbound

end
end Endpoint.PaletteFloor
