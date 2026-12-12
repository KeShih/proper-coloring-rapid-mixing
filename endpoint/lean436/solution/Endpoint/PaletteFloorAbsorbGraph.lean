import Endpoint.PaletteFloorAbsorb
import Endpoint.PaletteFloorRare
import Endpoint.ForestApplications

/-! # The last step of the palette estimate under the coloring law -/

open Finset ColoringFiveQuarters Endpoint.Pinning Endpoint.External
open scoped Classical

namespace Endpoint.PaletteFloor

universe u
noncomputable section

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q : ℕ}

/-- The block error used in the four contact estimates. -/
def blockError (P : BlockPartition G q) (f : (V → ℕ) → ℝ) :=
  ∑ b, blockVar G (range q) (P.part b) f

theorem blockError_nonneg (P : BlockPartition G q) (f : (V → ℕ) → ℝ) :
    0 ≤ blockError P f := by
  exact sum_nonneg fun _ _ => finE_nonneg _ fun _ _ => finVar_nonneg _ _

theorem blockError_bound (P : BlockPartition G q) (hdeg : ∀ v, G.degree v + 2 ≤ q)
    (f : (V → ℕ) → ℝ) :
    blockError P f ≤ blockC.{u} * (q : ℝ) ^ 80 *
      finInner (Ω G (unifList q)) f (Lop G (unifList q) f) := by
  apply le_trans _ (block_comparison P hdeg f)
  apply le_of_eq
  simp only [Routing.departure, blockMean]
  rw [Finset.sum_coe_sort (Ω G (unifList q))
    (fun x => (1 / ((Ω G (unifList q)).card : ℝ)) *
      ∑ b, (f x - Order.project G (unifList q) (P.part b) f x) ^ 2)]
  simp_rw [mul_sum]
  rw [sum_comm (s := Ω G (unifList q))]
  apply sum_congr rfl
  intro b _
  change finE (Ω G (unifList q))
    (fun y => finVar (pinned G (unifList q) (P.part b) y) f) = _
  rw [← Order.project_variance, finE, sum_div]
  refine sum_congr rfl fun x _ => ?_
  ring

def paletteMoment (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (S : Finset V)
    (f : (V → ℕ) → ℝ) (z : ℝ) : ℝ :=
  ∑ s ∈ S, finE (Ω G (unifList q)) (fun x => f x ^ 2 *
    Real.exp (-max ((availCard G (unifList q) x s : ℝ) - z) 0))

def lowPaletteMass (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (S : Finset V)
    (f : (V → ℕ) → ℝ) (z : ℝ) : ℝ :=
  ∑ s ∈ S, finE (Ω G (unifList q)) (fun x =>
    if (availCard G (unifList q) x s : ℝ) ≤ z then f x ^ 2 else 0)

theorem lowPaletteMass_le (S : Finset V) (f : (V → ℕ) → ℝ) (z : ℝ) :
    lowPaletteMass G q S f z ≤ paletteMoment G q S f z := by
  refine sum_le_sum fun s _ => finE_mono _ fun x _ => ?_
  split
  · rename_i h
    simp only [max_eq_right (sub_nonpos.mpr h), neg_zero, Real.exp_zero, mul_one, le_refl]
  · positivity

/-- The graph and the deficit are introduced after the absolute constants.
The estimates at the individual boundaries are the remaining inputs. -/
theorem graph_floor_constants {C η B₀ κ₀ : ℝ}
    (hC : 0 < C) (hη : 0 ≤ η) (hB : 0 < B₀) (hk : 0 < κ₀) :
    ∃ b K κ A : ℝ, 0 < b ∧ 10 * b ≤ B₀ ∧ 100 ≤ K ∧ 0 < κ ∧ κ ≤ κ₀ ∧ 0 < A ∧
      ∀ (χ : ℝ), 0 < χ →
      ∀ {W : Type u} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
        (q : ℕ), 1 ≤ q → (∀ v, H.degree v + 2 ≤ q) →
        ∀ (P : BlockPartition H q) (S : Finset W) (f : (W → ℕ) → ℝ) (x : Totals),
        let N := Fintype.card W * Real.exp (-(b * χ * q))
        let D := finInner (Ω H (unifList q)) f (Lop H (unifList q) f)
        x.Φ = paletteMoment H q S f (b * χ * q) →
        Estimates C η b K κ χ q N D (blockError P f) x →
        lowPaletteMass H q S f (b * χ * q) ≤ A / χ * (N + (q : ℝ) ^ 82 * D) := by
  obtain ⟨b, K, κ, A, hb, hu, hK, hκ, hκ₀, hA, h⟩ :=
    floor_constants hC hη blockC_pos.{u}.le hB hk
  refine ⟨b, K, κ, A, hb, hu, hK, hκ, hκ₀, hA, ?_⟩
  intro χ hχ W _ _ H _ q hq hdeg P S f x N D he hx
  have hD : 0 ≤ D := by
    unfold D
    rw [finInner_Lop_eq_sum_normSq]
    exact sum_nonneg fun _ _ => finNormSq_nonneg _ _
  apply (lowPaletteMass_le _ _ _).trans
  rw [← he]
  exact h χ q N D _ x hχ (by exact_mod_cast hq) (by unfold N; positivity) hD
    (blockError_nonneg P f) (blockError_bound P hdeg f) hx

end
end Endpoint.PaletteFloor
