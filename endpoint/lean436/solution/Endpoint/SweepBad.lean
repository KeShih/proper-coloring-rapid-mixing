import Endpoint.SweepBadCore
import Endpoint.External.JointSupportBad

/-! # Neighbourhood crowding under the original tilted law -/

open Finset ColoringFiveQuarters Endpoint.Geometry Endpoint.External
  Endpoint.External.JointSupport Endpoint.PaletteFloor
open scoped Classical
noncomputable section

namespace Endpoint.Sweep
universe u

variable {a η b C K κ t ζ : ℝ}


private theorem mass_le {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (S : Finset V)
    (f : (V → ℕ) → ℝ) (a : ℝ) :
    finE (Ω G (unifList q)) (Order.exception (crowded G q S a) f) ≤
      ∑ x ∈ badSet G q S 0 (10 * a), nu G q f x := by
  rw [show Order.exception (crowded G q S a) f =
      (fun x => f x ^ 2 * if crowded G q S a x then 1 else 0) by
      funext x
      by_cases hx : crowded G q S a x <;> simp [Order.exception,hx],
    ← nu_mass_eq]
  apply sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => nu_nonneg f x)
  intro x hx
  obtain ⟨v,hv,c,hc,hlt⟩ := (mem_filter.mp hx).2
  refine mem_filter.mpr ⟨mem_univ _,v,hv,Or.inr ?_⟩
  rw [show 10 * a * (q : ℝ) / 10 = a * q by ring]
  exact hlt.trans_le (Nat.cast_le.mpr (le_sup
    (f := fun c => ((G.neighborFinset v).filter fun u => x.val u = c).card) hc))

/-- Apply the multiplicity estimate with zero palette threshold. -/
theorem bad_estimate_of_mass
    (h : ∀ (V : Type u) [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (D : Data G q),
      JointSupport.Scale D → ∀ (f : (V → ℕ) → ℝ), finNormSq (Ω G (unifList q)) f = 1 →
      ∀ a : ℝ, (∑ x ∈ badSet G q D.F.S 0 (10 * a), nu G q f x) ≤
        (∑ s ∈ D.F.S, failMass G q f (roundFloor D) s) +
          q * (D.F.S.card * Real.exp (Cmult D - 10 * a * q / 10) + errBound D f)) :
    BadEstimate.{u} := by
  intro V _ _ _ G _ q D hS f hf a
  have hh := h V G q D hS f hf a
  rw [show 10 * a * (q : ℝ) / 10 = a * q by ring] at hh
  exact (mass_le G q D.F.S f a).trans hh

theorem bad_estimate : BadEstimate.{u} := by
  apply bad_estimate_of_mass
  intro V _ _ _ G _ q D hS f hf a
  exact JointSupport.badmass D hS hf D.F.S (Subset.refl _) (a' := 0)
    (b' := 10 * a) (by simpa using D.aMin_pos.le)

theorem crowded_precision (h : Coefficients C b K κ)
    (hη : 0 < η) (hη' : η ≤ fineMax b) (ht : 0 < t)
    (ht' : t ≤ seedMax η) (hz : ζ ≤ 1/10) (ha : 0 < a) (r : ℕ) :
    ∃ K₀ J : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ),
      (∀ v, G.degree v + 2 ≤ q) →
      (K₀ : ℝ) * Real.log (Fintype.card V + (1 : ℝ)) ≤ q → q ≤ 2 * Fintype.card V →
      ∀ (I : Finset V), Joint G q t η I →
      ∀ f : (V → ℕ) → ℝ, finNormSq (Ω G (unifList q)) f = 1 →
      finInner (Ω G (unifList q)) f (Lop G (unifList q) f) ≤
        1 / ((Fintype.card V : ℝ) + 1)^J →
      finE (Ω G (unifList q)) (Order.exception (crowded G q (leftover G q t η I) a) f) ≤
        1 / ((Fintype.card V : ℝ) + 1)^r :=
  crowded_of_badmass bad_estimate h hη hη' ht ht' hz ha r

end Endpoint.Sweep
