import Endpoint.ActualExploreBase
import Endpoint.ExploreTreeUnion
import Endpoint.SweepDiscovery

/-! # Simultaneous exploration for all choices in the reveal process -/

namespace Endpoint.ActualExplore.Setup

open Finset Real ColoringFiveQuarters External.Discovery External.JointSupport Explore
open scoped Classical
noncomputable section

variable {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} [DecidableRel G.Adj] {q : ℕ} (P : Setup G q)
    {K : Constants} {D : Data G q} {f : (W → ℕ) → ℝ}

local notation "colors" => (Ω G (unifList q))

private theorem case_mass (hS : Scale D) (hK : Choice P.base K)
    (hF : P.F = D.F) (hζ : P.ζ = D.ζ)
    (hD : K.D0 = D0 D) (hC : K.Crel = wC) (hL : K.Clow = 1/D.c) (hH : K.CH = 1/D.aMin)
    (hf : finNormSq colors f = 1) {T : ℕ}
    (herr : errBound D f ≤ 1 / (Fintype.card W + 1 : ℝ)^T)
    (L : ℕ) (a b : Fin q) (hab : a ≠ b) (J : Finset W) (hk : J.card ≤ K.k0) (j : W) :
    (∑ x ∈ colors with P.failure K L a b J j x, f x ^ 2 / (colors).card) ≤
      K.C2 P.F.η / 2^L + 1 / (Fintype.card W + 1 : ℝ)^T := by
  have hne : a.val ≠ b.val := fun e => hab (Fin.ext e)
  by_cases h : ((colors).filter (P.failure K L a b J j)).Nonempty
  · obtain ⟨x,hx⟩ := h
    obtain ⟨_,_,hJ,hj,_,_⟩ := mem_filter.mp hx
    have he := Sweep.discovery_tail hS (P.choice hK hne hJ hk) hF hζ hD hC hL hH
      a.isLt b.isLt hf hj L
    refine le_trans ?_ (he.trans (add_le_add le_rfl herr))
    rw [sum_filter, ← sum_coe_sort colors, sum_filter]
    refine sum_le_sum fun y _ => ?_
    by_cases hy : P.failure K L a b J j y.val
    · obtain ⟨_,_,_,hmark,ht⟩ := hy
      rw [if_pos (show P.failure K L a b J j y.val from ⟨hne,hJ,hj,hmark,ht⟩)]
      split
      · exact le_rfl
      · rename_i hn
        exact (hn ⟨hmark,ht⟩).elim
    · rw [if_neg hy]
      unfold nu
      split <;> positivity
  · rw [not_nonempty_iff_eq_empty.mp h, sum_empty]
    have := P.C2_nonneg hK
    positivity

/-- The support error exponent and the coefficient of the logarithmic
cutoff are fixed before varying the ordered pair, the exceptional set
or the mark. All cases use the same event under the original law. -/
theorem bad_mass {L T r : ℕ} (hS : Scale D) (hK : Choice P.base K)
    (hF : P.F = D.F) (hζ : P.ζ = D.ζ)
    (hD : K.D0 = D0 D) (hC : K.Crel = wC) (hL : K.Clow = 1/D.c) (hH : K.CH = 1/D.aMin)
    (hf : finNormSq colors f = 1) (hq : q ≤ 2 * Fintype.card W) (hT : K.k0 + 6 + r ≤ T)
    (hcut : cutoffCoeff (K.k0+6+r) (K.C2 P.F.η) * log (Fintype.card W + 1 : ℝ) ≤ L)
    (herr : errBound D f ≤ 1 / (Fintype.card W + 1 : ℝ)^T) :
    (∑ x ∈ P.bad K L, f x ^ 2 / (colors).card) ≤ 1 / (Fintype.card W + 1 : ℝ)^r := by
  refine le_trans (le_of_eq ?_) (failure_union_on K.k0 r (K.C2 P.F.η) W _ q T L colors
    (fun x => f x ^ 2 / (colors).card) (· ≠ ·) (P.failure K L) hq hT hcut
    (fun _ _ => by positivity) (P.case_mass hS hK hF hζ hD hC hL hH hf herr L))
  refine sum_congr ?_ fun _ _ => rfl
  ext x
  simp only [bad, mem_filter]

end
end Endpoint.ActualExplore.Setup
