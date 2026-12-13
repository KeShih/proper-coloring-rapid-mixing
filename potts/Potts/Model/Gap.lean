import Potts.Model.Averaged
import Potts.Model.GapAux

/-! # The gap inequality at arbitrary positive masses

If `effSpare i + lam i ≥ a · w_i` at every movable site, then
`a ⟨f, L f⟩_μ ≤ 2 ‖L f‖²_μ` (FLAGS.md §1, README correction 1). The masses
need not be generic or uniform: approximate `w` from below by generic
masses, apply `averaged_curvature` and `dirichlet_eq`, and pass to the
limit using continuity of the generator in the masses (no tie rule is
needed for the operator itself). Permanent pins are exempt; movable
singleton lists are not (FLAGS.md §4).
-/

open Finset ColoringFiveQuarters

namespace Potts

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (β : Sym2 V → ℝ) (lam : V → ℝ)
  (A : V → Finset ℕ) (p : ℕ)

theorem dirichlet_symm (hA : ∀ v, A v ⊆ range p) (w : V → ℝ) (f g : (V → ℕ) → ℝ) :
    ∑ x ∈ states A p, g x * avgGen G β lam A p w f x =
      ∑ x ∈ states A p, f x * avgGen G β lam A p w g x := by
  rw [sum_mul_avgGen, sum_mul_avgGen]
  refine sum_congr rfl fun F _ => ?_
  rw [gen_symm]

theorem dirichlet_nonneg (hA : ∀ v, A v ⊆ range p)
    (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1) (hlam : ∀ v, 0 ≤ lam v ∧ lam v ≤ 1)
    {w : V → ℝ} (hw : ∀ i, 0 < w i) (f : (V → ℕ) → ℝ) :
    0 ≤ dirichlet G β lam A p w f := by
  unfold dirichlet
  rw [sum_mul_avgGen]
  exact sum_nonneg fun F _ =>
    mul_nonneg (prior_nonneg G β lam hβ hlam F) (gen_energy_nonneg _ _ hw f)

theorem averaged_gap (hA : ∀ v, A v ⊆ range p)
    (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1) (hlam : ∀ v, 0 ≤ lam v ∧ lam v ≤ 1)
    {w : V → ℝ} (hw : ∀ i, 0 < w i) {a : ℝ} (ha : 0 ≤ a)
    (hs : ∀ i, Movable A lam i → a * w i ≤ effSpare G β A i + lam i)
    (f : (V → ℕ) → ℝ) :
    a * dirichlet G β lam A p w f ≤ 2 * genNormSq G β lam A p w f := by
  have hwS := mem_closure_generic_below hw
  have hSP : {u : V → ℝ | (∀ i, 0 < u i ∧ u i < w i) ∧ Endpoint.Palette.Generic u} ⊆
      {u | ∀ i, 0 < u i} := fun u hu i => (hu.1 i).1
  have hwP : w ∈ {u : V → ℝ | ∀ i, 0 < u i} := hw
  have hc1 : ContinuousWithinAt (fun u => a * dirichlet G β lam A p u f)
      {u : V → ℝ | (∀ i, 0 < u i ∧ u i < w i) ∧ Endpoint.Palette.Generic u} w :=
    ((continuousOn_const.mul (continuousOn_dirichlet G β lam A p f)).continuousWithinAt
      hwP).mono hSP
  have hc2 : ContinuousWithinAt (fun u => 2 * genNormSq G β lam A p u f)
      {u : V → ℝ | (∀ i, 0 < u i ∧ u i < w i) ∧ Endpoint.Palette.Generic u} w :=
    ((continuousOn_const.mul (continuousOn_genNormSq G β lam A p f)).continuousWithinAt
      hwP).mono hSP
  refine ContinuousWithinAt.closure_le (f := fun u => a * dirichlet G β lam A p u f)
    (g := fun u => 2 * genNormSq G β lam A p u f) hwS hc1 hc2 ?_
  rintro u ⟨hu, hg⟩
  have hupos : ∀ i, 0 < u i := fun i => (hu i).1
  rw [dirichlet_eq G β lam A p hA hupos hg f, mul_sum]
  refine le_trans ?_ (averaged_curvature G β lam A p hA hβ hlam hupos hg f)
  refine sum_le_sum fun i _ => ?_
  by_cases hmov : Movable A lam i
  · have hJ := Jbar_nonneg G β lam A p hβ hlam u f i
    have hle : a * u i ≤ effSpare G β A i + lam i :=
      le_trans (mul_le_mul_of_nonneg_left (hu i).2.le ha) (hs i hmov)
    calc a * (u i * Jbar G β lam A p u f i) = (a * u i) * Jbar G β lam A p u f i := by ring
      _ ≤ (effSpare G β A i + lam i) * Jbar G β lam A p u f i :=
        mul_le_mul_of_nonneg_right hle hJ
  · rw [Jbar_eq_zero_of_pin G β lam A p hA u f hmov]
    simp

/-- Zero averaged energy forces invariance under the tree flips of every
instance of positive prior. -/
theorem dirichlet_kernel (hA : ∀ v, A v ⊆ range p)
    (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1) (hlam : ∀ v, 0 ≤ lam v ∧ lam v ≤ 1)
    {w : V → ℝ} (hw : ∀ i, 0 < w i) {f : (V → ℕ) → ℝ}
    (h0 : dirichlet G β lam A p w f = 0) {F : Finset (Sym2 V) × Finset V}
    (hF : F ∈ flags G) (hpF : 0 < prior G β lam F) {x : V → ℕ} (hx : x ∈ inst A p F)
    {a b : ℕ} {D : Finset V} (hD : D ∈ trees (hard F.1) (flagList A p F.2) x a b) :
    f (flip x a b {D}) = f x := by
  unfold dirichlet at h0
  rw [sum_mul_avgGen] at h0
  have hnn : ∀ F ∈ flags G, 0 ≤ prior G β lam F *
      ∑ x ∈ inst A p F, f x * gen (hard F.1) (flagList A p F.2) w f x :=
    fun F _ => mul_nonneg (prior_nonneg G β lam hβ hlam F) (gen_energy_nonneg _ _ hw f)
  have hF0 := (sum_eq_zero_iff_of_nonneg hnn).mp h0 F hF
  have hE : ∑ x ∈ inst A p F, f x * gen (hard F.1) (flagList A p F.2) w f x = 0 := by
    rcases mul_eq_zero.mp hF0 with h | h
    · exact absurd h hpF.ne'
    · exact h
  exact gen_kernel (hard F.1) (flagList A p F.2) hw hE hx hD

end

end Potts
