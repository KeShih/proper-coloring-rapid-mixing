import Potts.Model.Weight
import Potts.Forest.Energy
import Potts.Forest.BlankAux

/-! # Helper lemmas for the gap inequality

* the weighted bilinear form of the averaged generator is the prior average
  of the counting bilinear forms of the instances;
* the squared currents are nonnegative;
* the averaged generator, the energy and `‖L f‖²` are continuous in the
  masses on the positive orthant;
* positive generic masses strictly below `w` accumulate at `w`.
-/

open Finset ColoringFiveQuarters Filter Topology

set_option linter.unusedSectionVars false

namespace Potts

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (β : Sym2 V → ℝ) (lam : V → ℝ)
  (A : V → Finset ℕ) (p : ℕ)

theorem flagList_subset_fullList (D : Finset V) (v : V) : flagList A p D v ⊆ fullList A p v := by
  unfold flagList
  split_ifs
  · exact Subset.refl _
  · exact subset_insert _ _

theorem inst_subset_states (F : Finset (Sym2 V) × Finset V) : inst A p F ⊆ states A p := by
  intro x hx
  rw [states, Fintype.mem_piFinset]
  exact fun v => flagList_subset_fullList A p F.2 v ((mem_Ω_iff'.mp hx).1 v)

/-- The weighted bilinear form of the averaged generator is the prior average
of the counting bilinear forms of the instances. -/
theorem sum_mul_avgGen (w : V → ℝ) (f g : (V → ℕ) → ℝ) :
    ∑ x ∈ states A p, g x * avgGen G β lam A p w f x =
      ∑ F ∈ flags G, prior G β lam F *
        ∑ x ∈ inst A p F, g x * gen (hard F.1) (flagList A p F.2) w f x := by
  unfold avgGen
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun F _ => ?_
  have e : ∀ x, g x * (prior G β lam F *
      if x ∈ inst A p F then gen (hard F.1) (flagList A p F.2) w f x else 0) =
      if x ∈ inst A p F then
        prior G β lam F * (g x * gen (hard F.1) (flagList A p F.2) w f x) else 0 := by
    intro x
    split_ifs <;> ring
  simp only [e]
  rw [sum_ite_mem, inter_eq_right.mpr (inst_subset_states A p F)]

theorem J_nonneg (H : SimpleGraph V) [DecidableRel H.Adj] (L : V → Finset ℕ) (w : V → ℝ)
    (f : (V → ℕ) → ℝ) (i : V) : 0 ≤ J H L w f i := by
  unfold J cur
  refine sum_nonneg fun x _ => sum_nonneg fun q _ => sum_nonneg fun S _ =>
    sum_nonneg fun D _ => ?_
  split_ifs
  · exact div_nonneg (sq_nonneg _) (sq_nonneg _)
  · exact le_rfl

theorem Jbar_nonneg (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hlam : ∀ v, 0 ≤ lam v ∧ lam v ≤ 1) (w : V → ℝ) (f : (V → ℕ) → ℝ) (i : V) :
    0 ≤ Jbar G β lam A p w f i :=
  sum_nonneg fun F _ => mul_nonneg (prior_nonneg G β lam hβ hlam F) (J_nonneg _ _ w f i)

theorem continuousOn_avgGen (f : (V → ℕ) → ℝ) (x : V → ℕ) :
    ContinuousOn (fun w => avgGen G β lam A p w f x) {w | ∀ i, 0 < w i} := by
  unfold avgGen
  refine continuousOn_finsetSum _ fun F _ => continuousOn_const.mul ?_
  by_cases hx : x ∈ inst A p F
  · simp only [hx, if_true]
    exact continuousOn_gen (hard F.1) (flagList A p F.2) f x
  · simp only [hx, if_false]
    exact continuousOn_const

theorem continuousOn_dirichlet (f : (V → ℕ) → ℝ) :
    ContinuousOn (fun w => dirichlet G β lam A p w f) {w | ∀ i, 0 < w i} := by
  unfold dirichlet
  exact continuousOn_finsetSum _ fun x _ =>
    continuousOn_const.mul (continuousOn_avgGen G β lam A p f x)

theorem continuousOn_genNormSq (f : (V → ℕ) → ℝ) :
    ContinuousOn (fun w => genNormSq G β lam A p w f) {w | ∀ i, 0 < w i} := by
  unfold genNormSq
  exact continuousOn_finsetSum _ fun x _ =>
    ((continuousOn_avgGen G β lam A p f x).pow 2).div_const _

omit [DecidableEq V] in
/-- Positive generic masses strictly below `w` accumulate at `w`. -/
theorem mem_closure_generic_below {w : V → ℝ} (hw : ∀ i, 0 < w i) :
    w ∈ closure {u : V → ℝ | (∀ i, 0 < u i ∧ u i < w i) ∧ Endpoint.Palette.Generic u} := by
  classical
  set U : Set (V → ℝ) := {u | ∀ i, 0 < u i ∧ u i < w i} with hUdef
  have hU : IsOpen U := by
    have e : U = ⋂ i, ({u : V → ℝ | 0 < u i} ∩ {u | u i < w i}) := by
      ext u
      simp [U]
    rw [e]
    exact isOpen_iInter_of_finite fun i =>
      (isOpen_lt continuous_const (continuous_apply i)).inter
        (isOpen_lt (continuous_apply i) continuous_const)
  have hwU : w ∈ closure U := by
    have hT : Tendsto (fun ε : ℝ => fun i => w i - ε) (𝓝[>] 0) (𝓝 w) := by
      refine tendsto_pi_nhds.mpr fun i => ?_
      exact ((continuous_const.sub continuous_id).tendsto' 0 (w i) (by simp)).mono_left
        nhdsWithin_le_nhds
    refine mem_closure_of_tendsto hT ?_
    have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
    have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, ε < w i :=
      (eventually_all.mpr fun i => gt_mem_nhds (hw i)).filter_mono nhdsWithin_le_nhds
    filter_upwards [h1, h2] with ε hε hε'
    exact fun i => ⟨by linarith [hε' i], by linarith⟩
  have hsub := Endpoint.Palette.dense_generic.open_subset_closure_inter hU
  exact closure_minimal hsub isClosed_closure hwU

end

end Potts
