import Potts.Model.Weight
import Potts.Forest.FC
import Potts.Toggle.Main
import Potts.Forest.Blank
import Potts.Prob.EfronStein
import Potts.Model.AvgEdge
import Potts.Model.AvgSite

/-! # Effective spare after averaging the hard constraints (FLAGS.md §3)

`2 ‖L f‖²_μ = 2 E_ρ ‖L_F f‖² - 2 Σ_x μ(x) Var(L_F f (x) | x)`. Apply (FC)
to each instance and bound the conditional variance by the sum of the
conditional single-flag variances (Efron–Stein for the conditional product
law of the flags given `x`). Edge flags are paid by the retained toggle
`Potts.toggle`, leaving `β_e (β_e C⁻ + (1 - β_e) C⁺)`, which is `β_e` times
the prior expectation of the endpoint currents. Blank flags leave `lam_i`
times the expected current at `i`. Masses are positive and generic; all
labels are real and edge factors lie in `[0,1]`.
-/

open Finset ColoringFiveQuarters

namespace Potts

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (β : Sym2 V → ℝ) (lam : V → ℝ)
  (A : V → Finset ℕ) (p : ℕ)

/-- Inequality (1) of FLAGS.md, with the masses explicit. -/
theorem averaged_curvature (hA : ∀ v, A v ⊆ range p)
    (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1) (hlam : ∀ v, 0 ≤ lam v ∧ lam v ≤ 1)
    {w : V → ℝ} (hw : ∀ i, 0 < w i) (hg : Endpoint.Palette.Generic w)
    (f : (V → ℕ) → ℝ) :
    ∑ i, (effSpare G β A i + lam i) * Jbar G β lam A p w f i ≤
      2 * genNormSq G β lam A p w f := by
  -- Efron–Stein for the conditional flag law at every state.
  have hES := FlagAvg.two_genNormSq_ge G β lam A p hA hβ hlam w f
  -- (FC) on every instance, weighted by the prior.
  have hFC : ∑ F ∈ flags G, prior G β lam F *
        ∑ i, spare (hard F.1) (flagList A p F.2) i * J (hard F.1) (flagList A p F.2) w f i ≤
      2 * ∑ F ∈ flags G, prior G β lam F *
        ∑ x ∈ inst A p F, gen (hard F.1) (flagList A p F.2) w f x ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun F _ => ?_
    have h := fc (hard F.1) (flagList A p F.2) hw hg f
    have hp := prior_nonneg G β lam hβ hlam F
    calc _ ≤ prior G β lam F * (2 * ∑ x ∈ Ω (hard F.1) (flagList A p F.2),
          gen (hard F.1) (flagList A p F.2) w f x ^ 2) := mul_le_mul_of_nonneg_left h hp
      _ = _ := by ring
  rw [FlagAvg.sum_spare_eq G β lam A p hA w f] at hFC
  -- The Efron–Stein terms split into edge and site coordinates.
  have hsplit : ∑ x ∈ states A p, FlagAvg.pottsCore G β lam p x *
        ∑ k ∈ FlagAvg.coords G, FlagAvg.esTerm G β lam A p w f x k =
      ∑ e ∈ G.edgeFinset, ∑ x ∈ states A p,
          FlagAvg.pottsCore G β lam p x * FlagAvg.esTerm G β lam A p w f x (Sum.inl e) +
        ∑ v, ∑ x ∈ states A p,
          FlagAvg.pottsCore G β lam p x * FlagAvg.esTerm G β lam A p w f x (Sum.inr v) := by
    simp only [mul_sum]
    rw [sum_comm, FlagAvg.coords, sum_disjSum]
  rw [hsplit] at hES
  -- Edge and site payments.
  have hedge : ∑ e ∈ G.edgeFinset, β e * ∑ i ∈ univ.filter (· ∈ e), Jbar G β lam A p w f i ≤
      ∑ e ∈ G.edgeFinset, (∑ i ∈ univ.filter (· ∈ e), FlagAvg.Jsoft G β lam A p w f e i -
        2 * ∑ x ∈ states A p,
          FlagAvg.pottsCore G β lam p x * FlagAvg.esTerm G β lam A p w f x (Sum.inl e)) :=
    sum_le_sum fun e he => FlagAvg.edge_term G β lam A p hA hβ hlam hw hg f he
  have hsite : ∑ v, lam v * Jbar G β lam A p w f v ≤
      ∑ v, (FlagAvg.Jon G β lam A p w f v - 2 * ∑ x ∈ states A p,
        FlagAvg.pottsCore G β lam p x * FlagAvg.esTerm G β lam A p w f x (Sum.inr v)) :=
    sum_le_sum fun v _ => FlagAvg.site_term G β lam A p hA hw f v
  rw [sum_sub_distrib, ← mul_sum] at hedge hsite
  -- The effective spare collects the public part and the edge weights.
  have hlhs : ∑ i, (effSpare G β A i + lam i) * Jbar G β lam A p w f i =
      ∑ i, (((A i).card : ℝ) - G.degree i) * Jbar G β lam A p w f i +
        ∑ e ∈ G.edgeFinset, β e * ∑ i ∈ univ.filter (· ∈ e), Jbar G β lam A p w f i +
        ∑ v, lam v * Jbar G β lam A p w f v := by
    have h := FlagAvg.sum_incidence G (fun e i => β e * Jbar G β lam A p w f i)
    simp only [← mul_sum] at h
    rw [← h]
    simp only [FlagAvg.effSpare_eq, add_mul, sum_add_distrib, sum_mul]
  rw [hlhs]
  linarith

/-- The averaged energy distributes over winning trees. -/
theorem dirichlet_eq (hA : ∀ v, A v ⊆ range p) {w : V → ℝ} (hw : ∀ i, 0 < w i)
    (hg : Endpoint.Palette.Generic w) (f : (V → ℕ) → ℝ) :
    dirichlet G β lam A p w f = ∑ i, w i * Jbar G β lam A p w f i := by
  have hF : ∀ F ∈ flags G, ∑ x ∈ states A p, f x * (prior G β lam F *
      if x ∈ inst A p F then gen (hard F.1) (flagList A p F.2) w f x else 0) =
      ∑ i, w i * (prior G β lam F * J (hard F.1) (flagList A p F.2) w f i) := by
    intro F _
    have h := gen_energy (hard F.1) (flagList A p F.2) hw hg f
    calc _ = prior G β lam F * ∑ x ∈ states A p,
          (if x ∈ inst A p F then f x * gen (hard F.1) (flagList A p F.2) w f x else 0) := by
          rw [mul_sum]
          refine sum_congr rfl fun x _ => ?_
          split_ifs <;> ring
      _ = prior G β lam F * ∑ i, w i * J (hard F.1) (flagList A p F.2) w f i := by
          rw [FlagAvg.sum_states_ite, h]
      _ = _ := by
          rw [mul_sum]
          refine sum_congr rfl fun i _ => ?_
          ring
  unfold dirichlet avgGen Jbar
  simp only [mul_sum]
  rw [sum_comm, sum_congr rfl hF, sum_comm]

/-- Permanent pins carry no current in any instance of positive prior. -/
theorem Jbar_eq_zero_of_pin (hA : ∀ v, A v ⊆ range p) (w : V → ℝ) (f : (V → ℕ) → ℝ)
    {i : V} (hi : ¬ Movable A lam i) : Jbar G β lam A p w f i = 0 := by
  unfold Movable at hi
  unfold Jbar
  refine sum_eq_zero fun F _ => ?_
  have hJ : (flagList A p F.2 i).card ≤ 1 → J (hard F.1) (flagList A p F.2) w f i = 0 := by
    intro hcard
    unfold J
    exact sum_eq_zero fun x _ => cur_eq_zero_of_card_le_one _ _ w f hcard x
  by_cases hD : i ∈ F.2
  · by_cases hl : lam i = 0
    · have hp : prior G β lam F = 0 := by
        unfold prior
        refine mul_eq_zero_of_right _ (prod_eq_zero (mem_univ i) ?_)
        rw [if_pos hD, hl]
      rw [hp, zero_mul]
    · rw [if_neg hl] at hi
      have hcard : (flagList A p F.2 i).card ≤ 1 := by
        simp only [flagList, if_pos hD, fullList]
        exact (card_insert_le _ _).trans (by omega)
      rw [hJ hcard, mul_zero]
  · have hcard : (flagList A p F.2 i).card ≤ 1 := by
      simp only [flagList, if_neg hD]
      split_ifs at hi <;> omega
    rw [hJ hcard, mul_zero]

end

end Potts
