import Optimal.Base
import Optimal.ContractCompare
import Optimal.StepJensen
import Potts.Jerrum.HardMixing

/-!
# One-step entropy contraction of the two coloring chains

Averaging the conditional entropy losses gives the heat-bath bound. For
Jerrum's rule, each site kernel contains a fixed fraction of its heat-bath
kernel, including the diagonal entries.
-/

open Finset ColoringFiveQuarters Potts.Jerrum

namespace Optimal

private lemma mean_comm {α β : Type*} (S : Finset α) (T : Finset β) (g : α → β → ℝ) :
    finE S (fun x => finE T (g x)) = finE T (fun y => finE S (fun x => g x y)) := by
  unfold finE
  rw [← sum_div, ← sum_div, sum_comm, div_right_comm]

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q : ℕ} {C κ : ℝ}

/-- The rejection rule dominates a constant fraction of the heat bath, even
for transitions that preserve the current coloring. -/
lemma jerrum_dominates (hq : 0 < q) (hκq : κ * q ≤ (q : ℝ) - G.maxDegree)
    (x : V → ℕ) (hx : x ∈ Ω G (unifList q)) (y : V → ℕ) :
    κ * heatBathKernel G (unifList q) x y ≤ jerrumKernel G q x y := by
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  unfold heatBathKernel jerrumKernel
  rw [mul_div_assoc', mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun v _ => ?_) (Nat.cast_nonneg _)
  rw [siteJerrum_fiber hq v hx y]
  obtain ⟨hlo, hhi⟩ := availCard_bounds (G := G) (k := q) x v
  apply le_add_of_nonneg_of_le
  · exact mul_nonneg (sub_nonneg.mpr ((div_le_one hq').mpr hhi))
      (by split <;> norm_num)
  · refine mul_le_mul_of_nonneg_right ((le_div_iff₀ hq').mpr (hκq.trans hlo)) ?_
    unfold siteHeatBathKernel pInv
    split <;> positivity

variable [Nonempty V]

/-- Jensen's inequality over the update site gives an entropy loss at
least as large as the mean of the single-site losses. -/
lemma heatBath_loss (f : (V → ℕ) → ℝ) (hf : ∀ x ∈ Ω G (unifList q), 0 ≤ f x) :
    (∑ v, site G q (Ω G (unifList q)) v f) / (Fintype.card V : ℝ) ≤
      ent (Ω G (unifList q)) f -
        ent (Ω G (unifList q)) (markovApply (Ω G (unifList q)) (heatBathKernel G (unifList q)) f) := by
  let X := Ω G (unifList q)
  let M := heatBathKernel G (unifList q)
  have hM : IsRevPSDChain X M := heatBath_isRevPSD
  have hpts : ∀ x ∈ X, finE univ (fun v => phi (f x) - phi (Pv G (unifList q) v f x)) ≤
      phi (f x) - phi (markovApply X M f x) := by
    intro x hx
    have hp : ∀ v ∈ (univ : Finset V), 0 ≤ Pv G (unifList q) v f x := by
      intro v _
      exact div_nonneg (sum_nonneg fun c hc => hf _ (recolor_mem_Ω hx hc)) (Nat.cast_nonneg _)
    rw [finE_sub, finE_const _ univ_nonempty]
    apply sub_le_sub_left
    rw [markovApply_heatBathKernel f hx]
    simpa only [finE, card_univ, PheatBath] using
      (sub_nonneg.mp (ent_nonneg (f := fun v => Pv G (unifList q) v f x) hp))
  have h := finE_mono X hpts
  rw [mean_comm X univ (fun x v => phi (f x) - phi (Pv G (unifList q) v f x)),
    finE_sub] at h
  rw [ent, ent, finE_markovApply hM.row_sum hM.symm, sub_sub_sub_cancel_right]
  simpa only [site, finE, card_univ] using h

/-- Sharp one-step heat-bath contraction from approximate tensorization. -/
theorem heatBath_contract_sharp (hAT : AT G q C) (hC : 1 ≤ C)
    (f : (V → ℕ) → ℝ) (hf : ∀ x ∈ Ω G (unifList q), 0 ≤ f x) :
    ent (Ω G (unifList q)) (markovApply (Ω G (unifList q)) (heatBathKernel G (unifList q)) f) ≤
      (1 - 1 / (C * Fintype.card V)) * ent (Ω G (unifList q)) f := by
  have hC' : 0 < C := zero_lt_one.trans_le hC
  have h := div_le_div_of_nonneg_right ((div_le_iff₀' hC').mpr (hAT f hf))
    (Nat.cast_nonneg (Fintype.card V) : (0 : ℝ) ≤ _)
  rw [div_div] at h
  rw [sub_mul, one_mul, one_div_mul_eq_div]
  exact le_sub_comm.mp (h.trans (heatBath_loss f hf))

/-- The heat bath also obeys the common contraction rate of both chains. -/
theorem heatBath_contract (hAT : AT G q C) (hC : 1 ≤ C) (_hk : 0 < κ) (hk1 : κ < 1)
    (f : (V → ℕ) → ℝ) (hf : ∀ x ∈ Ω G (unifList q), 0 ≤ f x) :
    ent (Ω G (unifList q)) (markovApply (Ω G (unifList q)) (heatBathKernel G (unifList q)) f) ≤
      (1 - κ / (C * Fintype.card V)) * ent (Ω G (unifList q)) f := by
  apply (heatBath_contract_sharp hAT hC f hf).trans
  refine mul_le_mul_of_nonneg_right (sub_le_sub_left ?_ _) (ent_nonneg hf)
  exact div_le_div_of_nonneg_right hk1.le (mul_nonneg (zero_le_one.trans hC) (Nat.cast_nonneg _))

/-- Original uniform proposal-and-reject chain, with no additional laziness. -/
theorem jerrum_contract (hAT : AT G q C) (hC : 1 ≤ C) (hq : G.maxDegree + 2 ≤ q)
    (hk : 0 < κ) (hk1 : κ < 1) (hκq : κ * q ≤ (q : ℝ) - G.maxDegree)
    (f : (V → ℕ) → ℝ) (hf : ∀ x ∈ Ω G (unifList q), 0 ≤ f x) :
    ent (Ω G (unifList q)) (markovApply (Ω G (unifList q)) (jerrumKernel G q) f) ≤
      (1 - κ / (C * Fintype.card V)) * ent (Ω G (unifList q)) f := by
  have hq0 : 0 < q := by omega
  have hM : IsRevPSDChain (Ω G (unifList q)) (heatBathKernel G (unifList q)) := heatBath_isRevPSD
  have h := ent_minorize (jerrum_isRevPSD (G := G) hq0) hM hk hk1
    (fun x hx y _ => jerrum_dominates hq0 hκq x hx y) f hf
  have h' := mul_le_mul_of_nonneg_left (heatBath_contract_sharp hAT hC f hf) hk.le
  exact h.trans ((add_le_add h' le_rfl).trans_eq (by ring))

end Optimal
