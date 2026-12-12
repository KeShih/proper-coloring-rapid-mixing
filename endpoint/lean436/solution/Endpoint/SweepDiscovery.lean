import Endpoint.SweepDiscoveryWeight
import Endpoint.External.JointSupportFinal
import Endpoint.External.DiscoveryTail

/-! # The marked discovery estimate for the original tilted law

The prescribing sweep gives a simultaneous bound for the island supports
and singleton colors. Splitting the singleton product at the low-degree
cutoff gives exactly the factors used by the exploration. The transfer
from the sweep to the original law costs one total variation error.
-/

open Finset ColoringFiveQuarters Endpoint.External.JointSupport Endpoint.External.Discovery
open scoped Classical

namespace Endpoint.Sweep

variable {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W}
  [DecidableRel G.Adj] {q : ℕ} {D : Data G q} {E : Explorer G q}
  {K : Constants} {f : (W → ℕ) → ℝ}

private lemma singletons (hq : 0 < q) {Fs : Finset W} (hF : Fs ⊆ D.F.S) :
    (∏ s ∈ Fs, singleFactor D s) ≤
      (∏ s ∈ Fs with s ∈ D.low, (1/D.c) / (D.F.gamma s * q)) *
        ∏ s ∈ Fs with s ∉ D.low, (1 / D.aMin) / q := by
  let m := fun s => if s ∈ D.low then (1/D.c) / (D.F.gamma s * q) else (1 / D.aMin) / q
  have hm : (∏ s ∈ Fs, singleFactor D s) ≤ ∏ s ∈ Fs, m s :=
    prod_le_prod₀ (fun s hs => (singleFactor_le D hq (hF hs)).1)
      (fun s hs => (singleFactor_le D hq (hF hs)).2)
  refine hm.trans_eq ?_
  rw [← prod_filter_mul_prod_filter_not Fs (· ∈ D.low) m]
  exact congrArg₂ (· * ·) (prod_congr rfl fun s hs => if_pos (mem_filter.mp hs).2)
    (prod_congr rfl fun s hs => if_neg (mem_filter.mp hs).2)

theorem discovery_support (hS : Scale D) (hF : E.F = D.F) (hζ : E.ζ = D.ζ)
    (ha : E.a < q) (hb : E.b < q) (hf : finNormSq (Ω G (unifList q)) f = 1) :
    E.SupportBound (nuPrimeExt D E.a E.b f) (D0 D) wC (1/D.c) (1/D.aMin) := by
  unfold Explorer.SupportBound Explorer.low
  rw [hF, hζ]
  intro I z Fs c hFs _
  have h := support_bound D hS E.ne ha hb hf I z Fs hFs c
  have hw : 0 ≤ Wt D I z := prod_nonneg fun i _ =>
    mul_nonneg (zero_le_one.trans (D0_spec D).2) (weight_nonneg _ _)
  refine le_trans (le_of_eq ?_) (h.trans (le_trans
    (mul_le_mul_of_nonneg_left (singletons ((Nat.zero_le E.a).trans_lt ha) hFs) hw)
    (le_of_eq ?_)))
  · rw [sum_filter, ← sum_coe_sort (Ω G (unifList q)), cyl, filter_filter, sum_filter]
    refine sum_congr rfl fun x _ => ?_
    simp only [nuPrimeExt, dif_pos x.property, supp]
    rfl
  · unfold Wt
    simp only [discovery_weight, Data.low, mul_assoc]
    rfl

private theorem prime_close (D : Data G q) (a b : ℕ)
    (hf : finNormSq (Ω G (unifList q)) f = 1) :
    ∑ x ∈ Ω G (unifList q),
      |f x ^ 2 / ((Ω G (unifList q)).card : ℝ) - nuPrimeExt D a b f x| ≤ errBound D f := by
  refine le_trans (le_of_eq ?_) (nuPrime_close D (a := a) (b := b) hf)
  unfold tvNorm
  rw [← sum_coe_sort (Ω G (unifList q))]
  refine sum_congr rfl fun x _ => ?_
  rw [abs_sub_comm]
  simp only [nuPrimeExt, dif_pos x.property, nu]

/-- One marked exploration under the initial law, with the full error
of the prescribing sweep retained explicitly. -/
theorem discovery_tail (hS : Scale D) (hK : Choice E K)
    (hF : E.F = D.F) (hζ : E.ζ = D.ζ)
    (hD : K.D0 = D0 D) (hC : K.Crel = wC) (hL : K.Clow = 1/D.c) (hH : K.CH = 1/D.aMin)
    (ha : E.a < q) (hb : E.b < q) (hf : finNormSq (Ω G (unifList q)) f = 1)
    {j : W} (hj : j ∈ E.core) (L : ℕ) :
    ∑ x : St G q with E.IsUser x.val j ∧ (L < E.Wc x.val j ∨
      K.C3 * L < E.Ψ x.val j ∨ K.C4 * L < E.leafSum x.val j K.af), nu G q f x ≤
      K.C2 E.F.η / 2^L + errBound D f := by
  have hp : ∀ x, 0 ≤ nuPrimeExt D E.a E.b f x := by
    intro x
    unfold nuPrimeExt
    split
    · exact (nuPrime_sub D hf).1 _
    · exact le_rfl
  have hs := discovery_support hS hF hζ ha hb hf
  rw [← hD, ← hC, ← hL, ← hH] at hs
  refine le_trans (le_of_eq ?_) (Explorer.explore_tail hK hj
    (fun x => f x ^ 2 / ((Ω G (unifList q)).card : ℝ)) _ _ hp
    (prime_close D E.a E.b hf) hs L)
  rw [Explorer.marked, filter_filter, sum_filter, sum_filter, ← sum_coe_sort (Ω G (unifList q))]
  rfl

end Endpoint.Sweep
