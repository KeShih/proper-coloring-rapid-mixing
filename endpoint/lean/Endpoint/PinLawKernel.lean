import Endpoint.PinLawDefs
import Endpoint.PinLawWeight

/-! # Joint law of the pin observations and the original coloring -/

open Finset ColoringFiveQuarters
namespace Endpoint.PinLaw

noncomputable section
variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

def weight (H : Finset V) (l : ℕ) (S : Finset V) : ℝ := draw H (H.card - l) S

def kernel (H : Finset V) (l : ℕ) (x : V → C) (z : Pin V C) : ℝ :=
  if observe z.1 x = z then weight H l z.1 else 0

def prob (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)
    (H : Finset V) (l : ℕ) (z : Pin V C) : ℝ :=
  weight H l z.1 * (space G L z).card / (Ω G L).card

lemma weight_nonneg (H : Finset V) (l : ℕ) (S : Finset V) : 0 ≤ weight H l S :=
  draw_nonneg _ _ _

lemma kernel_nonneg (H : Finset V) (l : ℕ) (x : V → C) (z : Pin V C) :
    0 ≤ kernel H l x z := by
  unfold kernel
  split
  · exact weight_nonneg _ _ _
  · exact le_rfl

lemma prob_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)
    (H : Finset V) (l : ℕ) (z : Pin V C) : 0 ≤ prob G L H l z :=
  div_nonneg (mul_nonneg (weight_nonneg ..) (by positivity)) (by positivity)

lemma kernel_mem {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset C}
    {H : Finset V} {l : ℕ} {x : V → C} {z : Pin V C}
    (hx : x ∈ Ω G L) (hk : kernel H l x z ≠ 0) :
    x ∈ space G L z := by
  refine mem_space.mpr ⟨hx, ?_⟩
  by_contra h
  exact hk (if_neg h)

lemma kernel_support {H : Finset V} {l : ℕ} {x : V → C} {z : Pin V C}
    (hk : kernel H l x z ≠ 0) : z.1 ⊆ H ∧ z.1.card = H.card - l := by
  unfold kernel weight at hk
  split at hk
  · exact draw_support hk
  · contradiction

theorem kernel_marginal (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)
    (H : Finset V) (l : ℕ) (z : Pin V C) :
    finE (Ω G L) (fun x => kernel H l x z) = prob G L H l z := by
  unfold finE kernel prob space
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

theorem kernel_given (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)
    (H : Finset V) (l : ℕ) (z : Pin V C) (f : (V → C) → ℝ) :
    finE (Ω G L) (fun x => kernel H l x z * f x) =
      prob G L H l z * finE (space G L z) f := by
  unfold finE kernel prob
  simp only [ite_mul,zero_mul]
  rw [← sum_filter, ← mul_sum]
  change (weight H l z.1 * ∑ x ∈ space G L z, f x) / _ = _
  rcases (space G L z).eq_empty_or_nonempty with h|h
  · simp [h]
  have hc : ((space G L z).card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr h).ne'
  rw [div_mul_eq_mul_div, mul_assoc, mul_div_cancel₀ _ hc]

variable [Fintype C]

lemma kernel_sum_apply (H : Finset V) (l : ℕ) (x : V → C) (g : Pin V C → ℝ) :
    ∑ z, kernel H l x z * g z = ∑ S, weight H l S * g (observe S x) := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun S _ => ?_
  have h (y : V → Option C) : observe S x = (S,y) ↔ (observe S x).2 = y :=
    ⟨fun h => congrArg Prod.snd h, fun h => Prod.ext rfl h⟩
  simp only [kernel,h,ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true]
  rfl

theorem sum_kernel (H : Finset V) (l : ℕ) (x : V → C) :
    ∑ z, kernel H l x z = 1 := by
  simpa only [mul_one] using (kernel_sum_apply H l x (fun _ => 1)).trans
    (by simpa [weight] using draw_sum H (H.card - l) (Nat.sub_le ..))

lemma sum_prob_apply (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)
    (H : Finset V) (l : ℕ) (g : Pin V C → ℝ) :
    ∑ z, prob G L H l z * g z =
      ∑ S, weight H l S * finE (Ω G L) (fun x => g (observe S x)) := by
  simp_rw [← kernel_marginal, finE, div_mul_eq_mul_div, mul_div_assoc', sum_mul, mul_sum]
  rw [← sum_div, ← sum_div, sum_comm, sum_comm (s := univ) (t := Ω G L)]
  exact congrArg (· / ((Ω G L).card : ℝ)) (sum_congr rfl fun x _ => kernel_sum_apply H l x g)

theorem sum_prob (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)
    (H : Finset V) (l : ℕ) (hne : (Ω G L).Nonempty) :
    ∑ z, prob G L H l z = 1 := by
  have e := sum_prob_apply G L H l (fun _ => 1)
  simp only [mul_one,finE_const _ hne] at e
  exact e.trans (draw_sum H _ (Nat.sub_le ..))

end
end Endpoint.PinLaw
