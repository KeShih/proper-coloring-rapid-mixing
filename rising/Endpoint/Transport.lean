import Endpoint.Forest

/-! # Transport of the weighted forest inequality -/

open Finset

namespace Endpoint.Forest

variable {V S S' K K' : Type*} [Fintype S] [Fintype S'] [Fintype K] [Fintype K']

def Energy (A : K → S → ℝ) (D : K → Finset (Finset V)) (r w : V → ℝ) : Prop :=
  ∀ c : K → Finset V, Wins D (fun d => ∑ i ∈ d, w i) c →
    ∀ f, let a := slow A (fun k => ∑ i ∈ c k, w i) f
         cost (fun k => ∑ i ∈ c k, r i) a ≤ 2 * ∑ x, (total A a x)^2

/-- Only sites of marked trees have to keep their spare. -/
theorem Energy.transport {A : K → S → ℝ} {A' : K' → S' → ℝ}
    {D : K → Finset (Finset V)} {D' : K' → Finset (Finset V)}
    {r r' w : V → ℝ} (h : Energy A' D' r' w) (j : K ≃ K') (p : S ≃ S')
    (ha : ∀ k x, A k x = A' (j k) (p x)) (hd : ∀ k, D k = D' (j k))
    (hr : ∀ k, ∀ d ∈ D k, ∀ i ∈ d, r i = r' i) : Energy A D r w := by
  intro c hc f a
  let c' := c ∘ j.symm
  let f' := f ∘ p.symm
  let b := slow A' (fun k => ∑ i ∈ c' k, w i) f'
  have hwin : Wins D' (fun d => ∑ i ∈ d, w i) c' := by
    intro l
    obtain ⟨k, rfl⟩ := j.surjective l
    rw [← hd k, show c' (j k) = c k by simp [c']]
    exact hc k
  have he (k : K) : a k = b (j k) := by
    have ht : coeff A f k = coeff A' f' (j k) := by
      unfold coeff
      rw [← Equiv.sum_comp p (fun x => A' (j k) x * f' x)]
      simp [ha, f']
    simp only [a, b, slow, ht, c', Function.comp_apply, Equiv.symm_apply_apply]
  have hv (x : S) : total A a x = total A' b (p x) := by
    unfold total
    rw [← Equiv.sum_comp j (fun k => A' k (p x) * b k)]
    simp only [ha, he]
  have hcost : cost (fun k => ∑ i ∈ c k, r i) a = cost (fun k => ∑ i ∈ c' k, r' i) b := by
    unfold cost
    rw [← Equiv.sum_comp j (fun k => (∑ i ∈ c' k, r' i) * b k ^ 2)]
    refine sum_congr rfl fun k _ => ?_
    simp only [he, c', Function.comp_apply, Equiv.symm_apply_apply]
    exact congrArg (fun z => z * b (j k) ^ 2) (sum_congr rfl (hr k (c k) (hc k).1))
  rw [hcost]
  simp_rw [hv]
  rw [Equiv.sum_comp p (fun x => total A' b x ^ 2)]
  exact h c' hwin f'

end Endpoint.Forest
