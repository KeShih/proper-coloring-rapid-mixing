import Endpoint.Tree

/-! # Turning the pinned tree variance estimate into a gap for a single-tree chain -/

open Finset ColoringFiveQuarters Endpoint.Pinning

namespace SpareOne

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset ℕ}

/-- A symmetric stochastic kernel with weight at least γ on every directed
tree inversion has gap at least γ whenever every spare is at least one.
The factor of two for the two directions is already in the tree estimate. -/
theorem gap_of_tree_weight (ht : TreeBound G L)
    (hne : (Ω G L).Nonempty)
    (hsp : ∀ σ i, 1 ≤ spare G L univ σ i)
    {M : (V → ℕ) → (V → ℕ) → ℝ} (hM : IsRevPSDChain (Ω G L) M)
    {γ : ℝ} (hγ : 0 ≤ γ)
    (hweight : ∀ x ∈ Ω G L, ∀ y ∈ Ω G L, TreeFlip G univ x y → γ ≤ M x y) :
    HasChainGap (Ω G L) M γ := by
  obtain ⟨σ, hσ⟩ := hne
  have hp : pinned G L univ σ = Ω G L := by ext; simp [pinned]
  have hsub : inversions G L univ σ ⊆ Ω G L ×ˢ Ω G L := by
    intro e he
    rw [mem_product, ← hp]
    exact (mem_inversions.mp he).1
  intro f
  have hvar := ht univ σ hσ f
  rw [hp] at hvar
  refine (mul_le_mul_of_nonneg_left hvar hγ).trans ?_
  rw [rev_dirichlet_eq_sum_sq hM.row_sum hM.symm f, ← mul_div_assoc, mul_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  let E := fun e : (V → ℕ) × (V → ℕ) => M e.1 e.2 * (f e.1 - f e.2)^2
  have he : ∑ x ∈ Ω G L, ∑ y ∈ Ω G L, M x y * (f x - f y)^2 =
      ∑ e ∈ Ω G L ×ˢ Ω G L, E e := (sum_product _ _ E).symm
  rw [he]
  have h0 (e) (he : e ∈ Ω G L ×ˢ Ω G L) : 0 ≤ M e.1 e.2 :=
    hM.nonneg _ (mem_product.mp he).1 _ (mem_product.mp he).2
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub
    (fun e he _ => mul_nonneg (h0 e he) (sq_nonneg _)))
  refine sum_le_sum fun e he' => ?_
  have hflip := (mem_inversions.mp he').2
  obtain ⟨hx, hy⟩ := mem_product.mp (hsub he')
  obtain ⟨⟨i, hi⟩⟩ := hflip.1.connected.nonempty
  have hsum : 1 ≤ ∑ j ∈ changed univ e.1 e.2, spare G L univ σ j :=
    (hsp σ i).trans (single_le_sum (f := spare G L univ σ)
      (fun j _ => zero_le_one.trans (hsp σ j)) hi)
  exact mul_le_mul (hweight e.1 hx e.2 hy hflip)
    (div_le_self (sq_nonneg _) hsum) (div_nonneg (sq_nonneg _) (zero_le_one.trans hsum))
    (h0 e (hsub he'))

end SpareOne
