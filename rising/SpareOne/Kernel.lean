import SpareOne.KernelDegree

/-!
# A lazy random walk on single-tree inversions

Uniformize the symmetric move graph at rate `n * q`. Each legitimate inversion has
one off-diagonal entry, even if there are many ways of choosing its starting vertex.
The unused proposal mass stays put, and we add a further holding probability of one half.
-/

open Finset Endpoint.Pinning ColoringFiveQuarters
open scoped Classical

namespace SpareOne

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : V → Finset ℕ) (q : ℕ)

/-- The proposal walk before lazification. -/
noncomputable def proposal (x y : V → ℕ) : ℝ :=
  (if TreeFlip G univ x y then 1 / ((Fintype.card V : ℝ) * q) else 0) +
  (if x = y then 1 - (treeNeighbors G L x).card / ((Fintype.card V : ℝ) * q) else 0)

/-- The lazy walk, with a flat transition rate on all allowed tree moves. -/
noncomputable def kernel (x y : V → ℕ) : ℝ :=
  (1 / 2 : ℝ) * ((if x = y then 1 else 0) + proposal G L q x y)

theorem kernel_of_treeFlip {x y : V → ℕ} (h : TreeFlip G univ x y) :
    kernel G L q x y = 1 / (2 * (Fintype.card V : ℝ) * q) := by
  obtain ⟨i⟩ := h.1.connected.nonempty
  have hi := (mem_filter.mp (show i.val ∈ changed univ x y from i.property)).2
  have hne : x ≠ y := fun he => hi (congrFun he i.val)
  simp only [kernel, proposal, if_pos h, if_neg hne, zero_add, add_zero]
  rw [div_mul_div_comm, one_mul, mul_assoc]

variable [Nonempty V]

theorem proposal_nonneg (hs : ∀ i, L i ⊆ range q) (hq : 0 < q)
    (x : V → ℕ) (hx : x ∈ Ω G L) (y : V → ℕ) : 0 ≤ proposal G L q x y := by
  have hn : 0 < (Fintype.card V : ℝ) * q := by positivity
  unfold proposal
  refine add_nonneg (by split_ifs <;> positivity) ?_
  split_ifs
  · apply sub_nonneg.mpr
    apply (div_le_one hn).mpr
    exact_mod_cast card_treeNeighbors_le G L q hs hx
  · exact le_rfl

omit [Nonempty V] in
theorem proposal_row_sum (x : V → ℕ) (hx : x ∈ Ω G L) :
    ∑ y ∈ Ω G L, proposal G L q x y = 1 := by
  unfold proposal
  rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
  simp only [sum_ite_eq, if_pos hx, treeNeighbors]
  ring

omit [Nonempty V] in
theorem proposal_symm (x y : V → ℕ) : proposal G L q x y = proposal G L q y x := by
  have h : TreeFlip G univ x y ↔ TreeFlip G univ y x := ⟨TreeFlip.symm, TreeFlip.symm⟩
  unfold proposal
  rw [h]
  by_cases he : x = y
  · rw [he]
  · rw [if_neg he, if_neg (Ne.symm he)]

/-- The walk is reversible with respect to the uniform coloring law and has
nonnegative spectrum. This holds for arbitrary lists inside the given palette. -/
theorem kernel_isRevPSD (hs : ∀ i, L i ⊆ range q) (hq : 0 < q) :
    IsRevPSDChain (Ω G L) (kernel G L q) where
  nonneg := by
    intro x hx y _
    exact mul_nonneg (by norm_num) <| add_nonneg (by split_ifs <;> norm_num)
      (proposal_nonneg G L q hs hq x hx y)
  row_sum := by
    intro x hx
    unfold kernel
    rw [← mul_sum, sum_add_distrib, proposal_row_sum G L q x hx]
    simp [hx]
    ring
  symm := by
    intro x _ y _
    unfold kernel
    rw [proposal_symm G L q x y]
    by_cases h : x = y <;> simp [h, Ne.symm]
  psd := lazy_psd_of_rev
    (fun x hx y _ => proposal_nonneg G L q hs hq x hx y)
    (proposal_row_sum G L q)
    (fun x _ y _ => proposal_symm G L q x y)

end SpareOne
