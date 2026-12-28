import Proofs.EstExtend
import Proofs.EstCount

/-!
# Est: the product formula of Lemma 11.2, with no hypotheses left

`Proofs/EstCount.lean` proves `partialCount_eq_prod` assuming the greedy
extension `hext`, and `Proofs/EstExtend.lean` proves exactly that statement as
`exists_blank_agreeing`.  Here the two are composed, giving the unconditional

`partialCount C = ∏_{j < |C| - 1} t_j`,

the formula `P_C = ∏_{i ≠ r} t_i` of Lemma 11.2, for every failed hard
component `C`, with `r` its least vertex and `t_j` the number of hard
neighbours of the `j`-th vertex that are still later in the breadth-first order.

The two size facts the manuscript records next to the formula — "each `P_C` is a
product of at most `n` integers bounded by `n`" — are `later_le_n` and
`one_le_later`; together with `partialCount_prod` they are what an
implementation needs to evaluate `partialCount` in polynomial time, in place of
the exponential sum over `proper`.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Est
open Forest Forest.Estimator

/-- **The product formula.** -/
theorem partialCount_prod (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η)
    (hη1 : s.η < 1) {C : Finset (Fin s.g.n)} (hC : C ∈ s.failed) (hne : C.Nonempty) :
    s.partialCount C
      = ∏ j ∈ Finset.range ((hardOrder s (C.min' hne)).length - 1), later s (C.min' hne) j :=
  partialCount_eq_prod s hvalid hη0 hη1 hC hne
    (fun _ hi _ hx => exists_blank_agreeing s hvalid hη0 hη1 hC (C.min'_mem hne) hi hx)

/-- Every factor is at most the number of vertices. -/
theorem later_le_n (s : Estimator.Setup) (r : Fin s.g.n) (i : ℕ) :
    later s r i ≤ s.g.n := by
  have h := Finset.card_le_univ (laterNbr s r i)
  rwa [Fintype.card_fin] at h

/-- The number of factors is at most the number of vertices. -/
theorem hardOrder_length_le_n (s : Estimator.Setup) (r : Fin s.g.n) :
    (hardOrder s r).length ≤ s.g.n := by
  rw [hardOrder_length]
  have h := Finset.card_le_univ (cls s r)
  rwa [Fintype.card_fin] at h

/-- Every factor of the product is positive, so the product is positive.  This
reproves `partialCount_pos` through the formula. -/
theorem later_pos_of_lt (s : Estimator.Setup) (r : Fin s.g.n) {j : ℕ}
    (hj : j < (hardOrder s r).length - 1) : 0 < later s r j := by
  have hjlen : j < (hardOrder s r).length := by
    have := hardOrder_length_pos s r
    omega
  exact one_le_later s r hjlen (ext_ne_blank s r hj)

end Forest.Est
