import Potts.Toggle.CubeLe

/-! # Localization and assembly of the toggle

At an admitted state only the pair `{x u, x v}` sees the new edge, so the
squared generator difference is the sum over pairs of squared pair-operator
differences (at most one is nonzero). Summing the per-pair `excess` over all
states and pairs gives exactly `2 Σ_{Ω⁺} (L⁻f - L⁺f)² + C⁺ - C⁻`, and for
each pair the sum over states is a cube average (`sum_cube`) of per-cube
sums that are nonpositive by `cube_le`.
-/

open Finset ColoringFiveQuarters

namespace Potts.Toggle

noncomputable section

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem sq_sum_eq_sum_sq {ι : Type*} (s : Finset ι) (F : ι → ℝ)
    (hF : ∀ p ∈ s, ∀ q ∈ s, F p ≠ 0 → F q ≠ 0 → p = q) :
    (∑ p ∈ s, F p) ^ 2 = ∑ p ∈ s, F p ^ 2 := by
  classical
  by_cases hex : ∃ p ∈ s, F p ≠ 0
  · obtain ⟨p, hp, hFp⟩ := hex
    have h0 : ∀ q ∈ s, q ≠ p → F q = 0 := fun q hq hqp => by
      by_contra hq'
      exact hqp (hF q hq p hp hq' hFp)
    rw [sum_eq_single p h0 (fun h' => absurd hp h'),
      sum_eq_single p (fun q hq hqp => by rw [h0 q hq hqp]; ring) (fun h' => absurd hp h')]
  · push Not at hex
    rw [sum_eq_zero hex, sum_eq_zero fun p hp => by rw [hex p hp]; ring]
    ring

theorem pair_eq_of_mem {p q : ℕ × ℕ} (hp : p.1 < p.2) (hq : q.1 < q.2) {c d : ℕ}
    (hcd : c ≠ d) (hcp : c = p.1 ∨ c = p.2) (hdp : d = p.1 ∨ d = p.2)
    (hcq : c = q.1 ∨ c = q.2) (hdq : d = q.1 ∨ d = q.2) : p = q := by
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  simp only at hp hq hcp hdp hcq hdq
  rcases hcp with h1 | h1 <;> rcases hdp with h2 | h2 <;> rcases hcq with h3 | h3 <;>
    rcases hdq with h4 | h4 <;> first | exact absurd (h1.trans h2.symm) hcd |
      exact Prod.ext (by simp only; omega) (by simp only; omega)

theorem swap_mem_pair_iff {a b c : ℕ} :
    (Equiv.swap a b c = a ∨ Equiv.swap a b c = b) ↔ (c = a ∨ c = b) := by
  constructor
  · intro hc
    have := swap_mem_pair' (a := a) (b := b) hc
    rwa [Equiv.swap_apply_self] at this
  · exact swap_mem_pair'

theorem flip_mem_pair_iff (x : V → ℕ) (a b : ℕ) (T : Finset (Finset V)) (i : V) :
    (flip x a b T i = a ∨ flip x a b T i = b) ↔ (x i = a ∨ x i = b) := by
  rw [flip_at]
  split_ifs
  · exact swap_mem_pair_iff
  · exact Iff.rfl

section General

variable {G G' : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G'.Adj] {u v : V}
  {L : V → Finset ℕ} {w : V → ℝ} {f : (V → ℕ) → ℝ}

/-- At an admitted state the generator difference is localized at one pair. -/
theorem gen_diff_sq (h : OneEdge G G' u v) {x : V → ℕ} (hx : x ∈ Ω G' L) :
    (gen G L w f x - gen G' L w f x) ^ 2 =
      ∑ p ∈ pairs L, (pairOp G L w f x p.1 p.2 - pairOp G' L w f x p.1 p.2) ^ 2 := by
  have hne : x u ≠ x v := ((mem_Ω_iff_of_oneEdge h x).mp hx).2
  unfold gen
  rw [← sum_sub_distrib]
  apply sq_sum_eq_sum_sq
  have key : ∀ p ∈ pairs L,
      pairOp G L w f x p.1 p.2 - pairOp G' L w f x p.1 p.2 ≠ 0 →
        p.1 < p.2 ∧ (x u = p.1 ∨ x u = p.2) ∧ (x v = p.1 ∨ x v = p.2) := by
    intro p hp hd
    refine ⟨(mem_filter.mp hp).2, ?_⟩
    by_contra hs
    apply hd
    have ht := trees_eq_of_not_support (L := L) (x := x) (a := p.1) (b := p.2) h hs
    rw [(pairOp_pc_of_trees_eq (w := w) (f := f) ht).1, sub_self]
  intro p hp q hq hdp hdq
  obtain ⟨hp1, hpu, hpv⟩ := key p hp hdp
  obtain ⟨hq1, hqu, hqv⟩ := key q hq hdq
  exact pair_eq_of_mem hp1 hq1 hne hpu hpv hqu hqv

/-- The per-pair excess summed over all states is nonpositive. -/
theorem sum_excess_le (h : OneEdge G G' u v) (hnadj : ¬ G.Adj u v) (hw : ∀ i, 0 < w i)
    {a b : ℕ} (hab : a ≠ b) :
    ∑ x ∈ Ω G L, excess G G' u v L w f a b x ≤ 0 := by
  rw [sum_cube (H := G) hab]
  refine sum_nonpos fun y hy => div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
  by_cases hs : (y u = a ∨ y u = b) ∧ (y v = a ∨ y v = b)
  · exact cube_le h hnadj hw hs.1 hs.2
  · refine le_of_eq (sum_eq_zero fun T hT => ?_)
    have hT' := mem_powerset.mp hT
    refine excess_of_not_support w f h (flip_mem hy hT') ?_
    rwa [flip_mem_pair_iff, flip_mem_pair_iff]

/-- The excess of a state summed over the pairs. -/
theorem sum_pairs_excess (h : OneEdge G G' u v) {x : V → ℕ} :
    ∑ p ∈ pairs L, excess G G' u v L w f p.1 p.2 x =
      (if x ∈ Ω G' L then 2 * (gen G L w f x - gen G' L w f x) ^ 2 +
          (cur G' L w f u x + cur G' L w f v x) else 0) -
        (cur G L w f u x + cur G L w f v x) := by
  unfold excess
  rw [sum_sub_distrib, cur_eq_sum_pc, cur_eq_sum_pc, sum_add_distrib]
  congr 1
  split_ifs with hx
  · rw [gen_diff_sq h hx, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  · exact sum_const_zero

theorem toggle_general (h : OneEdge G G' u v) (hnadj : ¬ G.Adj u v) (hw : ∀ i, 0 < w i)
    (f : (V → ℕ) → ℝ) :
    2 * ∑ x ∈ Ω G' L, (gen G L w f x - gen G' L w f x) ^ 2 +
      (J G' L w f u + J G' L w f v) ≤ J G L w f u + J G L w f v := by
  have hsub : Ω G' L ⊆ Ω G L := fun x hx => ((mem_Ω_iff_of_oneEdge h x).mp hx).1
  have htot : ∑ x ∈ Ω G L, ∑ p ∈ pairs L, excess G G' u v L w f p.1 p.2 x ≤ 0 := by
    rw [sum_comm]
    refine sum_nonpos fun p hp => sum_excess_le h hnadj hw ?_
    exact ne_of_lt (mem_filter.mp hp).2
  simp only [sum_pairs_excess h] at htot
  rw [sum_sub_distrib, sum_ite_mem, inter_eq_right.mpr hsub] at htot
  simp only [sum_add_distrib, ← mul_sum] at htot
  unfold J
  linarith

end General

/-- The hard graphs before and after inserting `uv` differ by one edge. -/
theorem oneEdge_hard (S : Finset (Sym2 V)) {u v : V} (huv : u ≠ v) :
    OneEdge (hard S) (hard (insert s(u, v) S)) u v := by
  intro i j
  rw [hard_adj, hard_adj, mem_insert]
  constructor
  · rintro ⟨hs | hs, hij⟩
    · exact Or.inr hs
    · exact Or.inl ⟨hs, hij⟩
  · rintro (⟨hs, hij⟩ | hs)
    · exact ⟨Or.inr hs, hij⟩
    · refine ⟨Or.inl hs, fun hij => huv ?_⟩
      subst hij
      rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

theorem not_adj_hard (S : Finset (Sym2 V)) {u v : V} (he : s(u, v) ∉ S) :
    ¬ (hard S).Adj u v := fun hadj => he (hard_adj.mp hadj).1

end

end Potts.Toggle
