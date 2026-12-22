import Optimal.Field.Defs
import Optimal.Field.EnergyHat

/-! # Energy of additive observables on hard instances

Only singleton modes contribute on each orientation cube.  Weighted Cauchy–Schwarz
on each active tree lets us count its sites at their own inverse masses.
-/

open Finset ColoringFiveQuarters Potts Potts.CubeCalc

namespace Optimal.Field

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (A : V → Finset ℕ) {w : V → ℝ}

/-- The cost of one orientation cube, distributed over its active sites. -/
private theorem cube_additive_le (hw : ∀ i, 0 < w i) (u : V → ℕ → ℝ)
    (x : V → ℕ) (a b : ℕ) :
    4 * (∑ S ∈ (trees G A x a b).powerset,
        hat G A (fun y => ∑ i, u i (y i)) x a b S *
        hat G A (fun y => ∑ i, u i (y i)) x a b S / mmin w S) ≤
      ∑ i, if ∃ D ∈ trees G A x a b, i ∈ D then (u i a - u i b)^2 / w i else 0 := by
  let K := trees G A x a b
  let c (i : V) := (u i a - u i b)^2 / w i
  let f (y : V → ℕ) := ∑ i, u i (y i)
  have hs (S : Finset (Finset V)) (hS : S ∈ K.powerset) :
      4 * (hat G A f x a b S * hat G A f x a b S / mmin w S) ≤
        ∑ D ∈ K, if S = {D} then ∑ i ∈ D, c i else 0 := by
    rw [← mul_div_assoc, show ∀ r : ℝ, 4 * (r * r) = (2*r)^2 from fun r => by ring]
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp [mmin_empty]
    have hh := hat_additive u (G := G) (A := A) (x := x) (a := a) (b := b)
      (mem_powerset.mp hS) hne
    dsimp only [f]
    rw [hh]
    by_cases h : ∃ D ∈ K, S = {D}
    · obtain ⟨D, hD, rfl⟩ := h
      have hwin : Wins w {D} D := by simp [Wins]
      simp only [mmin_eq_of_wins hwin, singleton_inj, sum_ite_eq, if_pos hD,
        if_pos (show D ∈ trees G A x a b from hD)]
      refine (sq_sum_div_le_sum_sq_div D
        (fun i => u i (x i) - u i (Equiv.swap a b (x i))) (g := w) (fun i _ => hw i)).trans ?_
      refine sum_le_sum fun i hi => ?_
      rcases ((mem_trees_spec hD).2 i hi).1 with h | h
      · simp [h, c]
      · simp [h, c, sub_sq_comm (u i b) (u i a)]
    · push Not at h
      have hz (g : Finset V → ℝ) : (∑ D ∈ K, if S = {D} then g D else 0) = 0 :=
        sum_eq_zero fun D hD => if_neg (h D hD)
      rw [hz, hz]
      simp
  rw [mul_sum]
  refine (sum_le_sum hs).trans_eq ?_
  rw [sum_comm]
  have hd : Set.PairwiseDisjoint (K : Set (Finset V)) id :=
    fun _ hD _ hE hne => trees_disjoint hD hE hne
  calc
    _ = ∑ D ∈ K, ∑ i ∈ D, c i := by
      refine sum_congr rfl fun D hD => ?_
      rw [sum_ite_eq', if_pos (mem_powerset.mpr (singleton_subset_iff.mpr hD))]
    _ = ∑ i ∈ K.biUnion id, c i := (sum_biUnion hd).symm
    _ = _ := by
      have he : K.biUnion id = univ.filter (fun i => ∃ D ∈ K, i ∈ D) := by ext; simp
      rw [he, sum_filter]

/-- A site's contribution is supported on its own list. -/
private theorem sum_pairs_active (i : V) (d : ℕ → ℕ → ℝ) :
    (∑ p ∈ pairs A, ((active G A i p.1 p.2).card : ℝ) * d p.1 p.2) =
      ∑ a ∈ A i, ∑ b ∈ A i, if a < b then ((active G A i a b).card : ℝ) * d a b else 0 := by
  let S := (A i ×ˢ A i).filter (fun p => p.1 < p.2)
  have hs : S ⊆ pairs A := by
    intro p hp
    obtain ⟨hp', hlt⟩ := mem_filter.mp hp
    obtain ⟨ha, hb⟩ := mem_product.mp hp'
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_biUnion.mpr ⟨i, mem_univ _, ha⟩,
      mem_biUnion.mpr ⟨i, mem_univ _, hb⟩⟩, hlt⟩
  have hz (p : ℕ × ℕ) (hp : p ∈ pairs A) (hn : p ∉ S) :
      ((active G A i p.1 p.2).card : ℝ) * d p.1 p.2 = 0 := by
    have he : active G A i p.1 p.2 = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => hn ?_
      obtain ⟨D, hD, hi⟩ := (mem_filter.mp hx).2
      exact mem_filter.mpr ⟨mem_product.mpr (((mem_trees_spec hD).2 i hi).2),
        (mem_filter.mp hp).2⟩
    simp [he]
  rw [← sum_subset hs hz]
  unfold S
  rw [sum_filter, sum_product]

/-- The additive energy is bounded by counting active trees at each site. -/
theorem gen_additive_le (hw : ∀ i, 0 < w i) (u : V → ℕ → ℝ) :
    4 * (∑ x ∈ Ω G A, (∑ i, u i (x i)) * gen G A w (fun y => ∑ i, u i (y i)) x) ≤
      ∑ i, ∑ a ∈ A i, ∑ b ∈ A i, if a < b then
        ((active G A i a b).card : ℝ) * (u i a - u i b)^2 / w i else 0 := by
  let f (y : V → ℕ) := ∑ i, u i (y i)
  have hp (p : ℕ × ℕ) :
      4 * (∑ x ∈ Ω G A, ∑ S ∈ (trees G A x p.1 p.2).powerset,
        hat G A f x p.1 p.2 S * hat G A f x p.1 p.2 S / mmin w S) ≤
        ∑ i, ((active G A i p.1 p.2).card : ℝ) * ((u i p.1 - u i p.2)^2 / w i) := by
    rw [mul_sum]
    refine (sum_le_sum (fun x (_ : x ∈ Ω G A) =>
      cube_additive_le G A hw u x p.1 p.2)).trans_eq ?_
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    rfl
  rw [sum_mul_gen_eq w f f, mul_sum]
  refine (sum_le_sum fun p (_ : p ∈ pairs A) => hp p).trans_eq ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_pairs_active G A i (fun a b => (u i a - u i b)^2 / w i)]
  simp [mul_div_assoc]

end

end Optimal.Field
