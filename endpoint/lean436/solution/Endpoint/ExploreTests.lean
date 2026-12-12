import Endpoint.ExploreWeights
import Mathlib.Algebra.Order.Field.GeomSum

/-! # Counting tested positions in the original exploration -/

namespace Endpoint.Explore

open Finset Real

noncomputable section

variable {I B J Z : Type*} [Fintype Z]

/-- The large-incidence test contains at most q positions once the
boundary coefficient is at most the large-incidence cutoff. -/
theorem large_count (positions : Finset I) (d : I → ℝ) (ξ : ℝ) (q : ℕ)
    (hξ : 0 < ξ) (hq : 0 < q)
    (hd : ∀ i ∈ positions, 0 ≤ d i)
    (hbd : ∑ i ∈ positions, d i ≤ ξ * q * q) :
    (positions.filter fun i => ξ * q < d i).card ≤ q := by
  let T := positions.filter fun i => ξ * q < d i
  have hs : ∑ _i ∈ T, ξ * q ≤ ∑ i ∈ positions, d i := by
    refine (sum_le_sum (s := T) (g := d) fun i hi => (mem_filter.mp hi).2.le).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i hi _ => hd i hi
  have hh := hs.trans hbd
  rw [sum_const, nsmul_eq_mul, mul_comm (T.card : ℝ)] at hh
  exact Nat.cast_le.mp (le_of_mul_le_mul_left hh (by positivity : 0 < ξ * q))

/-- Counting users at a successful bin controls both the size of its
test and the unary length of its index. -/
theorem small_count (V fresh : Finset I) (q ℓ : ℕ) (Q : ℝ)
    (hq : 0 < q) (hQ : 1 ≤ Q)
    (hs : ⌈Q * (V.card / (q : ℝ) + ℓ + 1)⌉₊ ≤ fresh.card) :
    V.card ≤ q * fresh.card ∧ ℓ + 1 ≤ fresh.card := by
  have h : V.card / (q : ℝ) + ℓ + 1 ≤ fresh.card := by
    refine le_trans (le_mul_of_one_le_left (by positivity) hQ) ?_
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hs)
  constructor
  · have ht : V.card / (q : ℝ) ≤ fresh.card := by linarith
    have hc := (div_le_iff₀ (by positivity : (0:ℝ) < q)).mp ht
    rw [Nat.mul_comm]
    exact_mod_cast hc
  · have hc : (ℓ : ℝ) + 1 ≤ fresh.card := by
      linarith [show 0 ≤ V.card / (q : ℝ) by positivity]
    exact_mod_cast hc

variable [DecidableEq I]

/-- Direct tests are indexed by the discovered users, large tests by
discovered islands, and small tests by successful bins. The sets of users
newly discovered by two different successful bins are disjoint. -/
theorem tested_count (users : Finset I) (islands : Finset B) (bins : Finset J)
    (direct : I → Finset I) (large : B → Finset I) (small fresh : J → Finset I)
    (tested : Finset I) (q : ℕ) (hm : islands.card ≤ users.card)
    (hd : ∀ i ∈ users, (direct i).card ≤ q)
    (hl : ∀ i ∈ islands, (large i).card ≤ q)
    (hs : ∀ j ∈ bins, (small j).card ≤ q * (fresh j).card)
    (hf : ∀ j ∈ bins, fresh j ⊆ users)
    (hdis : Set.PairwiseDisjoint (bins : Set J) fresh)
    (hcover : tested ⊆ users.biUnion direct ∪ islands.biUnion large ∪ bins.biUnion small) :
    tested.card ≤ 3 * q * users.card := by
  have hd' : (users.biUnion direct).card ≤ users.card * q := by
    simpa using (card_biUnion_le.trans (sum_le_sum hd))
  have hl' : (islands.biUnion large).card ≤ users.card * q := by
    refine le_trans ?_ (Nat.mul_le_mul_right q hm)
    simpa using (card_biUnion_le.trans (sum_le_sum hl))
  have hs' : (bins.biUnion small).card ≤ q * users.card := by
    refine (card_biUnion_le.trans (sum_le_sum hs)).trans ?_
    rw [← mul_sum, ← card_biUnion hdis]
    exact Nat.mul_le_mul_left q (card_le_card (biUnion_subset.mpr hf))
  refine (card_le_card hcover).trans ((card_union_le _ _).trans ?_)
  refine (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add hd' hl')) hs').trans ?_
  exact le_of_eq (by ring)

/-- The total exterior exponential excess is bounded by 3 M W when
the one-row moment is at most M/q. The tested sets are disjoint across
islands, although the successful stages may test the same position. -/
theorem tested_shadow (islands : Finset B) (Y V : B → Finset I)
    (N : B → I → Finset I) (tested : Finset I)
    (q W : ℕ) (M : ℝ) (hM : 0 ≤ M) (hq : 0 < q)
    (hsize : tested.card ≤ 3 * q * W) (hv : ∀ b ∈ islands, V b ⊆ tested)
    (hdis : Set.PairwiseDisjoint (islands : Set B) V)
    (hN : ∀ b i j, j ∈ N b i → i ∈ N b j)
    (w : B → Z → ℝ) (rows : B → Z → Finset I)
    (hw : ∀ b z, 0 ≤ w b z) (hY : ∀ b z, rows b z ⊆ Y b)
    (hh : ∀ b ∈ islands, ∀ i ∈ Y b, hit (w b) (rows b) 1 i ≤ M / q) :
    ∑ b ∈ islands, ∑ z, w b z *
      (exp (∑ i ∈ rows b z, shadow (N b) (V b) i) - 1) ≤ 3 * M * W := by
  refine (sum_le_sum fun b hb => shadow_exp (N b) (Y b) (V b) (hN b)
    (w b) (rows b) (M / q) (by positivity) (hw b) (hY b) (hh b hb)).trans ?_
  rw [← mul_sum, ← Nat.cast_sum, ← card_biUnion hdis]
  have ht := (card_le_card (biUnion_subset.mpr hv)).trans hsize
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr ht)
    (by positivity : 0 ≤ M / q)).trans ?_
  push_cast
  exact le_of_eq (by field_simp)

/-- Sum the initial costs over all pattern sizes. At a fixed size the
parentheses, group ends, stage types and unary bin indices fit in six
bits per user. Each pattern has already been tilted by 2^W. -/
theorem pattern_sum {P : Type*} (patterns : Finset P) (W : P → ℕ)
    (code : ∀ k : ℕ, P → (Fin (6*k) → Bool))
    (hinj : ∀ k, Set.InjOn (code k) ↑(patterns.filter fun p => W p = k))
    (mass : P → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (hc : ∀ p ∈ patterns, mass p ≤ A * (1 / 128 : ℝ)^W p) :
    ∑ p ∈ patterns, mass p ≤ 2 * A := by
  classical
  let n := patterns.sup W + 1
  have hmap (p : P) (hp : p ∈ patterns) : W p ∈ range n :=
    mem_range.mpr (Nat.lt_succ_of_le (le_sup hp))
  rw [← sum_fiberwise_of_maps_to hmap]
  calc
    _ ≤ ∑ k ∈ range n, A * (1 / 2 : ℝ)^k := by
      apply sum_le_sum
      intro k _
      let T := patterns.filter fun p => W p = k
      have ht : T.card ≤ 64^k := by
        rw [← card_image_of_injOn (hinj k)]
        refine (card_le_univ _).trans ?_
        simp [pow_mul]
      have hc' : ∑ p ∈ T, mass p ≤ ∑ _p ∈ T, A * (1 / 128 : ℝ)^k :=
        sum_le_sum fun p hp => by
          obtain ⟨hp', hk⟩ := mem_filter.mp hp
          simpa [hk] using hc p hp'
      refine hc'.trans ?_
      rw [sum_const, nsmul_eq_mul]
      have ht' : (T.card : ℝ) ≤ 64^k := by exact_mod_cast ht
      refine (mul_le_mul_of_nonneg_right ht' (by positivity : 0 ≤ A * (1/128:ℝ)^k)).trans ?_
      rw [mul_left_comm, ← mul_pow]
      norm_num
    _ ≤ _ := by
      rw [← mul_sum, mul_comm (2:ℝ)]
      refine mul_le_mul_of_nonneg_left ?_ hA
      have hg := geom_sum_Ico_le_of_lt_one (m := 0) (n := n)
        (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
      norm_num [Nat.Ico_zero_eq_range] at hg
      exact hg

end

end Endpoint.Explore
