import Endpoint.Geometry
import Endpoint.ExploreTests

/-! # Exterior singletons in the discovery process

Every discovered user pays for at most one neighborhood of direct tests.
The other tests and the exterior singleton weights are charged to island
boundaries. All quantities below use the original graph.
-/

namespace Endpoint.Explore

open Finset Real Geometry

noncomputable section

variable {V B : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ} {b a ξ C : ℝ}

theorem direct_card (R : Finset V) (hd : Bounded G q) :
    (R.biUnion (fun v => G.neighborFinset v)).card ≤ q * R.card := by
  have h (v : V) : (G.neighborFinset v).card ≤ q := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact Nat.cast_le (α := ℝ) |>.mp (by linarith [hd v])
  simpa [mul_comm] using card_biUnion_le.trans (sum_le_sum (s := R) fun v _ => h v)

theorem test_boundary (Y P : Finset V) (hP : P ⊆ Yᶜ)
    (hbd : edges G Y Yᶜ ≤ b * (q : ℝ)^2) :
    edges G P Y ≤ b * (q : ℝ)^2 := by
  rw [edges_comm]
  exact (edges_mono_right G Y hP).trans hbd

/-- Large tests can be charged at the same rate as a single direct test. -/
theorem large_card (Y P : Finset V) (hq : 0 < q) (hξ : 0 < ξ) (hb : b ≤ ξ)
    (hbd : edges G Y Yᶜ ≤ b * (q : ℝ)^2) (hP : P ⊆ Yᶜ) :
    (P.filter fun v => ξ*q < degreeIn G Y v).card ≤ q := by
  refine large_count P (degreeIn G Y) ξ q hξ hq (fun i _ => degreeIn_nonneg G Y i) ?_
  rw [mul_assoc, ← sq]
  exact (test_boundary G Y P hP hbd).trans (mul_le_mul_of_nonneg_right hb (sq_nonneg _))

/-- Exact decomposition for disjoint island rows. -/
theorem island_incidence_sum (H : Finset V) (U : Finset B) (Y : B → Finset V)
    (hdis : Set.PairwiseDisjoint (U : Set B) Y) :
    edges G H (U.biUnion Y) = ∑ i ∈ U, edges G H (Y i) := by
  rw [edges_comm, edges, sum_biUnion hdis]
  exact sum_congr rfl fun i _ => edges_comm G (Y i) H

theorem exterior_incidence (H R : Finset V) (U : Finset B) (Y : B → Finset V)
    (hb : 0 ≤ b) (hm : U.card ≤ R.card) (hdis : Set.PairwiseDisjoint (U : Set B) Y)
    (hext : ∀ i ∈ U, H ⊆ (Y i)ᶜ)
    (hbd : ∀ i ∈ U, edges G (Y i) (Y i)ᶜ ≤ b * (q : ℝ)^2) :
    edges G H (U.biUnion Y) ≤ b * (q : ℝ)^2 * R.card := by
  rw [island_incidence_sum G H U Y hdis]
  refine (sum_le_sum fun i hi => test_boundary G (Y i) H (hext i hi) (hbd i hi)).trans ?_
  rw [sum_const, nsmul_eq_mul, mul_comm (U.card : ℝ)]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) (by positivity)

/-- Singleton positions that must be moved if they use the marked colors. -/
def leafSet (H R I : Finset V) (q : ℕ) (a : ℝ) :=
  H ∩ (R.biUnion (fun v => G.neighborFinset v) ∪ H.filter fun s => a*q/2 < degreeIn G I s)

/-- The first summand records a required move. The second records all
incidences to the discovered islands, even for users outside the leaf set. -/
def leafWeight (H R I : Finset V) (q : ℕ) (a : ℝ) (s : V) : ℝ :=
  (if s ∈ leafSet G H R I q a then 1 else 0) + degreeIn G I s / q

theorem leafWeight_nonneg (H R I : Finset V) (q : ℕ) (a : ℝ) (s : V) :
    0 ≤ leafWeight G H R I q a s := by
  exact add_nonneg (by split <;> norm_num) (div_nonneg (degreeIn_nonneg G I s) (Nat.cast_nonneg _))

theorem leafWeight_le_two (H R I : Finset V) (a : ℝ) (s : V)
    (hq : 0 < q) (hd : Bounded G q) : leafWeight G H R I q a s ≤ 2 := by
  have h := (div_le_one (by positivity : (0 : ℝ) < q)).mpr (hd.row I s)
  unfold leafWeight
  split <;> linarith

theorem sum_leafWeight (H R I E : Finset V) (q : ℕ) (a : ℝ) :
    ∑ s ∈ E, leafWeight G H R I q a s =
      ((E ∩ leafSet G H R I q a).card : ℝ) + edges G E I / q := by
  simp only [leafWeight, sum_add_distrib, sum_boole, filter_mem_eq_inter, edges, sum_div]

/-- On the actual exterior user set, the leaf statistic counts required moves
plus the sum of the individual island incidences divided by the palette size. -/
theorem user_leafWeight (H R E : Finset V) (U : Finset B) (Y : B → Finset V)
    (q : ℕ) (a : ℝ) (hdis : Set.PairwiseDisjoint (U : Set B) Y) :
    ∑ s ∈ E, leafWeight G H R (U.biUnion Y) q a s =
      ((E ∩ leafSet G H R (U.biUnion Y) q a).card : ℝ) +
      ∑ i ∈ U, edges G E (Y i) / q := by
  rw [sum_leafWeight, island_incidence_sum G E U Y hdis, sum_div]

theorem leafSet_size (H R I : Finset V) (hq : 0 < q) (ha : 0 < a)
    (hd : Bounded G q) (he : edges G H I ≤ b * (q : ℝ)^2 * R.card) :
    ((leafSet G H R I q a).card : ℝ) / q ≤ (1 + 2*b/a)*R.card := by
  let T := H.filter fun s => a*q/2 < degreeIn G I s
  have ht : (T.card : ℝ) * (a*q/2) ≤ edges G H I := by
    have h (s : V) (hs : s ∈ T) : a*q/2 ≤ degreeIn G I s := (mem_filter.mp hs).2.le
    simpa using (sum_le_sum h).trans (edges_mono_left G (filter_subset _ H) I)
  have ht' : (T.card : ℝ) ≤ 2*b/a*R.card*q := by
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < a*q/2)
    refine (ht.trans he).trans_eq ?_
    field_simp
  have hsize : (leafSet G H R I q a).card ≤ q * R.card + T.card :=
    (card_le_card inter_subset_right).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (direct_card G R hd) _))
  apply (div_le_iff₀ (by positivity : (0:ℝ) < q)).mpr
  have hsize' := (Nat.cast_le (α := ℝ)).mpr hsize
  push_cast at hsize'
  linarith only [hsize', ht']

theorem total_leaf_weight (H R I : Finset V) (hq : 0 < q) (ha : 0 < a)
    (hd : Bounded G q) (he : edges G H I ≤ b * (q : ℝ)^2 * R.card) :
    ∑ s ∈ H, leafWeight G H R I q a s ≤ (1 + 2*b/a + b)*R.card*q := by
  have hq' : (0:ℝ) < q := by positivity
  have hl := (div_le_iff₀ hq').mp (leafSet_size G H R I hq ha hd he)
  have hs : leafSet G H R I q a ⊆ H := inter_subset_left
  have hi : edges G H I / q ≤ b*R.card*q := (div_le_iff₀ hq').mpr
    (he.trans_eq (by ring))
  rw [sum_leafWeight, inter_eq_right.mpr hs]
  linarith only [hl, hi]

/-- The singleton expansion loses at most the claimed coefficient per user. -/
theorem leaf_exp (H R I : Finset V) (hq : 0 < q) (ha : 0 < a) (hC : 0 ≤ C)
    (hd : Bounded G q) (he : edges G H I ≤ b * (q : ℝ)^2 * R.card) :
    ∑ s ∈ H, (2*C/q) * (exp (leafWeight G H R I q a s) - 1) ≤
      2 * exp 2 * C * (1 + 2*b/a + b)*R.card := by
  have hs := singleton_exp H (leafWeight G H R I q a) (C/q) (by positivity)
    (fun s _ => leafWeight_nonneg G H R I q a s)
    (fun s _ => leafWeight_le_two G H R I a s hq hd)
  rw [← mul_div_assoc] at hs
  refine hs.trans ((mul_le_mul_of_nonneg_left (total_leaf_weight G H R I hq ha hd he)
    (by positivity)).trans_eq ?_)
  field_simp

end

end Endpoint.Explore
