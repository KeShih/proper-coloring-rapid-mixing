import Endpoint.PaletteTwoHopDefs

/-! # Summing the costs of indirect redraws -/

open Finset ColoringFiveQuarters
namespace Endpoint.TwoHop
noncomputable section

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset C) (S : Finset V)

omit [DecidableEq C] [DecidableEq V] in
private lemma sum_at_neighbors (hd : ∀ i, G.degree i + 2 ≤ P.card)
    (D : V → ℝ) (hD : ∀ l, 0 ≤ D l) :
    ∑ w, ∑ l ∈ G.neighborFinset w, D l ≤ P.card * ∑ l, D l := by
  simp only [SimpleGraph.neighborFinset_eq_filter, sum_filter]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun l _ => ?_
  simp_rw [show ∀ w, (if G.Adj w l then D l else 0) = (if G.Adj l w then D l else 0) from
    fun w => if_congr (G.adj_comm w l) rfl rfl]
  rw [← sum_filter, ← SimpleGraph.neighborFinset_eq_filter, sum_const, nsmul_eq_mul,
    SimpleGraph.card_neighborFinset_eq_degree]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_add_right _ 2).trans (hd l)) (hD l)

omit [DecidableEq C] in
private lemma sum_at_ends (hd : ∀ i, G.degree i + 2 ≤ P.card) (D : V → ℝ)
    (hD : ∀ l, 0 ≤ D l) :
    (∑ s ∈ S, ∑ w ∈ contacts G S s, ∑ l ∈ ends G S s w, D l) ≤
      (P.card : ℝ)^2 * ∑ l, D l := by
  let B := fun w => ∑ l ∈ G.neighborFinset w, D l
  have hB (w) : 0 ≤ B w := sum_nonneg fun l _ => hD l
  calc
    _ ≤ ∑ s ∈ S, ∑ w ∈ G.neighborFinset s, B w := by
      refine sum_le_sum fun s _ => le_trans ?_
        (sum_le_sum_of_subset_of_nonneg (show contacts G S s ⊆ G.neighborFinset s from
          inter_subset_left) (fun w _ _ => hB w))
      exact sum_le_sum fun w _ => sum_le_sum_of_subset_of_nonneg
        (show ends G S s w ⊆ G.neighborFinset w from inter_subset_left.trans sdiff_subset)
        (fun l _ _ => hD l)
    _ ≤ ∑ s, ∑ w ∈ G.neighborFinset s, B w :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun s _ _ => sum_nonneg fun w _ => hB w)
    _ ≤ P.card * ∑ w, B w := sum_at_neighbors G P hd B hB
    _ ≤ P.card * (P.card * ∑ l, D l) :=
      mul_le_mul_of_nonneg_left (sum_at_neighbors G P hd D hD) (by positivity)
    _ = _ := by rw [sq, mul_assoc]

private lemma test_finset {ι : Type*} (f : (V → C) → ℝ) (B : Finset ι)
    (g : ι → (V → C) → ℝ) :
    test G P f (fun x => ∑ i ∈ B, g i x) = ∑ i ∈ B, test G P f (g i) := by
  unfold test finE
  simp only [mul_sum]
  rw [sum_comm, sum_div]

private lemma test_count (r : ℝ) (f : (V → C) → ℝ) (s w : V) :
    test G P f (fun x => taper G P r x s * (good G P S x s w).card) =
      ∑ l ∈ ends G S s w, test G P f
        (fun x => if l ∈ good G P S x s w then taper G P r x s else 0) := by
  rw [← test_finset G P f (ends G S s w)
    (fun l x => if l ∈ good G P S x s w then taper G P r x s else 0)]
  apply congrArg (test G P f)
  funext x
  have hs : good G P S x s w ⊆ ends G S s w :=
    (filter_subset _ _).trans (filter_subset _ _)
  have he : (ends G S s w).filter (· ∈ good G P S x s w) = good G P S x s w := by
    ext l
    exact mem_filter.trans ⟨And.right,fun h => ⟨hs h,h⟩⟩
  rw [← sum_filter, he, sum_const, nsmul_eq_mul, mul_comm]

/-- For a fixed first edge there are at most `q` possible endpoints.
Every site is the endpoint of at most `q²` paths. -/
theorem indirect_sum (hd : ∀ i, G.degree i + 2 ≤ P.card) (r : ℝ) (f : (V → C) → ℝ)
    (h : ∀ s ∈ S, ∀ w ∈ contacts G S s, ∀ l ∈ ends G S s w,
      test G P f (fun x => if l ∈ good G P S x s w then taper G P r x s else 0) ≤
        24 * test G P f (fun x => taper G P r x s * F G P x s w) +
        8 * finNormSq (Ω G (fun _ => P)) (Qv G (fun _ => P) l f)) :
    test G P f (fun x => ∑ s ∈ S, taper G P r x s * Uplus G P S x s) ≤
      24 * P.card * test G P f (fun x => ∑ s ∈ S, taper G P r x s * Ftot G P S x s) +
      8 * (P.card : ℝ)^2 * energy G P f := by
  let D := fun l => finNormSq (Ω G (fun _ => P)) (Qv G (fun _ => P) l f)
  let R := fun s w => test G P f (fun x => taper G P r x s * F G P x s w)
  have hR (s w) : 0 ≤ R s w := by
    refine finE_nonneg _ fun x _ => ?_
    unfold taper F
    positivity
  have hpath (s) (hs : s ∈ S) (w) (hw : w ∈ contacts G S s) :
      test G P f (fun x => taper G P r x s * (good G P S x s w).card) ≤
        24 * P.card * R s w + 8 * ∑ l ∈ ends G S s w, D l := by
    rw [test_count]
    refine (sum_le_sum (h s hs w hw)).trans ?_
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_sum _ _ (8 : ℝ)]
    refine add_le_add ?_ le_rfl
    have hc : (ends G S s w).card ≤ P.card :=
      (card_le_card (show ends G S s w ⊆ G.neighborFinset w from
        inter_subset_left.trans sdiff_subset)).trans (by
          rw [SimpleGraph.card_neighborFinset_eq_degree]
          exact (Nat.le_add_right _ 2).trans (hd w))
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 24) (hR s w))).trans_eq (by ring)
  have hsum := sum_le_sum (fun s hs => sum_le_sum (hpath s hs))
  have hD := sum_at_ends G P S hd D (fun _ => finNormSq_nonneg _ _)
  simp only [sum_add_distrib, ← mul_sum] at hsum
  unfold Uplus Ftot
  simp only [mul_sum]
  rw [test_finset G P f S (fun s x => ∑ w ∈ contacts G S s,
    taper G P r x s * (good G P S x s w).card),
    test_finset G P f S (fun s x => ∑ w ∈ contacts G S s, taper G P r x s * F G P x s w)]
  simp_rw [show ∀ s,
    test G P f (fun x => ∑ w ∈ contacts G S s, taper G P r x s * (good G P S x s w).card) =
      ∑ w ∈ contacts G S s, test G P f (fun x => taper G P r x s * (good G P S x s w).card)
      from fun s => test_finset G P f _ (fun w x => taper G P r x s * (good G P S x s w).card),
    show ∀ s, test G P f (fun x => ∑ w ∈ contacts G S s, taper G P r x s * F G P x s w) =
      ∑ w ∈ contacts G S s, R s w
      from fun s => test_finset G P f _ (fun w x => taper G P r x s * F G P x s w)]
  refine hsum.trans ?_
  rw [mul_assoc (8 : ℝ)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hD (by norm_num))

end
end Endpoint.TwoHop
