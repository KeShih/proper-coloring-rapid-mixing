import Endpoint.PaletteFloorEdge
import Endpoint.PaletteWeights
import ColoringFiveQuarters.StarOperators

/-! # Island edges returning to singleton sites with few available colors -/

open Finset ColoringFiveQuarters

namespace Endpoint.PaletteFloor

noncomputable section

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
  (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (Y : I → Finset V)
  (S S₁ : Finset V) (κ b χ : ℝ)

/-- Outgoing island weight charged to a singleton with a small palette. -/
def lowReturn (x : V → ℕ) : ℝ :=
  ∑ i, ∑ l ∈ Y i, ∑ s ∈ G.neighborFinset l ∩ S,
    if (availCard G (unifList q) x s : ℝ) ≤ b * χ * q then
      commonWeight G (range q) Y S₁ κ (10 * b * χ * q) x i / q else 0

variable {G q Y S S₁ κ b χ} {S₀ S₂ : Finset V} {η : ℝ}

omit [Fintype V] in
private lemma union_sum_nonneg_le (f : V → ℝ) (hf : ∀ v, 0 ≤ f v) (A B : Finset V) :
    ∑ s ∈ A ∪ B, f s ≤ ∑ s ∈ A, f s + ∑ s ∈ B, f s := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun v _ => hf v)

theorem singleton_degrees
    (hcover : S ⊆ S₀ ∪ S₁ ∪ S₂) (hsub : S₀ ⊆ S)
    (h₀ : ∀ s ∈ S₀, ((G.neighborFinset s ∩ univ.biUnion Y).card : ℝ) ≤ χ * q / 100)
    (hq : 0 < q) (hdeg : ∀ v, G.degree v ≤ q) (hb : 0 < b) (hχ : 0 < χ)
    (x : V → ℕ) :
    singletonWeight G (range q) Y S (b * χ * q) x ≤
      χ / 100 * (∑ s ∈ S, siteWeight G (range q) (b * χ * q) x s) +
        singletonWeight G (range q) Y S₁ (10 * b * χ * q) x +
        ∑ s ∈ S₂, siteWeight G (range q) (10 * b * χ * q) x s := by
  let u := siteWeight G (range q) (b * χ * q) x
  let ψ := siteWeight G (range q) (10 * b * χ * q) x
  let D := fun s => ((G.neighborFinset s ∩ univ.biUnion Y).card : ℝ)
  let f := fun s => u s * D s / (q : ℝ)
  have hu (s : V) : 0 ≤ u s := (attenuate_pos _).le
  have hf (s : V) : 0 ≤ f s := div_nonneg (mul_nonneg (hu s) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have hw (s : V) : u s ≤ ψ s := by
    unfold u ψ siteWeight attenuate
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    refine max_le_max (sub_le_sub_left ?_ _) le_rfl
    linarith only [show 0 ≤ b * χ * (q : ℝ) by positivity]
  simp only [singletonWeight, card_range]
  refine le_trans (sum_le_sum_of_subset_of_nonneg (f := f) hcover fun s _ _ => hf s) ?_
  refine (union_sum_nonneg_le f hf _ _).trans (add_le_add
    ((union_sum_nonneg_le f hf _ _).trans (add_le_add ?_ ?_)) ?_)
  · apply le_trans _ (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (f := u) hsub fun s _ _ => hu s) (by positivity))
    rw [mul_sum]
    refine sum_le_sum fun s hs => (div_le_iff₀ (by positivity : 0 < (q : ℝ))).mpr ?_
    exact (mul_le_mul_of_nonneg_left (h₀ s hs) (hu s)).trans_eq (by ring)
  · exact sum_le_sum fun s _ => div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hw s) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  · refine sum_le_sum fun s _ => le_trans ?_ (hw s)
    apply (div_le_iff₀ (by positivity : 0 < (q : ℝ))).mpr
    apply mul_le_mul_of_nonneg_left _ (hu s)
    exact Nat.cast_le.mpr ((card_le_card inter_subset_left).trans
      ((G.card_neighborFinset_eq_degree s).le.trans (hdeg s)))

private theorem return_reindex (hY : Pairwise fun i j => Disjoint (Y i) (Y j))
    (D : ℝ) (u : V → ℝ) :
    (∑ i, ∑ l ∈ Y i, ∑ s ∈ G.neighborFinset l ∩ S, D * (u s / (q : ℝ))) =
    D * ∑ s ∈ S, u s * ((G.neighborFinset s ∩ univ.biUnion Y).card : ℝ) / q := by
  have hd : (↑(univ : Finset I) : Set I).PairwiseDisjoint Y := fun _ _ _ _ hne => hY hne
  rw [← sum_biUnion hd]
  have h (l : V) : G.neighborFinset l ∩ S = S.filter fun s => l ∈ G.neighborFinset s := by
    ext s
    simp only [mem_inter, SimpleGraph.mem_neighborFinset, mem_filter]
    rw [and_comm, G.adj_comm]
  simp_rw [h, sum_filter]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [← sum_filter, filter_mem_eq_inter, inter_comm, sum_const, nsmul_eq_mul]
  ring

variable (hcover : S ⊆ S₀ ∪ S₁ ∪ S₂) (hsub : S₀ ⊆ S)
    (h₀ : ∀ s ∈ S₀, ((G.neighborFinset s ∩ univ.biUnion Y).card : ℝ) ≤ χ * q / 100)
    (hY : Pairwise fun i j => Disjoint (Y i) (Y j)) (hS₁ : ∀ i, Disjoint S₁ (Y i))
    (hq : 0 < q) (hdeg : ∀ v, G.degree v ≤ q) (hb : 0 < b) (hχ : 0 < χ)
    (hκ : 0 < κ) (hη : 0 ≤ η) (hc : 244 * κ * η ≤ 1 / 2)
    (hrow : ∀ i, ∀ l ∈ Y i, ((G.neighborFinset l \ Y i).card : ℝ) ≤ η * q)

include hcover hsub h₀ hY hS₁ hq hdeg hb hχ hκ hη hc hrow

theorem lowReturn_le (x : V → ℕ) :
    lowReturn G q Y S S₁ κ b χ x ≤
      244 * κ * η * (χ / 100 * (∑ s ∈ S, siteWeight G (range q) (b * χ * q) x s) +
        singletonWeight G (range q) Y S₁ (10 * b * χ * q) x +
        ∑ s ∈ S₂, siteWeight G (range q) (10 * b * χ * q) x s) := by
  have ha : IsAggregator (aggregate G Y S₁ (range q).card κ) (244 * κ * η) := by
    rw [card_range]
    exact aggregate_isAggregator G Y S₁ (by exact_mod_cast hq) hκ hη hc hY hS₁ hrow
  have hD : 0 ≤ 244 * κ * η := by positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (singleton_degrees hcover hsub h₀ hq hdeg hb hχ x) hD)
  simp only [singletonWeight, card_range]
  rw [← return_reindex (G := G) (S := S) hY (244 * κ * η)
    (siteWeight G (range q) (b * χ * q) x)]
  refine sum_le_sum fun i _ => sum_le_sum fun l _ => sum_le_sum fun s _ => ?_
  split
  · rename_i hl
    have hu : siteWeight G (range q) (b * χ * q) x s = 1 := by
      change attenuate ((availCard G (unifList q) x s : ℝ) - b * χ * q) = 1
      rw [attenuate, max_eq_right (sub_nonpos.mpr hl), neg_zero, Real.exp_zero]
    rw [hu, ← mul_div_assoc, mul_one, common_value _ ha]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact (mul_le_of_le_one_left (rho_nonneg _ ha x i) (attenuate_le _)).trans
      (rho_bound _ ha x i)
  · exact mul_nonneg hD (div_nonneg (attenuate_pos _).le (Nat.cast_nonneg _))

/-- Averaging the return bound keeps the original coloring law at every term. -/
theorem lowReturn_test (f : (V → ℕ) → ℝ) :
    finE (Ω G (unifList q)) (fun x => f x ^ 2 * lowReturn G q Y S S₁ κ b χ x) ≤
      244 * κ * η * (χ / 100 * finE (Ω G (unifList q)) (fun x =>
        f x ^ 2 * ∑ s ∈ S, siteWeight G (range q) (b * χ * q) x s) +
        finE (Ω G (unifList q)) (fun x =>
          f x ^ 2 * singletonWeight G (range q) Y S₁ (10 * b * χ * q) x) +
        finE (Ω G (unifList q)) (fun x =>
          f x ^ 2 * ∑ s ∈ S₂, siteWeight G (range q) (10 * b * χ * q) x s)) := by
  rw [← finE_smul, ← finE_add, ← finE_add, ← finE_smul]
  refine finE_mono _ fun x _ =>
    (mul_le_mul_of_nonneg_left (lowReturn_le hcover hsub h₀ hY hS₁ hq hdeg hb hχ hκ hη hc
      hrow x) (sq_nonneg (f x))).trans_eq ?_
  ring

end
end Endpoint.PaletteFloor
