import Endpoint.ExploreTreeAtomGroup

/-! # Summing the labeled supports of one discovery block

The sum factors over coordinates of the block. An entrance through an
island restricts just its support, while an entrance through a singleton
removes the option of leaving that site unmarked.
-/

namespace Endpoint.Explore.BlockLayout

open Finset

noncomputable section

/-- The product expansion with a restriction at one specified coordinate. -/
private theorem sum_hit_pi {D : Type*} {U : D → Type*} [Fintype D] [DecidableEq D]
    [∀ i, Fintype (U i)] (w : ∀ i, U i → ℝ) (i : D) (f : U i → Prop) [DecidablePred f] :
    (∑ z : (∀ j, U j) with f (z i), ∏ j, w j (z j)) =
      (∑ t with f t, w i t) * ∏ j ∈ univ.erase i, ∑ t, w j t := by
  let g := fun t => if f t then w i t else 0
  let W := Function.update w i g
  have peel (r : ∀ j, (U j → ℝ) → ℝ) :
      ∏ j, r j (W j) = r i g * ∏ j ∈ univ.erase i, r j (w j) := by
    rw [← mul_prod_erase _ _ (mem_univ i), show W i = g from Function.update_self ..]
    congr 1
    exact prod_congr rfl fun j hj => congrArg (r j) (Function.update_of_ne (mem_erase.mp hj).1 _ _)
  have he (z : ∀ j, U j) :
      ∏ j, W j (z j) = if f (z i) then ∏ j, w j (z j) else 0 := by
    rw [peel (fun j v => v (z j)), ← mul_prod_erase univ (fun j => w j (z j)) (mem_univ i)]
    simp [g, ite_mul]
  rw [sum_filter, sum_filter, ← peel (fun _ v => ∑ t, v t), Fintype.prod_sum]
  exact sum_congr rfl fun z _ => (he z).symm

private theorem sum_site {S C : Type*} [DecidableEq S] [Fintype S] (P : Finset C)
    (p : S → ℝ) :
    (∑ z : S → Option ↥P, ∏ s, if (z s).isSome then p s else 1) =
    ∏ s, (1 + (P.card : ℝ) * p s) := by
  rw [← Fintype.prod_sum (κ := fun _ : S => Option ↥P)
    (fun s t => if t.isSome then p s else 1)]
  simp [Fintype.sum_option]

private theorem sum_hit_site {S C : Type*} [DecidableEq S] [Fintype S] (P : Finset C)
    (p : S → ℝ) (s : S) :
    (∑ z : S → Option ↥P with (z s).isSome, ∏ t, if (z t).isSome then p t else 1) =
      (P.card : ℝ) * p s * ∏ t ∈ univ.erase s, (1 + (P.card : ℝ) * p t) := by
  rw [sum_hit_pi (U := fun _ : S => Option ↥P) (fun t z => if z.isSome then p t else 1)
    s (fun z => z.isSome)]
  simp [sum_filter, Fintype.sum_option]

variable {I S B C : Type*} {U : I → Type*} [DecidableEq I] [DecidableEq S]
  [∀ i, Fintype (U i)] (G : BlockLayout I S B) (P : Finset C) (b : B)
  (w : ∀ i, U i → ℝ) (p : S → ℝ)

/-- The absent option contributes one, and each user label contributes
the prescribed singleton weight. -/
theorem sum_shape :
    (∑ z : G.Shape U P b, G.weight w p ⟨b, z⟩) =
    (∏ i : ↥(G.islands b), ∑ t, w i t) *
      ∏ s : ↥(G.sites b), (1 + (P.card : ℝ) * p s) := by
  simp only [weight]
  rw [← sum_site P (fun s : ↥(G.sites b) => p s),
    Fintype.prod_sum (κ := fun i : ↥(G.islands b) => U i) (fun i => w i),
    Fintype.sum_prod_type, Fintype.sum_mul_sum]

/-- An entrance on the specified island forces a hit on its support. -/
theorem sum_shape_hit_island (i : ↥(G.islands b)) (f : U i → Prop) [DecidablePred f] :
    (∑ z : G.Shape U P b with f (z.1 i), G.weight w p ⟨b, z⟩) =
    ((∑ t with f t, w i t) * ∏ j ∈ univ.erase i, ∑ t, w j t) *
      ∏ s : ↥(G.sites b), (1 + (P.card : ℝ) * p s) := by
  simp only [weight]
  rw [← sum_site P (fun s : ↥(G.sites b) => p s),
    ← sum_hit_pi (U := fun j : ↥(G.islands b) => U j) (fun j => w j) i f,
    sum_filter, Fintype.sum_prod_type]
  simp_rw [sum_filter, Fintype.sum_mul_sum, ite_mul, zero_mul]

/-- An entrance through a singleton allows only the marked options there. -/
theorem sum_shape_hit_site (s : ↥(G.sites b)) :
    (∑ z : G.Shape U P b with (z.2 s).isSome, G.weight w p ⟨b, z⟩) =
    (∏ i : ↥(G.islands b), ∑ t, w i t) *
      ((P.card : ℝ) * p s * ∏ t ∈ univ.erase s, (1 + (P.card : ℝ) * p t)) := by
  simp only [weight]
  rw [← sum_hit_site P (fun t : ↥(G.sites b) => p t) s,
    Fintype.prod_sum (κ := fun i : ↥(G.islands b) => U i) (fun i => w i),
    sum_filter, Fintype.sum_prod_type]
  simp_rw [sum_filter, Fintype.sum_mul_sum, mul_ite, mul_zero]

end

end Endpoint.Explore.BlockLayout
