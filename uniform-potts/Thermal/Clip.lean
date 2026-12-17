import Thermal.Dual
import Optimal.ClipScalar

/-! # Extending a restricted product estimate by clipping

Process the coordinates in turn. The clipped branch retains a restricted field,
and the tail branch removes the coordinate by conditional domination. -/

open Finset
open Optimal (wt Clip)

noncomputable section
namespace Thermal

variable {V : Type} {μ : Mass (V → ℕ)} {T : Finset (V → ℕ)} {s : Finset V} {K α ρ m M t : V → ℝ}

/-- Restrict to any subset of coordinates by inserting a constant one elsewhere. -/
private theorem restricted_subset (hT : T.Nonempty) (hR : Restricted μ T s α ρ)
    (ha : ∀ i ∈ s, α i ≤ 1) {b : Finset V} (hb : b ⊆ s) :
    Restricted μ T b α ρ := by
  classical
  intro z hz hratio
  let w := fun i a => if i ∈ b then z i a else (1 : ℝ)
  have hp : ∀ i ∈ s, ∀ x ∈ T, 0 < w i (x i) := by
    intro i _ x hx
    by_cases hi : i ∈ b
    · simpa only [w, if_pos hi] using hz i hi x hx
    · simp [w, hi]
  have hr : ∀ i ∈ s, ∀ x ∈ T, ∀ y ∈ T, α i * w i (x i) ^ ρ i ≤ w i (y i) ^ ρ i := by
    intro i hi x hx y hy
    by_cases h : i ∈ b
    · simpa only [w, if_pos h] using hratio i h x hx y hy
    · simpa [w, h] using ha i hi
  have heq (x : V → ℕ) : (∏ i ∈ b, z i (x i) ^ ρ i) = ∏ i ∈ s, w i (x i) ^ ρ i := by
    rw [← prod_subset hb (f := fun i => w i (x i) ^ ρ i) (by
      intro i _ hi
      simp [w, hi])]
    exact prod_congr rfl fun i hi => by simp [w, hi]
  simp_rw [heq]
  apply (hR w hp hr).trans_eq
  rw [← prod_subset hb (f := fun i => (E μ T fun x => w i (x i)) ^ ρ i) (by
    intro i _ hi
    simp [w, hi, E_const μ T hT])]
  exact prod_congr rfl fun i hi => by simp [w, hi]

/-- The set `a` contains unprocessed sites, and `b` contains clipped sites.
The product of the one-site estimates over `b` pays for both branches. -/
private theorem transfer [DecidableEq V] (hD : Dom μ T s K) (F Z U : V → ℕ → ℝ) (B : V → ℝ)
    (hK : ∀ i ∈ s, 0 ≤ K i)
    (hF : ∀ i ∈ s, ∀ x ∈ T, 0 ≤ F i (x i))
    (hZ : ∀ i ∈ s, ∀ x ∈ T, 0 ≤ Z i (x i))
    (hU : ∀ i ∈ s, ∀ x ∈ T, 0 ≤ U i (x i))
    (hsplit : ∀ i ∈ s, ∀ x ∈ T, F i (x i) ≤ Z i (x i) + U i (x i))
    (hB : ∀ i ∈ s, 0 ≤ B i)
    (hcost : ∀ i ∈ s, B i + K i * E μ T (fun x => U i (x i)) ≤ 1)
    (hbase : ∀ b ⊆ s, E μ T (wt b Z) ≤ ∏ i ∈ b, B i)
    (a b : Finset V) (ha : a ⊆ s) (hb : b ⊆ s) (hd : Disjoint a b) :
    E μ T (fun x => wt a F x * wt b Z x) ≤ ∏ i ∈ b, B i := by
  induction a using Finset.induction_on generalizing b with
  | empty =>
    simp only [wt, prod_empty, one_mul]
    exact hbase b hb
  | @insert i a hi ih =>
    obtain ⟨his, has⟩ := insert_subset_iff.mp ha
    obtain ⟨hib, hdab⟩ := disjoint_insert_left.mp hd
    let H := fun x => wt a F x * wt b Z x
    have hH : ∀ x ∈ T, 0 ≤ H x := fun x hx =>
      mul_nonneg (prod_nonneg fun j hj => hF j (has hj) x hx)
        (prod_nonneg fun j hj => hZ j (hb hj) x hx)
    have hoff : ∀ x ∈ T, ∀ y ∈ T, (∀ j, j ≠ i → x j = y j) → H x = H y := by
      intro x _ y _ hxy
      exact congrArg₂ (· * ·)
        (prod_congr rfl fun j hj => congrArg (F j) (hxy j (by rintro rfl; contradiction)))
        (prod_congr rfl fun j hj => congrArg (Z j) (hxy j (by rintro rfl; contradiction)))
    have hmain : E μ T (fun x => Z i (x i) * H x) ≤ B i * ∏ j ∈ b, B j := by
      have h := ih (insert i b) has (insert_subset_iff.mpr ⟨his, hb⟩)
        (disjoint_insert_right.mpr ⟨hi, hdab⟩)
      simpa only [H, wt, prod_insert hib, mul_left_comm (Z i _)] using h
    have htail := hD i his (U i) (hU i his) H hH hoff
    have hcoef := mul_nonneg (hK i his) (E_nonneg μ T (hU i his))
    have hrest : E μ T H ≤ ∏ j ∈ b, B j := ih b has hb hdab
    calc
      _ ≤ E μ T (fun x => Z i (x i) * H x + U i (x i) * H x) := by
        apply E_mono
        intro x hx
        rw [← add_mul]
        simpa only [wt, H, prod_insert hi, mul_assoc] using
          mul_le_mul_of_nonneg_right (hsplit i his x hx) (hH x hx)
      _ ≤ B i * (∏ j ∈ b, B j) + K i * E μ T (fun x => U i (x i)) * (∏ j ∈ b, B j) := by
        rw [E_add]
        exact add_le_add hmain (htail.trans (mul_le_mul_of_nonneg_left hrest hcoef))
      _ ≤ _ := by
        rw [← add_mul]
        exact mul_le_of_le_one_left (prod_nonneg fun j hj => hB j (hb hj)) (hcost i his)

section Scalar

variable {K α ρ m M t : ℝ}

private lemma clipPower (c : Clip K α ρ m M t) (x : ℝ) :
    ((max m (min x M)) ^ t) ^ ρ = (max m (min x M)) ^ (ρ * t) := by
  rw [mul_comm ρ t, Real.rpow_mul (c.hm.le.trans (le_max_left _ _))]

private lemma clipRatio (c : Clip K α ρ m M t) (x y : ℝ) :
    α * ((max m (min x M)) ^ t) ^ ρ ≤ ((max m (min y M)) ^ t) ^ ρ := by
  have h := c.ratio
  have hr := (mul_pos c.hp c.ht).le
  rw [Real.div_rpow (zero_le_one.trans c.hM) c.hm.le, ← mul_div_assoc,
    div_le_iff₀ (Real.rpow_pos_of_pos c.hm _), one_mul] at h
  rw [clipPower c, clipPower c]
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (c.hm.le.trans (le_max_left _ _))
    (max_le (c.hm1.trans c.hM) (min_le_right _ _)) hr) c.ha.le).trans
    (h.trans (Real.rpow_le_rpow c.hm.le (le_max_left _ _) hr))

private lemma clipSum (c : Clip K α ρ m M t) {x : ℝ} (hx : 0 ≤ x) :
    x ^ (ρ * t) ≤ ((max m (min x M)) ^ t) ^ ρ + max (x ^ (ρ * t) - M ^ (ρ * t)) 0 := by
  rw [clipPower c]
  rcases le_total x M with h | h
  · rw [min_eq_left h]
    exact (Real.rpow_le_rpow hx (le_max_right m x) (mul_pos c.hp c.ht).le).trans
      (le_add_of_nonneg_right (le_max_right _ _))
  · rw [min_eq_right h, max_eq_right (c.hm1.trans c.hM), add_comm]
    exact sub_le_iff_le_add.mp (le_max_left _ _)

private lemma clipCost {A : Type} {ν : Mass A} {S : Finset A} (hS : S.Nonempty)
    (c : Clip K α ρ m M t) (f : A → ℝ) (hf : ∀ x ∈ S, 0 ≤ f x) (he : E ν S f = 1) :
    (E ν S (fun x => (max m (min (f x) M)) ^ t)) ^ ρ +
      K * E ν S (fun x => max (f x ^ (ρ * t) - M ^ (ρ * t)) 0) ≤ 1 := by
  have h := E_mono ν S (fun x hx => c.scalar (hf x hx))
  rw [E_add, E_smul, E_smul, E_smul, E_sub, E_sub, E_const ν S hS, he,
    sub_self, mul_zero] at h
  have hn : 0 ≤ E ν S (fun x => (max m (min (f x) M)) ^ t) :=
    E_nonneg ν S fun _ _ => Real.rpow_nonneg (c.hm.le.trans (le_max_left _ _)) _
  linarith only [h, Optimal.Clip.tangent c.hp c.hp1 hn]

end Scalar

/-- Domination controls the tails discarded by clipping, extending the restricted
product inequality to all nonnegative normalized inputs. -/
theorem product_of_clip (hT : T.Nonempty) (hD : Dom μ T s K) (hR : Restricted μ T s α ρ)
    (hc : ∀ i ∈ s, Clip (K i) (α i) (ρ i) (m i) (M i) (t i)) :
    ProductBound μ T s (fun i => ρ i * t i) := by
  classical
  intro f hf he
  let F := fun i a => f i a ^ (ρ i * t i)
  let z := fun i a => (max (m i) (min (f i a) (M i))) ^ t i
  let Z := fun i a => z i a ^ ρ i
  let U := fun i a => max (F i a - M i ^ (ρ i * t i)) 0
  let B := fun i => (E μ T fun x => z i (x i)) ^ ρ i
  have hz : ∀ i ∈ s, ∀ x ∈ T, 0 < z i (x i) := fun i hi _ _ =>
    Real.rpow_pos_of_pos ((hc i hi).hm.trans_le (le_max_left _ _)) _
  have hbase : ∀ b ⊆ s, E μ T (wt b Z) ≤ ∏ i ∈ b, B i := by
    intro b hb
    exact restricted_subset hT hR (fun i hi => (hc i hi).ha1) hb z
      (fun i hi => hz i (hb hi))
      (fun i hi x _ y _ => clipRatio (hc i (hb hi)) (f i (x i)) (f i (y i)))
  have h := transfer hD F Z U B
    (fun i hi => zero_le_one.trans (hc i hi).hK)
    (fun i hi x hx => Real.rpow_nonneg (hf i hi x hx) _)
    (fun i hi x hx => Real.rpow_nonneg (hz i hi x hx).le _)
    (fun _ _ _ _ => le_max_right _ _)
    (fun i hi x hx => clipSum (hc i hi) (hf i hi x hx))
    (fun i hi => Real.rpow_nonneg (E_nonneg μ T (fun x hx => (hz i hi x hx).le)) _)
    (fun i hi => clipCost (ν := μ) hT (hc i hi) (fun x => f i (x i)) (hf i hi) (he i hi))
    hbase s ∅ (Subset.refl _) (empty_subset _) (disjoint_empty_right _)
  simpa only [wt, F, prod_empty, mul_one] using h

end Thermal
