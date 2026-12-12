import Endpoint.DoubleSum

/-! # The two-pair loss on a deletion fiber -/

open Finset Endpoint.Forest

namespace Endpoint.Multi

noncomputable section

variable {I S B A : Type*} [Fintype S] [Fintype B] [Fintype A] [DecidableEq B]

/-- Each extension of the common endpoint color changes only one pair.
Disjointness of the two exceptional pairs gives an exact loss. -/
lemma double_pair_loss (P : Finset I) (F G H K : I → ℝ)
    (hs : ∀ i ∈ P, F i + G i = H i + K i)
    (hf : ∀ i ∈ P, ∀ j ∈ P, F i ≠ H i → F j ≠ H j → i = j)
    (hg : ∀ i ∈ P, ∀ j ∈ P, G i ≠ H i → G j ≠ H j → i = j)
    (hd : ∀ i ∈ P, F i = H i ∨ G i = H i) :
    (∑ i ∈ P, (K i - H i) ^ 2) =
      ((∑ i ∈ P, F i) - ∑ i ∈ P, H i) ^ 2 + ((∑ i ∈ P, G i) - ∑ i ∈ P, H i) ^ 2 := by
  have single (U : I → ℝ) (hu : ∀ i ∈ P, ∀ j ∈ P, U i ≠ H i → U j ≠ H j → i = j) :
      ((∑ i ∈ P, U i) - ∑ i ∈ P, H i) ^ 2 = ∑ i ∈ P, (U i - H i) ^ 2 := by
    rw [← sum_sub_distrib, sq, sum_mul]
    refine sum_congr rfl fun i hi => ?_
    rw [mul_sum, sum_eq_single_of_mem i hi, sq]
    intro j hj hji
    by_cases he : U i = H i
    · rw [he,sub_self,zero_mul]
    rw [show U j = H j from by_contra fun h => hji (hu j hj i hi h he),sub_self,mul_zero]
  rw [single F hf, single G hg, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have he := hs i hi
  rcases hd i hi with h | h
  · have e : G i = K i := by linarith
    rw [h, e, sub_self, zero_pow (by decide : 2 ≠ 0), zero_add]
  · have e : F i = K i := by linarith
    rw [h, e, sub_self, zero_pow (by decide : 2 ≠ 0), add_zero]

lemma double_pair_energy (P : Finset I) (F G H K : I → ℝ) (z r : ℝ)
    (hz : z + r = 0)
    (hs : ∀ i ∈ P, F i + G i = H i + K i)
    (hf : ∀ i ∈ P, ∀ j ∈ P, F i ≠ H i → F j ≠ H j → i = j)
    (hg : ∀ i ∈ P, ∀ j ∈ P, G i ≠ H i → G j ≠ H j → i = j)
    (hd : ∀ i ∈ P, F i = H i ∨ G i = H i) :
    2 * (∑ i ∈ P, H i) ^ 2 + (2 * (∑ i ∈ P, K i) ^ 2 -
        2 * ∑ i ∈ P, (K i - H i) ^ 2) ≤
      2 * (((∑ i ∈ P, F i) + z) ^ 2 + ((∑ i ∈ P, G i) + r) ^ 2) -
        (z ^ 2 + r ^ 2) := by
  have he := sum_congr rfl hs
  rw [sum_add_distrib, sum_add_distrib] at he
  have hr : r = -z := by linarith
  have hk : (∑ i ∈ P, K i) = (∑ i ∈ P, F i) + (∑ i ∈ P, G i) - ∑ i ∈ P, H i :=
    by linarith
  rw [double_pair_loss P F G H K hs hf hg hd, hk, hr]
  convert double_fiber (∑ i ∈ P, H i) ((∑ i ∈ P, F i) - ∑ i ∈ P, H i)
    ((∑ i ∈ P, G i) - ∑ i ∈ P, H i) z using 1 <;> ring

/-- Fiber energies are indexed by ordinary deletion states. -/
def doubleEnergy (R : S → B) (g z : S → ℝ) (u : B) : ℝ :=
  2 * (∑ s ∈ fiber R u, (g s + z s) ^ 2) -
    2 / (fiber R u).card * ∑ s ∈ fiber R u, z s ^ 2

theorem EqualChild.lower {q : A → B} {P : B → Prop} (hq : EqualChild q P)
    (R : S → B) (g z : S → ℝ) (G : B → ℝ) (K : A → ℝ)
    (hs : ∀ u, ¬ P u → doubleEnergy R g z u = G u)
    (hd : ∀ t, G (q t) + K t ≤ doubleEnergy R g z (q t)) :
    (∑ u, G u) + (∑ t, K t) ≤ 2 * (∑ s, (g s + z s) ^ 2) -
      ∑ u, 2 / (fiber R u).card * ∑ s ∈ fiber R u, z s ^ 2 := by
  have he := hq.sum (doubleEnergy R g z) G (fun t => doubleEnergy R g z (q t) - G (q t))
    hs (fun _ => by ring)
  have ht : ∑ u, ∑ s ∈ fiber R u, (g s + z s) ^ 2 = ∑ s, (g s + z s) ^ 2 :=
    sum_fiberwise univ R _
  refine le_trans (add_le_add_right (sum_le_sum (fun t _ =>
    show K t ≤ doubleEnergy R g z (q t) - G (q t) from by linarith [hd t])) _) ?_
  rw [← he]
  simp only [doubleEnergy,sum_sub_distrib,← mul_sum,ht,le_refl]

end
end Endpoint.Multi
