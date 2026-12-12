import Endpoint.SupportRelease
import Endpoint.PaletteTiltAverage

/-! # A weighted class-size estimate from release at two marked rows -/

open Finset ColoringFiveQuarters

namespace Endpoint.Release

noncomputable section

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
  {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset C}
  {τ : (V → C) → ℝ} {B : ℝ}

namespace ClassMass

def rest (l : V) (x : V → C) : Finset V :=
  (users x (x l)).erase l

def mark (X : Finset (V → C)) (l u : V) : Finset (V → C) :=
  X.filter fun x => u ∈ rest l x

lemma incidence (X : Finset (V → C)) (l : V) (f : (V → C) → V → ℝ) :
    ∑ x ∈ X, ∑ u ∈ rest l x, f x u =
      ∑ u, ∑ x ∈ mark X l u, f x u := by
  simp only [mark, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_filter]
  simp

lemma oriented (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset (V → C)) (l : V) (τ : (V → C) → ℝ) :
    ∑ x ∈ X, τ x * Support.oriented G (rest l x) =
      ∑ u, ∑ w ∈ Support.candidates G u, ∑ x ∈ mark (mark X l u) l w, τ x := by
  simp only [Support.oriented, mul_sum]
  rw [incidence]
  refine sum_congr rfl fun u _ => ?_
  rw [incidence]
  simp_rw [mul_ite, mul_one, mul_zero, sum_ite_irrel, sum_const_zero]
  rw [← sum_filter]
  simp

omit [Fintype V] [DecidableEq V] [DecidableEq C] in
lemma moment_mean {X : Finset (V → C)} (ht : ∀ x ∈ X, 0 ≤ τ x)
    (f : (V → C) → ℝ) {M : ℝ} (hM : 0 < M)
    (h : ∑ x ∈ X, τ x * (f x) ^ 2 ≤ M * ∑ x ∈ X, τ x * f x) :
    ∑ x ∈ X, τ x * f x ≤ M * ∑ x ∈ X, τ x := by
  have hh : 0 ≤ ∑ x ∈ X, τ x * ((f x) ^ 2 - 2 * M * f x + M ^ 2) := by
    refine sum_nonneg fun x hx => mul_nonneg (ht _ hx) ?_
    linarith only [sq_nonneg (f x - M)]
  simp_rw [mul_add, mul_sub, mul_left_comm (τ _) (2 * M), sum_add_distrib,
    sum_sub_distrib, ← sum_mul, ← mul_sum] at hh
  apply le_of_mul_le_mul_left _ hM
  linarith only [hh, h]

theorem mean {X : Finset (V → C)} (hX : X ⊆ Ω G L) (ht : ∀ x ∈ X, 0 ≤ τ x)
    (hB : 0 ≤ B) (l : V)
    (hp : ∀ u w, w ∈ Support.candidates G u →
      ∑ x ∈ mark (mark X l u) l w, τ x ≤
        Support.price G B w * ∑ x ∈ mark X l u, τ x) :
    ∑ x ∈ X, τ x * (users x (x l)).card ≤ (2 * B + 2) * ∑ x ∈ X, τ x := by
  let e (x : V → C) : ℝ := (rest l x).card
  have ho : ∑ x ∈ X, τ x * Support.oriented G (rest l x) ≤
      B * ∑ x ∈ X, τ x * e x := by
    have he : ∑ x ∈ X, τ x * e x = ∑ u, ∑ x ∈ mark X l u, τ x := by
      simpa only [e, sum_const, nsmul_eq_mul, mul_comm] using incidence X l (fun x _ => τ x)
    rw [oriented, he, mul_sum]
    refine sum_le_sum fun u _ => ?_
    apply (sum_le_sum (s := Support.candidates G u) (hp u)).trans
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (Support.sum_price G hB u)
      (sum_nonneg fun x hx => ht x (mem_filter.mp hx).1)
  have he : ∑ x ∈ X, τ x * (e x) ^ 2 ≤ (2 * B + 1) * ∑ x ∈ X, τ x * e x := by
    have hi (x : V → C) (hx : x ∈ X) :
        τ x * e x ^ 2 ≤ τ x * e x + 2 * (τ x * Support.oriented G (rest l x)) := by
      rw [mul_left_comm 2, ← mul_add]
      apply mul_le_mul_of_nonneg_left _ (ht _ hx)
      apply Support.pair_count
      intro u hu w hw huw
      have hu' := (mem_filter.mp (mem_erase.mp hu).2).2
      have hw' := (mem_filter.mp (mem_erase.mp hw).2).2
      exact ((mem_Ω_iff G L x).mp (hX hx)).2 u w huw (hu'.trans hw'.symm)
    have hs := sum_le_sum hi
    rw [sum_add_distrib, ← mul_sum] at hs
    linarith only [hs, ho]
  have hm := moment_mean ht e (by positivity) he
  have hc (x : V → C) : ((users x (x l)).card : ℝ) = e x + 1 := by
    have hl : l ∈ users x (x l) := mem_filter.mpr ⟨mem_univ _, rfl⟩
    unfold e rest
    exact_mod_cast (card_erase_add_one hl).symm
  simp_rw [hc, mul_add, mul_one, sum_add_distrib]
  linarith only [hm]

end ClassMass
end
end Endpoint.Release
