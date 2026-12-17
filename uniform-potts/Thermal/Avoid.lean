import Thermal.Fiber

/-! A lower bound on the expected weight of a fixed color against any set of live neighbors. -/
open Finset Function
noncomputable section
namespace Thermal
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q : ℕ} {s : Finset V} {σ x : V → ℕ} {B R : ℝ}

/-- A degree scale which covers either weak interactions or a positive lower bound on B. -/
structure Scale (B S R : ℝ) : Prop where
  hB : 0 < B
  h1 : B ≤ 1
  hS : 0 < S
  hR : 0 < R
  rate : (1 - B) * R ≤ S
  avoid : 2 * (1 - B) ≤ S ∨ 1 ≤ Real.exp (2 / R) * B

private lemma scalar {S p w : ℝ} (hs : Scale B S R) (h : S ≤ p) (hw : 0 ≤ w)
    (hl : B * p ≤ w) (hl' : p - (1-B) ≤ w) : 1 ≤ Real.exp (2/R) * (w / p) := by
  have hp := hs.hS.trans_le h
  rcases hs.avoid with havo | havo
  · have hr := hs.hR
    have hu : 1-B ≤ p/R := (le_div_iff₀ hr).mpr (hs.rate.trans h)
    have h₁ : 1-B ≤ 2 / R * w := by
      apply hu.trans
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith) hr.le
    rw [← mul_div_assoc, le_div_iff₀ hp, one_mul]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hw)
    linarith
  · exact havo.trans (mul_le_mul_of_nonneg_left ((le_div_iff₀ hp).mpr hl)
      (Real.exp_pos _).le)

lemma one_edge (hs : Scale B (spare G q B) R) (hx : x ∈ space V q) (i : V) (a : ℕ) :
    1 ≤ Real.exp (2/R) * P (law G hs.hB) q i (fun y => edgeAt B a (y i)) x := by
  rw [avg_eq _ _ hx]
  simp only [update_self]
  let u := fun c => score B (G.neighborFinset i) x c
  apply scalar hs (norm_ge hs.hB hs.h1 x i)
  · exact sum_nonneg fun c _ =>
      mul_nonneg (score_pos hs.hB _ _ _).le (edgeAt_bound hs.hB hs.h1 _ _).1.le
  · unfold norm
    rw [mul_sum]
    refine sum_le_sum fun c _ => ?_
    rw [mul_comm B]
    refine mul_le_mul_of_nonneg_left ?_ (score_pos hs.hB _ _ _).le
    unfold edgeAt
    split
    · exact le_rfl
    · exact hs.h1
  · rw [sub_le_comm]
    unfold norm
    rw [← sum_sub_distrib]
    have he (c : ℕ) :
        u c - u c * edgeAt B a c = if c = a then u c * (1-B) else 0 := by
      by_cases h : c = a
      · simp [edgeAt,h,mul_sub]
      · simp [edgeAt,h,Ne.symm h]
    change ∑ c ∈ range q, (u c - u c * edgeAt B a c) ≤ 1-B
    simp_rw [he]
    rw [← sum_filter]
    have hsub : (range q).filter (fun c => c = a) ⊆ {a} :=
      fun c hc => mem_singleton.mpr (mem_filter.mp hc).2
    refine (sum_le_sum_of_subset_of_nonneg hsub
      (fun c _ _ => mul_nonneg (score_pos hs.hB _ _ _).le (sub_nonneg.mpr hs.h1))).trans ?_
    rw [sum_singleton]
    exact mul_le_of_le_one_left (sub_nonneg.mpr hs.h1) (score_le hs.hB hs.h1 _ _ _)

/-- The lower bound tensorizes one resampling at a time even in the presence of pins. -/
lemma avoid (hs : Scale B (spare G q B) R) (hσ : σ ∈ space V q)
    (u : Finset V) (hu : u ⊆ s) (a : ℕ) :
    1 ≤ Real.exp (2 * ((u.card : ℝ)/R)) *
      E (law G hs.hB) (pin q s σ) (fun x => score B u x a) := by
  induction u using Finset.induction_on with
  | empty =>
    simp [score,E_const _ _ (pin_ne hσ s)]
  | @insert i u hi ih =>
    obtain ⟨his,hus⟩ := insert_subset_iff.mp hu
    let H := fun x => score B u x a
    let T := pin q s σ
    let μ := law G hs.hB
    have hc : ∀ x ∈ T, ∀ y ∈ T, (∀ j, j ≠ i → x j = y j) → H x = H y := by
      intro x _ y _ he
      exact prod_congr rfl fun j hj => congrArg (edgeAt B a) (he j (by rintro rfl; contradiction))
    have h : E μ T H ≤ Real.exp (2/R) * E μ T (fun y => edgeAt B a (y i) * H y) := by
      rw [← E_P μ his σ q (fun y => edgeAt B a (y i) * H y), ← E_smul]
      refine E_mono _ _ fun x hx => ?_
      rw [avg_mul G hs.hB his hx hc (edgeAt B a), ← mul_assoc]
      exact le_mul_of_one_le_left (score_pos hs.hB _ _ _).le
        (one_edge hs (mem_filter.mp hx).1 i a)
    rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,
        show 2 * (((u.card : ℝ)+1)/R) = 2 * ((u.card : ℝ)/R) + 2/R by ring,Real.exp_add,
        mul_assoc]
    simp only [score, prod_insert hi]
    exact (ih hus).trans (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le)
end Thermal
