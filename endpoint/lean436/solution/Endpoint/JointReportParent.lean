import Endpoint.JointReportDraw

/-! # The parent law and corrected mask scores on proper colorings -/

open Finset ColoringFiveQuarters

noncomputable section

namespace Endpoint.JointReport

open ReportLaw Thinning Erasure
open scoped Classical

variable {V C W : Type*} [DecidableEq V] [Fintype V] [Fintype C] [DecidableEq C]
  [Fintype W] {s : Finset V} {ρ : ℝ}

section Conditional

variable (s : Finset V) (v : V → Option C) (G : SimpleGraph V) [DecidableRel G.Adj]
  (L : V → Finset C) (i : V) (d : C) (F : (V → C) → ℝ)

def uniform (_ : ↥(Ω G L)) : ℝ := 1 / (Ω G L).card

def childMean (y : Index V C) : ℝ :=
  finE (child G L i d (realTests G i y)) (Pv G L i F)

omit [Fintype C] in
lemma uniform_sum (hne : (Ω G L).Nonempty) : ∑ σ, uniform G L σ = 1 := by
  have hp : ((Ω G L).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr hne).ne'
  simp [uniform,hp]

/-- The parent conditional expectation on report `y` is the child mean
of the original heat-bath average. No division by the report probability
is needed. -/
lemma conditional (hs : s.card < Fintype.card C) (hr : G.neighborFinset i ⊆ s)
    (hl : L i = Reports.legal (s \ G.neighborFinset i) v) (y : Index V C) :
    ∑ σ : ↥(Ω G L), uniform G L σ * chance s v G L i y σ.val *
      (F σ.val - childMean G L i d F y) = 0 := by
  let a := realTests G i y
  let b := gated s v G i y
  have hsp := spare s v G L i hs hr hl
  have hp : ∑ σ ∈ Ω G L, probability G L i a b σ =
      b * (child G L i d a).card := by
    simpa using disintegrate G L i d a hsp b (fun _ => 1)
  simp only [uniform,mul_assoc, ← mul_sum]
  rw [sum_coe_sort (Ω G L) (fun σ => chance s v G L i y σ * (F σ - childMean G L i d F y))]
  change 1 / ((Ω G L).card : ℝ) *
    (∑ σ ∈ Ω G L, probability G L i a b σ * (F σ - finE (child G L i d a) (Pv G L i F))) = 0
  simp only [mul_sub,sum_sub_distrib,← sum_mul]
  rw [lift_sum G L i d a b F, hp, finE]
  by_cases hc : (child G L i d a).card = 0
  · simp [card_eq_zero.mp hc]
  · have hn : ((child G L i d a).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc
    rw [mul_assoc b, mul_div_cancel₀ _ hn, sub_self]

end Conditional

section Scores

variable (x : V → Option C) (realSlots : Finset V)

abbrev base : Index V C := .inl ()

def ratio (s : Finset V) (ρ : ℝ) (y : Index V C) : ℝ :=
  u s ρ x realSlots y / mass s x y

lemma ratio_bounds (hρ : 0 < ρ) (hρ' : ρ < 1) (y : Index V C) :
    0 ≤ ratio x realSlots s ρ y ∧ ratio x realSlots s ρ y ≤ 1 := by
  obtain ⟨hl,hh⟩ := restricted_bounds s ρ x realSlots hρ hρ'.le y
  exact ⟨div_nonneg hl (hl.trans hh), div_le_one_of_le₀ hh (hl.trans hh)⟩

lemma base_positive (hs : s.card < Fintype.card C) :
    0 < mass s x base := by
  simpa [mass, base, tests, Test.check, weight] using Nat.sub_pos_of_lt hs

lemma u_base_positive (hρ : 0 < ρ) (hρ' : ρ < 1) (hs : s.card < Fintype.card C) :
    0 < u s ρ x realSlots base := by
  apply sum_pos'
  · intro R _
    apply mul_nonneg (prob_nonneg s ρ hρ.le hρ'.le R)
    unfold restrictedMass
    split
    · exact (restrictedWeight_bounds s ρ realSlots hρ hρ'.le _ _).1
    · exact le_rfl
  · refine ⟨∅, by simp, ?_⟩
    have hcut : (0 : ℝ) ≤ 2 * ρ * Fintype.card C := by positivity
    apply mul_pos (mul_pos (pow_pos hρ _) (pow_pos (sub_pos.mpr hρ') _))
    simpa [restrictedMass,base,tests,Test.check,restrictedWeight,if_pos hcut,uncapped]
      using Nat.sub_pos_of_lt hs

namespace Draw

variable (D : Draw s ρ W) (g : Index V C → ℝ) (Z : W → ℝ) (n : ℕ)

lemma K_support (hρ : 0 < ρ) (hρ' : ρ < 1) (y : Index V C)
    (ht : u s ρ x realSlots y = 0) : D.K x realSlots g Z n y = 0 := by
  unfold K Masks.score Masks.avg
  apply sum_eq_zero
  intro w _
  simp [Masks.term, D.U_support x realSlots hρ hρ' w _ y ht]

def H (p : Index V C → ℝ) (regular : Bool) (y : Index V C) : ℝ :=
  D.K x realSlots g Z n y +
    if regular then Masks.correction p (D.K x realSlots g Z n) g base y else 0

lemma H_support (hρ : 0 < ρ) (hρ' : ρ < 1) (hs : s.card < Fintype.card C)
    (p : Index V C → ℝ) (regular : Bool) (y : Index V C)
    (ht : ratio x realSlots s ρ y = 0) : D.H x realSlots g Z n p regular y = 0 := by
  have hz : u s ρ x realSlots y = 0 := by
    rcases div_eq_zero_iff.mp ht with h | h
    · exact h
    · obtain ⟨hl,hu⟩ := restricted_bounds s ρ x realSlots hρ hρ'.le y
      exact le_antisymm (hu.trans_eq h) hl
  have hy : y ≠ base := by
    rintro rfl
    exact (u_base_positive x realSlots hρ hρ' hs).ne' hz
  simp [H, D.K_support x realSlots g Z n hρ hρ' y hz, Masks.correction, hy]

end Draw
end Scores

namespace Draw

variable (D : Draw s ρ W) (v : V → Option C) (G : SimpleGraph V) [DecidableRel G.Adj]
  (L : V → Finset C) (i : V) (d : C) (F : (V → C) → ℝ)

/-- The regular region and the denominator can be chosen afterwards.
The corrected score reproduces the conditional report average everywhere
that the regular indicator is true. -/
def parent (hρ : 0 < ρ) (hρ' : ρ < 1) (hs : s.card < Fintype.card C)
    (hr : G.neighborFinset i ⊆ s) (hl : L i = Reports.legal (s \ G.neighborFinset i) v)
    (hne : (Ω G L).Nonempty) (center : ℝ) (regular : ↥(Ω G L) → Bool)
    (Z : ↥(Ω G L) → W → ℝ) (n : ℕ) : Masks.Parent ↥(Ω G L) (Index V C) where
  μ := uniform G L
  F := fun σ => F σ.val
  p := fun σ y => chance s v G L i y σ.val
  e := childMean G L i d F
  d := center
  H := fun σ => D.H (slots v G i σ.val) (G.neighborFinset i)
    (fun y => childMean G L i d F y - Masks.avg (uniform G L) (fun τ => F τ.val))
    (Z σ) n (fun y => chance s v G L i y σ.val) (regular σ)
  t := fun σ => ratio (slots v G i σ.val) (G.neighborFinset i) s ρ
  regular := regular
  μ_nonneg := fun _ => by unfold uniform; positivity
  μ_sum := uniform_sum G L hne
  p_nonneg := fun σ => chance_nonneg s v G L i σ.val
  p_sum := fun σ => chance_sum s v G L i hs.le hr hl σ.property
  conditional := conditional s v G L i d F hs hr hl
  t_nonneg := fun _ y => (ratio_bounds _ _ hρ hρ' y).1
  t_le := fun _ y => (ratio_bounds _ _ hρ hρ' y).2
  support := fun σ => D.H_support _ _ _ _ _ hρ hρ' hs _ (regular σ)
  exact_on_regular := by
    intro σ h
    have hb : chance s v G L i base σ.val ≠ 0 := by
      rw [chance_eq]
      exact (div_pos (base_positive _ hs)
        (Nat.cast_pos.mpr (availCard_pos σ.property i))).ne'
    simp only [h]
    exact Masks.corrected_exact _ _ _ _ hb

end Draw

/-- The disjoint draw with the eight summands of (36) and a ninth mask
for the denominator. -/
def parentEight (hρ : 0 < ρ) (hρ' : 9 * ρ ≤ 1/8)
    (v : V → Option C) (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : V → Finset C) (i : V) (d : C) (F : (V → C) → ℝ)
    (hs : s.card < Fintype.card C) (hr : G.neighborFinset i ⊆ s)
    (hl : L i = Reports.legal (s \ G.neighborFinset i) v)
    (hne : (Ω G L).Nonempty) (center c₁ : ℝ) (regular : ↥(Ω G L) → Bool) :
    Masks.Parent ↥(Ω G L) (Index V C) :=
  let D := categorical s hρ.le hρ'
  D.parent v G L i d F hρ (by linarith) hs hr hl hne center regular
    (fun σ w => max (Masks.total (D.U (slots v G i σ.val) (G.neighborFinset i) w) 8)
      (c₁ * Fintype.card C / 2)) 8

end Endpoint.JointReport
