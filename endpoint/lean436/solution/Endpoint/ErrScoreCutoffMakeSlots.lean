import Endpoint.ErrScoreCutoffMakeCounts
import Endpoint.ErrScoreCutoffMakeRamp

/-! # Ignoring the negative slots of a report -/

open Finset
open scoped Classical
noncomputable section

namespace Endpoint.Cutoff

open Reports ReportLaw Erasure

variable {V C : Type*} [DecidableEq V] [DecidableEq C] [Fintype C]
  (s : Finset V) (a b ρ : ℝ) (x : V → Option C) (y : Index V C)

def masked (i : V) : Option C :=
  match tests y i with
  | .forbid _ => none
  | _ => x i

def peak := univ.sup fun c => (holders s x c).card

omit [DecidableEq V] in
lemma holder_peak (c : C) : (holders s x c).card ≤ peak s x :=
  Finset.le_sup (f := fun d => (holders s x d).card) (mem_univ c)

lemma peak_le (z : V → Option C) (E : Finset V) (he : ∀ i ∈ s, i ∉ E → x i = z i) :
    peak s x ≤ peak s z + E.card :=
  Finset.sup_le fun c _ => (holders_le s x z E he c).trans
    (Nat.add_le_add_right (holder_peak s z c) _)

def value := root a b ρ (Fintype.card C) (legal s (masked x y)).card
  (peak s (masked x y)) ^ 2

theorem value_bounds : 0 ≤ value s a b ρ x y ∧ value s a b ρ x y ≤ 1 := by
  have h := root_bounds a b ρ (Fintype.card C) (legal s (masked x y)).card
    (peak s (masked x y))
  exact ⟨sq_nonneg _, pow_le_one₀ h.1 h.2⟩

omit [Fintype C] in
lemma masked_holders (c : C) : holders s (masked x y) c ⊆ holders s x c := by
  intro i hi
  obtain ⟨hs,hc⟩ := mem_filter.mp hi
  apply mem_filter.mpr
  refine ⟨hs,?_⟩
  unfold masked at hc
  split at hc <;> simp_all

lemma masked_legal : legal s x ⊆ legal s (masked x y) := by
  intro c hc
  exact mem_filter.mpr ⟨mem_univ _,Nat.eq_zero_of_le_zero
    ((card_le_card (masked_holders s x y c)).trans_eq (mem_filter.mp hc).2)⟩

omit [Fintype C] in
lemma masked_agree (x' : V → Option C)
    (hpass : ∀ i ∈ s, tests y i ≠ .any →
      (tests y i).check (x i) = true ∧ (tests y i).check (x' i) = true)
    (i : V) (hi : i ∈ s) (hne : tests y i ≠ .any) : masked x y i = masked x' y i := by
  obtain ⟨h₁,h₂⟩ := hpass i hi hne
  unfold masked
  cases h : tests y i <;> simp [h,Test.check] at h₁ h₂ hne ⊢ <;> exact h₁.trans h₂.symm

lemma statistics_diff (x' : V → Option C)
    (hpass : ∀ i ∈ s, tests y i ≠ .any →
      (tests y i).check (x i) = true ∧ (tests y i).check (x' i) = true)
    (E : Finset V) (he : ∀ i ∈ s, tests y i = .any → i ∉ E → x i = x' i) :
    |((legal s (masked x' y)).card : ℝ) - (legal s (masked x y)).card| ≤ E.card ∧
    |(peak s (masked x' y) : ℝ) - peak s (masked x y)| ≤ E.card := by
  have hf : ∀ i ∈ s, i ∉ E → masked x y i = masked x' y i := by
    intro i hi h
    by_cases ht : tests y i = .any
    · simp [masked, ht, he i hi ht h]
    exact masked_agree s x y x' hpass i hi ht
  have hr : ∀ i ∈ s, i ∉ E → masked x' y i = masked x y i := fun i hi h => (hf i hi h).symm
  have aux {u v : ℕ} (hu : u ≤ v + E.card) (hv : v ≤ u + E.card) :
      |(v : ℝ) - u| ≤ E.card := by
    have h₁ : (u : ℝ) ≤ v + (E.card : ℝ) := by exact_mod_cast hu
    have h₂ : (v : ℝ) ≤ u + (E.card : ℝ) := by exact_mod_cast hv
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact ⟨aux (legal_le s _ _ E hf) (legal_le s _ _ E hr),
    aux (peak_le s _ _ E hf) (peak_le s _ _ E hr)⟩

theorem value_local (x' : V → Option C)
    (hpass : ∀ i ∈ s, tests y i ≠ .any →
      (tests y i).check (x i) = true ∧ (tests y i).check (x' i) = true)
    (he : ∀ i ∈ s, tests y i = .any → x i = x' i) :
    value s a b ρ x y = value s a b ρ x' y := by
  obtain ⟨hL,hM⟩ := statistics_diff s x y x' hpass ∅ (fun i hi h _ => he i hi h)
  simp only [card_empty,Nat.cast_zero,abs_nonpos_iff,sub_eq_zero] at hL hM
  unfold value
  rw [hL,hM]

end Endpoint.Cutoff
end
