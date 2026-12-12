import Endpoint.ExploreTreeUnionCount
import Endpoint.ExploreTreeUnionScale

/-! # Simultaneous control over discoveries

The cutoff and the requested accuracy are chosen before the number of
vertices, the number of colors and the coloring law. The union covers all
marked vertices and exceptional sets of the permitted size. An arbitrary
predicate can restrict the ordered color pairs, for example to distinct colors.
-/

namespace Endpoint.Explore

open Finset Real
open scoped Classical

universe u v

/-- Two colors cost at most four powers and the marked vertex costs one. -/
theorem discovery_case_count (V : Type*) [Fintype V] [DecidableEq V] (q k : ℕ)
    (hq : q ≤ 2 * Fintype.card V) :
    Fintype.card (Fin q × Fin q × {s : Finset V // s.card ≤ k} × V) ≤
      (Fintype.card V + 1)^(k+5) := by
  let n := Fintype.card V
  have hc : q ≤ (n+1)^2 := hq.trans (by unfold n; nlinarith)
  simp only [Fintype.card_prod, Fintype.card_fin]
  refine (Nat.mul_le_mul hc (Nat.mul_le_mul hc
    (Nat.mul_le_mul (exception_count V k) (Nat.le_succ n)))).trans ?_
  change (n+1)^2 * ((n+1)^2 * ((n+1)^k * (n+1))) ≤ (n+1)^(k+5)
  rw [pow_add]
  exact le_of_eq (by ring)

/-- Explicit parameters for an arbitrary family of ordered color pairs. -/
theorem failure_union_on (k r : ℕ) (C : ℝ)
    (V : Type u) [Fintype V] [DecidableEq V] (X : Type v) (q T L : ℕ)
    (Ω : Finset X) (μ : X → ℝ) (P : Fin q → Fin q → Prop)
    (F : Fin q → Fin q → Finset V → V → X → Prop)
    (hq : q ≤ 2 * Fintype.card V) (hT : k + 6 + r ≤ T)
    (hL : cutoffCoeff (k+6+r) C * log (Fintype.card V + 1 : ℝ) ≤ L)
    (hμ : ∀ x ∈ Ω, 0 ≤ μ x)
    (hcase : ∀ a b, P a b → ∀ s : Finset V, s.card ≤ k → ∀ z,
      (∑ x ∈ Ω with F a b s z x, μ x) ≤ C / 2^L + 1 / (Fintype.card V + 1 : ℝ)^T) :
    (∑ x ∈ Ω with ∃ a b, P a b ∧ ∃ s : Finset V, s.card ≤ k ∧ ∃ z, F a b s z x, μ x)
      ≤ 1 / (Fintype.card V + 1 : ℝ)^r := by
  by_cases hn : 0 < Fintype.card V
  · let I := Fin q × Fin q × {s : Finset V // s.card ≤ k} × V
    let H (i : I) (x : X) := P i.1 i.2.1 ∧ F i.1 i.2.1 i.2.2.1 i.2.2.2 x
    refine le_trans ?_ (total_error _ (k+5) r _ hn (discovery_case_count V q k hq))
    refine mass_any_le_card Ω μ
      (fun x => ∃ a b, P a b ∧ ∃ s : Finset V, s.card ≤ k ∧ ∃ z, F a b s z x)
      H _ hμ ?_ ?_
    · rintro x _ ⟨a,b,hp,s,hs,z,hx⟩
      exact ⟨(a,b,⟨s,hs⟩,z),hp,hx⟩
    · rintro ⟨a,b,⟨s,hs⟩,z⟩
      by_cases hp : P a b
      · simpa only [H, hp, true_and] using
          (hcase a b hp s hs z).trans (case_error _ _ _ _ C hn hT hL)
      · simp only [H, hp, false_and, filter_false, sum_empty]
        positivity
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_not_pos hn)
    simp

/-- Uniform constants for the union over all color pairs. -/
theorem failure_union (k r : ℕ) (C : ℝ) :
    ∃ T₀ : ℕ, ∃ B : ℝ, 0 < B ∧
    ∀ (V : Type u) [Fintype V] [DecidableEq V] (X : Type v) (q T L : ℕ)
      (Ω : Finset X) (μ : X → ℝ) (F : Fin q → Fin q → Finset V → V → X → Prop),
      q ≤ 2 * Fintype.card V → T₀ ≤ T → B * log (Fintype.card V + 1 : ℝ) ≤ L →
      (∀ x ∈ Ω, 0 ≤ μ x) →
      (∀ a b, ∀ s : Finset V, s.card ≤ k → ∀ z,
        (∑ x ∈ Ω with F a b s z x, μ x) ≤ C / 2^L + 1 / (Fintype.card V + 1 : ℝ)^T) →
      (∑ x ∈ Ω with ∃ a b, ∃ s : Finset V, s.card ≤ k ∧ ∃ z, F a b s z x, μ x)
        ≤ 1 / (Fintype.card V + 1 : ℝ)^r := by
  refine ⟨k+6+r, cutoffCoeff (k+6+r) C, cutoffCoeff_pos _ _ (by omega), ?_⟩
  intro V _ _ X q T L Ω μ F hq hT hL hμ hcase
  simpa only [true_and] using failure_union_on k r C V X q T L Ω μ
    (fun _ _ => True) F hq hT hL hμ (fun a b _ => hcase a b)

/-- Distinct colors suffice when the search always starts with a pair
of different colors. No estimate for a repeated color is required. -/
theorem failure_union_distinct (k r : ℕ) (C : ℝ) :
    ∃ T₀ : ℕ, ∃ B : ℝ, 0 < B ∧
    ∀ (V : Type u) [Fintype V] [DecidableEq V] (X : Type v) (q T L : ℕ)
      (Ω : Finset X) (μ : X → ℝ) (F : Fin q → Fin q → Finset V → V → X → Prop),
      q ≤ 2 * Fintype.card V → T₀ ≤ T → B * log (Fintype.card V + 1 : ℝ) ≤ L →
      (∀ x ∈ Ω, 0 ≤ μ x) →
      (∀ a b, a ≠ b → ∀ s : Finset V, s.card ≤ k → ∀ z,
        (∑ x ∈ Ω with F a b s z x, μ x) ≤ C / 2^L + 1 / (Fintype.card V + 1 : ℝ)^T) →
      (∑ x ∈ Ω with ∃ a b, a ≠ b ∧ ∃ s : Finset V, s.card ≤ k ∧ ∃ z, F a b s z x, μ x)
        ≤ 1 / (Fintype.card V + 1 : ℝ)^r := by
  refine ⟨k+6+r, cutoffCoeff (k+6+r) C, cutoffCoeff_pos _ _ (by omega), ?_⟩
  intro V _ _ X q T L Ω μ F hq hT hL hμ hcase
  refine le_trans (le_of_eq ?_)
    (failure_union_on k r C V X q T L Ω μ (· ≠ ·) F hq hT hL hμ hcase)
  refine sum_congr ?_ fun _ _ => rfl
  ext x
  simp only [mem_filter]

end Endpoint.Explore
