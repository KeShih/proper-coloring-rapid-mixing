import Endpoint.SweepFinalCore

/-! # A single exceptional set for the palette and multiplicity tests

The bounds are on the original coloring and apply to every possible
orientation of a terminal edge. The estimates use one fixed choice of
geometric coefficients for every permitted reveal threshold.
-/

open Finset ColoringFiveQuarters Endpoint.Geometry Endpoint.PaletteFloor
  Endpoint.External.JointSupport
open scoped Classical
noncomputable section

namespace Endpoint.Sweep

universe u

variable {a η b C K κ t ζ : ℝ}

private theorem split_accuracy {n : ℕ} (hn : 0 < n) (r : ℕ) :
    1 / ((n : ℝ) + 1)^(r+1) + 1 / ((n : ℝ) + 1)^(r+1) ≤
      1 / ((n : ℝ) + 1)^r := by
  have h₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  rw [pow_succ]
  field_simp
  linarith

section

variable {V : Type u} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ} {S : Finset V}
  {f : (V → ℕ) → ℝ}

def terminalBad (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (S : Finset V)
    (a : ℝ) : Finset ↥(Ω G (unifList q)) :=
  univ.filter fun x => lowEvent G q S (4*a*q) x.val ∨ crowded G q S (a/8) x.val

theorem terminal_good {x : ↥(Ω G (unifList q))} (hx : x ∉ terminalBad G q S a)
    (v : V) (hv : v ∈ S) :
    4*a*q ≤ ((avail G (unifList q) x.val v).card : ℝ) ∧
    ∀ c : ℕ, c < q → (((G.neighborFinset v).filter fun w => x.val w = c).card : ℝ) ≤
      (a/8)*q := by
  refine ⟨le_of_not_gt fun h => hx (mem_filter.mpr ⟨mem_univ _,Or.inl ⟨v,hv,h.le⟩⟩),
    fun c hc => le_of_not_gt fun h => ?_⟩
  exact hx (mem_filter.mpr ⟨mem_univ _,Or.inr ⟨v,hv,c,mem_range.mpr hc,h⟩⟩)

lemma tilted_sum (bad : Finset ↥(Ω G (unifList q))) (f : (V → ℕ) → ℝ) :
    (∑ x ∈ bad, (1 / ((Ω G (unifList q)).card : ℝ)) * f x ^ 2) =
      ∑ x ∈ bad, nu G q f x := by
  exact sum_congr rfl fun x _ => by unfold nu; ring

private lemma mass_eq (P : (V → ℕ) → Prop) [DecidablePred P] :
    ∑ x : St G q with P x.val, nu G q f x =
      finE (Ω G (unifList q)) (Order.exception P f) := by
  rw [nu_mass_eq]
  congr 1
  funext x
  by_cases hx : P x <;> simp [Order.exception,hx]

private lemma terminal_bad_le {α : ℝ} (ha' : 4*a ≤ α) :
    (∑ x ∈ terminalBad G q S a, (1 / ((Ω G (unifList q)).card : ℝ)) * f x ^ 2) ≤
      finE (Ω G (unifList q)) (Order.exception (lowEvent G q S (α*q)) f) +
      finE (Ω G (unifList q)) (Order.exception (crowded G q S (a/8)) f) := by
  rw [tilted_sum, ← mass_eq, ← mass_eq, ← sum_union_inter]
  refine le_trans ?_ (le_add_of_nonneg_right (sum_nonneg fun _ _ => nu_nonneg _ _))
  apply sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => nu_nonneg _ _)
  intro x hx
  rcases (mem_filter.mp hx).2 with ⟨v,hv,h⟩ | h
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,v,hv,
      h.trans (mul_le_mul_of_nonneg_right ha' (Nat.cast_nonneg _))⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩)

/-- Allow a second exceptional set, for instance a failed discovery
from any of the admissible marks. -/
theorem terminal_union [Nonempty V] {r : ℕ} {bad : Finset ↥(Ω G (unifList q))}
    (h₁ : (∑ x ∈ terminalBad G q S a, (1 / ((Ω G (unifList q)).card : ℝ)) * f x ^ 2) ≤
      1 / ((Fintype.card V : ℝ)+1)^(r+1))
    (h₂ : (∑ x ∈ bad, nu G q f x) ≤ 1 / ((Fintype.card V : ℝ)+1)^(r+1)) :
    (∑ x ∈ terminalBad G q S a ∪ bad, (1 / ((Ω G (unifList q)).card : ℝ)) * f x ^ 2) ≤
      1 / ((Fintype.card V : ℝ)+1)^r := by
  rw [tilted_sum] at h₁ ⊢
  refine le_trans ?_ ((add_le_add h₁ h₂).trans (split_accuracy Fintype.card_pos r))
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => nu_nonneg _ _)

end

theorem terminal_bad_tail (hbad : BadEstimate.{u}) (h : Coefficients C b K κ)
    (hη : 0 < η) (hη' : η ≤ fineMax b) (ht : 0 < t)
    (ht' : t ≤ seedMax η) (hz : ζ ≤ 1/10) (ha : 0 < a)
    (ha' : 4*a ≤ min (b*t^2) (η/8000000)) (r : ℕ) :
    ∃ K₀ J : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ),
      (∀ v, G.degree v + 2 ≤ q) →
      (K₀ : ℝ) * Real.log (Fintype.card V + (1 : ℝ)) ≤ q → q ≤ 2 * Fintype.card V →
      ∀ (I : Finset V), Joint G q t η I →
      ∀ f : (V → ℕ) → ℝ, finNormSq (Ω G (unifList q)) f = 1 →
      finInner (Ω G (unifList q)) f (Lop G (unifList q) f) ≤
        1 / ((Fintype.card V : ℝ) + 1)^J →
      (∑ x ∈ terminalBad G q (leftover G q t η I) a,
        (1 / ((Ω G (unifList q)).card : ℝ)) * f x ^ 2) ≤
        1 / ((Fintype.card V : ℝ) + 1)^r := by
  obtain ⟨K₁,J₁,h₁⟩ := two_scales.{u} h hη (hη'.trans (fineMax_le b)) ht
    (ht'.trans (seedMax_le η)) hz (r+1)
  obtain ⟨K₂,J₂,h₂⟩ := crowded_of_badmass hbad h hη hη' ht ht' hz
    (show 0 < a/8 by positivity) (r+1)
  refine ⟨K₁+K₂,J₁+J₂,?_⟩
  intro V _ _ _ G _ q hdeg hlo hhi I hI f hf he
  have hL (k : ℕ) (hk : k ≤ K₁+K₂) : k * Real.log ((Fintype.card V : ℝ)+1) ≤ q :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (Real.log_nonneg (by simp))).trans hlo
  have hJ (j : ℕ) (hj : j ≤ J₁+J₂) := he.trans
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by simp) hj))
  have hfloor := h₁ V G q hdeg (hL K₁ (by omega)) hhi I hI.1 hI.2.1 hI.2.2.2.2.1
    f hf (hJ J₁ (by omega))
  have hcrowd := h₂ V G q hdeg (hL K₂ (by omega)) hhi I hI f hf (hJ J₂ (by omega))
  refine (terminal_bad_le ha').trans ((add_le_add ?_ hcrowd).trans
    (split_accuracy Fintype.card_pos r))
  exact (exception_le _ _ _).trans (uniform_le.trans (le_trans
    (le_add_of_nonneg_right (sum_nonneg fun _ _ => finE_nonneg _ fun _ _ => by
      split <;> positivity)) hfloor))

end Endpoint.Sweep
