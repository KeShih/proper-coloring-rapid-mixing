import Proofs.NLCube
import Potts.Mixing.EdgePoincare

/-! Averages over the random hard edges, without blanks. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
open Finset ColoringFiveQuarters Potts Potts.CubeCalc Potts.EdgeProj

namespace NL
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (β : Sym2 V → ℝ) (A : V → Finset ℕ) (q : ℕ)

/-- Prior probability that `R` is the set of hard edges. -/
def pr (R : Finset (Sym2 V)) : ℝ := ∏ e ∈ G.edgeFinset, if e ∈ R then 1 - β e else β e

/-- Prior average. -/
def avg (Ψ : Finset (Sym2 V) → ℝ) : ℝ := ∑ R ∈ G.edgeFinset.powerset, pr G β R * Ψ R

variable {G β A q}

theorem pr_nonneg (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1) (R : Finset (Sym2 V)) :
    0 ≤ pr G β R := by
  refine prod_nonneg fun e he => ?_
  have := hβ e he
  split_ifs <;> linarith

theorem avg_mono (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1) {Ψ Ψ' : Finset (Sym2 V) → ℝ}
    (h : ∀ R ∈ G.edgeFinset.powerset, Ψ R ≤ Ψ' R) : avg G β Ψ ≤ avg G β Ψ' :=
  sum_le_sum fun R hR => mul_le_mul_of_nonneg_left (h R hR) (pr_nonneg hβ R)

theorem avg_sum {ι : Type*} (s : Finset ι) (Ψ : ι → Finset (Sym2 V) → ℝ) :
    avg G β (fun R => ∑ i ∈ s, Ψ i R) = ∑ i ∈ s, avg G β (Ψ i) := by
  unfold avg
  simp only [mul_sum]
  exact sum_comm

theorem avg_mul (c : ℝ) (Ψ : Finset (Sym2 V) → ℝ) :
    avg G β (fun R => c * Ψ R) = c * avg G β Ψ := by
  unfold avg
  rw [mul_sum]
  exact sum_congr rfl fun R _ => by ring

theorem avg_congr {Ψ Ψ' : Finset (Sym2 V) → ℝ}
    (h : ∀ R ∈ G.edgeFinset.powerset, Ψ R = Ψ' R) : avg G β Ψ = avg G β Ψ' :=
  sum_congr rfl fun R hR => by rw [h R hR]

/-- A flag average without blanks sums over the hard edges alone. -/
theorem flags_avg (Ψ : Finset (Sym2 V) × Finset V → ℝ) :
    ∑ F ∈ flags G, prior G β 0 F * Ψ F = avg G β fun R => Ψ (R, ∅) := by
  unfold flags avg
  rw [sum_product]
  refine sum_congr rfl fun R _ => ?_
  rw [sum_eq_single ∅]
  · congr 1
    simp [prior, pr]
  · intro D _ hD
    rw [prior_zero_of_ne G β (F := (R, D)) hD, zero_mul]
  · simp

theorem inst_eq (R : Finset (Sym2 V)) : inst A q (R, ∅) = Ω (hard R) A := by
  simp only [inst, flagList_empty]

/-- Averaging over the hard edges gives the spin weight. -/
theorem avg_inst (hA : ∀ v, A v ⊆ range q) (f : (V → ℕ) → ℝ) :
    avg G β (fun R => ∑ x ∈ Ω (hard R) A, f x) =
      ∑ x ∈ Fintype.piFinset A, pw G β A x * f x := by
  rw [← sum_prior_inst G β A q hA f, flags_avg]
  simp only [inst_eq]

/-- The energy of the averaged generator. -/
theorem avg_energy (w : V → ℝ) (f : (V → ℕ) → ℝ) :
    ∑ x ∈ Fintype.piFinset A, f x * avgGen G β 0 A q w f x =
      avg G β fun R => ∑ x ∈ Ω (hard R) A, f x * gen (hard R) A w f x := by
  rw [← sum_states_avgGen G β A q w, sum_avgGen_eq G β A q 0 w, flags_avg]
  simp only [inst_eq, flagList_empty]

/-- The flag of an edge that is not monochromatic keeps its prior. -/
theorem avg_soft (hA : ∀ v, A v ⊆ range q) {e : Sym2 V} (he : e ∈ G.edgeFinset)
    (f : (V → ℕ) → ℝ) (hf : ∀ x ∈ Fintype.piFinset A, e ∈ mono G x → f x = 0) :
    avg G β (fun R => ∑ x ∈ Ω (hard R) A, if e ∉ R then f x else 0) =
      β e * ∑ x ∈ Fintype.piFinset A, pw G β A x * f x := by
  set β₁ := Function.update β e 1
  have h1 : ∀ R, pr G β R * (if e ∉ R then 1 else 0) = β e * pr G β₁ R := by
    intro R
    unfold pr
    rw [← mul_prod_erase _ _ he, ← mul_prod_erase _ _ he]
    have : ∏ e' ∈ G.edgeFinset.erase e, (if e' ∈ R then 1 - β₁ e' else β₁ e') =
        ∏ e' ∈ G.edgeFinset.erase e, (if e' ∈ R then 1 - β e' else β e') :=
      prod_congr rfl fun e' h' => by
        simp only [β₁, Function.update_of_ne (mem_erase.mp h').1]
    rw [this]
    by_cases hR : e ∈ R <;> simp [hR, β₁]
  have h2 : ∀ x ∈ Fintype.piFinset A, pw G β₁ A x * f x = pw G β A x * f x := by
    intro x hxA
    by_cases hx : e ∈ mono G x
    · rw [hf x hxA hx, mul_zero, mul_zero]
    · unfold pw
      congr 2
      refine prod_congr rfl fun e' h' => ?_
      simp only [β₁]
      rw [Function.update_of_ne]
      rintro rfl
      exact hx h'
  rw [← sum_congr rfl h2, ← avg_inst (β := β₁) hA f, ← avg_mul]
  refine sum_congr rfl fun R _ => ?_
  rw [mul_left_comm, ← mul_assoc, ← h1 R, mul_assoc]
  congr 1
  by_cases hR : e ∈ R <;> simp [hR]

end
end NL
