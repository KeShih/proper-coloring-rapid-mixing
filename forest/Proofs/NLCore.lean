import Proofs.NLPrice

/-! Proposition 7.2 for positive factors, with activities already read as leaves. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
open Finset ColoringFiveQuarters Potts Potts.CubeCalc Potts.EdgeProj

namespace NL
noncomputable section

/-- Unnormalized variance: total mass times variance. -/
def spread {X : Type*} (Λ : Finset X) (μ f : X → ℝ) : ℝ :=
  ∑ x ∈ Λ, μ x * f x ^ 2 - (∑ x ∈ Λ, μ x * f x) ^ 2 / ∑ x ∈ Λ, μ x

theorem spread_center {X : Type*} (Λ : Finset X) (μ f : X → ℝ) (hZ : 0 < ∑ x ∈ Λ, μ x) :
    ∑ x ∈ Λ, μ x * (f x - (∑ y ∈ Λ, μ y * f y) / ∑ y ∈ Λ, μ y) ^ 2 = spread Λ μ f := by
  set Z := ∑ x ∈ Λ, μ x with hZdef
  set M := ∑ y ∈ Λ, μ y * f y with hM
  have e : ∑ x ∈ Λ, μ x * (f x - M / Z) ^ 2 =
      ∑ x ∈ Λ, μ x * f x ^ 2 - 2 * (M / Z) * M + (M / Z) ^ 2 * Z := by
    rw [hM, hZdef, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring
  rw [e, spread, ← hM, ← hZdef]
  field_simp
  ring

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {β : Sym2 V → ℝ} {A : V → Finset ℕ} {q : ℕ}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {w : V → ℝ} {S : ι → Finset V} {t : ι → ℝ}
  {u : ι → (V → ℕ) → ℝ} {J : Finset ι} {W : (V → ℕ) → ℝ} {h : V → ℕ → ℝ}

theorem core (hA : ∀ v, A v ⊆ range q) (hβ : ∀ e ∈ G.edgeFinset, 0 < β e ∧ β e ≤ 1)
    (hw : ∀ i, 0 < w i) (hs : ∀ i, 2 ≤ (A i).card → w i ≤ effSpare G β A i)
    (ht : ∀ j, 0 < t j) (cap : ∀ i, ∑ j with i ∈ S j, t j ≤ w i)
    (hu : ∀ j, LocalTo (S j) (u j)) (hJ : ∀ j ∈ J, (S j).card = 1)
    (hW : ∀ y z, |W y - W z| ≤ ∑ j ∈ J, |u j y - u j z|)
    (hh : ∀ j, ∀ i ∈ S j, ∀ c ∈ A i, 0 < h i c ∧ h i c ≤ 1)
    (leaf : ∀ j, ∀ i ∈ S j, ∀ c ∈ A i, ∃ v, G.Adj i v ∧ A v = {c} ∧ β s(i, v) = h i c)
    (hZ : 0 < ∑ x ∈ Fintype.piFinset A, pw G β A x) :
    spread (Fintype.piFinset A) (pw G β A) (fun y => W y + ∑ j ∈ univ \ J, u j y) ≤
      ∑ j, price A (S j) h / t j * spread (Fintype.piFinset A) (pw G β A) (u j) := by
  have hβ' : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1 :=
    fun e he => ⟨(hβ e he).1.le, (hβ e he).2⟩
  set g : (V → ℕ) → ℝ := fun y => W y + ∑ j ∈ univ \ J, u j y
  have h1 := poincare_avgGen G β A q hA hβ hw one_pos (fun i hi => by
    rw [one_mul]; exact hs i hi) g
  rw [one_mul, avg_energy] at h1
  have h2 : avg G β (fun R => ∑ x ∈ Ω (hard R) A, g x * gen (hard R) A w g x) ≤
      ∑ j, bill G β A (u j) / t j := by
    have e : ∑ j, bill G β A (u j) / t j = avg G β (fun R => ∑ p ∈ pairs A, ∑ x ∈ Ω (hard R) A,
        ∑ j, cv (hard R) A (u j) x p.1 p.2 / t j) := by
      have e1 : ∀ j, bill G β A (u j) / t j = avg G β (fun R => ∑ p ∈ pairs A,
          ∑ x ∈ Ω (hard R) A, cv (hard R) A (u j) x p.1 p.2 / t j) := by
        intro j
        rw [div_eq_inv_mul, bill, ← avg_mul]
        refine avg_congr fun R _ => ?_
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun p _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun x _ => by rw [div_eq_inv_mul]
      rw [sum_congr rfl fun j _ => e1 j, ← avg_sum]
      refine avg_congr fun R _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun p _ => ?_
      rw [sum_comm]
    rw [e]
    refine avg_mono hβ' fun R _ => ?_
    rw [sum_mul_gen_eq]
    refine sum_le_sum fun p _ => sum_le_sum fun x _ => ?_
    refine le_trans (le_of_eq (sum_congr rfl fun K _ => by rw [← sq])) ?_
    exact cube_step ht cap hu hJ hW x p.1 p.2
  refine h1.trans ((mul_le_mul_of_nonneg_left h2 zero_le_two).trans ?_)
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  set m := (∑ y ∈ Fintype.piFinset A, pw G β A y * u j y) / ∑ y ∈ Fintype.piFinset A, pw G β A y
  have h3 := bill_le (u := fun x => u j x - m) hA hβ' (hh j) (leaf j)
    (fun y z hyz => by dsimp only; rw [hu j y z hyz])
  rw [bill_shift, spread_center _ _ _ hZ] at h3
  rw [mul_div_assoc', div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right h3 (ht j).le

end
end NL
