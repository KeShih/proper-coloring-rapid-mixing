import Bit.Statements
import Bit.ExtraGrowth

/-! The list bound with exceptional vertices, first in the combined
size and then in the original input size under a polynomial bound on
the number of branches. All resource bounds hold for every tape. -/
open Finset Potts Potts.Final Thermal.Exceptions
namespace Bit.Work
open Growth
noncomputable section

def branchBudget (m n : ℕ) : ℕ :=
  allowance m (exceptionLength n n n n) (branchTime n n) (exceptionWidth n n n n)

lemma branch_poly {f g : ℕ → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun i => branchBudget (f i) (g i)) :=
  p_allowance hf (p_exceptionLength hg hg hg hg) (p_branchTime hg hg)
    (p_exceptionWidth hg hg hg hg)

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {β : Sym2 V → ℚ} {ε δ : ℚ} {m n : ℕ}

lemma exceptional_scheme (hb : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (he : 0 < ε) (he1 : ε < 1) (hd : 0 < δ) (hd1 : δ < 1)
    (hm : listMass G L β ε δ ≤ n)
    (hr : (∏ i ∈ exceptional G L β, (L i).card) ≤ n) :
    Scheme (exceptMachine G L β ε δ) (trueZ G β L) ε δ m (branchBudget m n) := by
  have ha := (exceptional_rational (L := L) hb he he1 hd hd1).2
  rw [← except_erases] at ha
  have hi := hr
  rw [← count_branches] at hi
  have hn : listSize G L ≤ n := by unfold listMass at hm; omega
  have hk : dataWidth G β ε δ ≤ n := by unfold listMass at hm; omega
  have hd' : Nat.clog 2 (invUp δ) ≤ n := by unfold listMass at hm; omega
  have he' : invUp ε ≤ n := by unfold listMass at hm; omega
  have hN : branchN (listSize G L) ≤ branchN n := by unfold branchN; gcongr
  have hK : branchK (dataWidth G β ε δ) (∏ i ∈ exceptional G L β, (L i).card) ≤
      branchK n n := by unfold branchK; omega
  refine scheme_of ha.1 (ha.2.1.trans ?_) (fun w => (ha.2.2 w).mono ?_)
    (except_ticks hb he he1 hd hd1 hm hi)
  · exact Nat.mul_le_mul hr (tape_mono hN he' (Nat.add_le_add (Nat.succ_le_succ hr) hd'))
  · exact Nat.mul_le_mul hr (Nat.succ_le_succ
      (Nat.add_le_add (result_mono hN he' hK) (Nat.mul_le_mul hN hK)))

/-- A single polynomial for all inputs measured together with the
assignment count R, including R = 0. -/
theorem corollary_1_1 :
    ∃ a d : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W]
      (H : SimpleGraph W) [DecidableRel H.Adj] (A : W → Finset ℕ) (b : Sym2 W → ℚ)
      (e t : ℚ), (∀ i ∈ H.edgeFinset, 0 ≤ b i ∧ b i ≤ 1) →
      0 < e → e < 1 → 0 < t → t < 1 →
      let u := listMass H A b e t + ∏ i ∈ exceptional H A b, (A i).card
      Certified (exceptMachine H A b e t) (trueZ H b A) e t u (a*(u+1)^d) := by
  obtain ⟨a,d,h⟩ := branch_poly Poly.var Poly.var
  refine ⟨a,d,?_⟩
  intro W _ _ H _ A b e t hb he he1 ht ht1
  let r := ∏ i ∈ exceptional H A b, (A i).card
  let u := listMass H A b e t
  exact (scheme_mono (exceptional_scheme hb he he1 ht ht1
    (Nat.le_add_right u r) (Nat.le_add_left r u)) (h (u+r))).certified

/-- For each polynomial cap on R, the scheme has one complexity
polynomial in the original mass, independent of the instance. -/
theorem polynomial_exceptions {f : ℕ → ℕ} (hf : Poly f) :
    ∃ a d : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W]
      (H : SimpleGraph W) [DecidableRel H.Adj] (A : W → Finset ℕ) (b : Sym2 W → ℚ)
      (e t : ℚ), (∀ i ∈ H.edgeFinset, 0 ≤ b i ∧ b i ≤ 1) →
      0 < e → e < 1 → 0 < t → t < 1 →
      let u := listMass H A b e t
      (∏ i ∈ exceptional H A b, (A i).card) ≤ f u →
      Certified (exceptMachine H A b e t) (trueZ H b A) e t u (a*(u+1)^d) := by
  obtain ⟨a,d,h⟩ := branch_poly Poly.var (Poly.var.add hf)
  refine ⟨a,d,?_⟩
  intro W _ _ H _ A b e t hb he he1 ht ht1 u hr
  exact (scheme_mono (exceptional_scheme hb he he1 ht ht1
    (Nat.le_add_right u (f u)) (hr.trans (Nat.le_add_left _ _))) (h u)).certified

end
end Bit.Work
#print axioms Bit.Work.corollary_1_1
#print axioms Bit.Work.polynomial_exceptions
