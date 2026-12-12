import Endpoint.MultiChargesWinner
import Endpoint.MultiChargesLocal
import Endpoint.MultiLeafCost

/-! # Pair contributions to the spare-weighted cost -/

open Finset ColoringFiveQuarters Endpoint.Forest Endpoint.Palette.LeafEnergy
open scoped Classical

namespace Endpoint.Multi

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] (M : Multi V)
  (L : V → Finset ℕ) (σ : V → ℕ)
local notation "X" => {s // s ∈ Ω (support M) L}


def penalty (w : V → ℝ) (f : X → ℝ) : ℝ :=
  cost (fun k => ∑ i ∈ chooseMin w (M.trees L σ k), M.spare L i)
    (slow (M.rows L σ) (M.weight L σ w) f)

def spareAction (w : V → ℝ) (p : Finset ℕ) (f : X → ℝ) (s : X) : ℝ :=
  mix (M.rows L σ) (M.pairRows L σ p) (M.trees L σ) (clean w (M.spare L)) f s

def hitAction (w : V → ℝ) (p : Finset ℕ) (i j : V) (f : X → ℝ) (s : X) : ℝ :=
  mix (M.rows L σ) (M.pairRows L σ p) (M.trees L σ)
    (fun D => if i ∈ chooseMin w D ∧ s.val j ∈ p then (factor w D) ^ 2 else 0) f s

def debit (w : V → ℝ) (p : Finset ℕ) (i j : V) (f : X → ℝ) (s : X) : ℝ :=
  M.spareAction L σ w p f s - M.hitAction L σ w p i j f s - M.hitAction L σ w p j i f s

def credit (w : V → ℝ) (p : Finset ℕ) (i : V) (q : ℝ) (f : X → ℝ) (s : X) : ℝ :=
  M.spareAction L σ w p f s + q * M.hitAction L σ w p i i f s

variable (w : V → ℝ) (p : Finset ℕ) (i j : V)

theorem penalty_sum (f : X → ℝ) {T : Finset ℕ} (hL : ∀ i, L i ⊆ T) :
    M.penalty L σ w f =
      ∑ p ∈ T.powersetCard 2, ∑ s, M.spareAction L σ w p f s * f s :=
  M.cost_clean L σ hL w f

theorem sum_debit (f : X → ℝ) :
    (∑ s, M.debit L σ w p i j f s * f s) =
    (∑ s, M.spareAction L σ w p f s * f s) -
      (M.winCharge L σ w p i j f + M.winCharge L σ w p j i f) := by
  simp only [debit, hitAction, sub_mul, sum_sub_distrib, winCharge_bilinear, sub_add_eq_sub_sub]

theorem sum_credit (f : X → ℝ) (q : ℝ) :
    (∑ s, M.credit L σ w p i q f s * f s) =
    (∑ s, M.spareAction L σ w p f s * f s) + q * M.winCharge L σ w p i i f := by
  simp only [credit, hitAction, add_mul, sum_add_distrib, winCharge_bilinear, mul_sum, mul_assoc]

theorem hitAction_zero (f : X → ℝ) (s : X) (hj : s.val j ∉ p) :
    M.hitAction L σ w p i j f s = 0 := by
  simp [hitAction, mix, hj]

theorem debit_outside (f : X → ℝ) (s : X) (hi : s.val i ∉ p) (hj : s.val j ∉ p) :
    M.debit L σ w p i j f s = M.spareAction L σ w p f s := by
  rw [debit, hitAction_zero _ _ _ _ _ _ _ _ _ hj, hitAction_zero _ _ _ _ _ _ _ _ _ hi,
    sub_zero, sub_zero]

theorem credit_outside (f : X → ℝ) (s : X) (q : ℝ) (hi : s.val i ∉ p) :
    M.credit L σ w p i q f s = M.spareAction L σ w p f s := by
  rw [credit, hitAction_zero _ _ _ _ _ _ _ _ _ hi, mul_zero, add_zero]

end
end Endpoint.Multi
