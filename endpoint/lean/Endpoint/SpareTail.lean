import Endpoint.SpareTailBound
import Endpoint.SpareTailAcceptedRetention

/-! # The rejection estimate for the accepted reveal profile -/

open Finset ColoringFiveQuarters
open scoped Classical

noncomputable section
namespace Endpoint.History.Frame

variable {V C S : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  [Fintype S] [DecidableEq S] {n q R : ℕ} (A : Frame V C) (d : C) (j : S ↪ V)
  (F : (V → C) → ℝ) {a c E decay : ℝ}

omit [DecidableEq V] in
private theorem rejection_budget (H : Finset V) {b ζ : ℝ}
    (hdec : decay ≤ 1) (hdec' : decay ≤ c * ζ / 4) (hdec'' : decay * q ≤ b) :
    Fintype.card V * Real.exp (-(q : ℝ)) +
      H.card * (Real.exp (-c * (ζ * q) / 4) + Real.exp (-b)) ≤
        3 * (Fintype.card V * Real.exp (-decay * q)) := by
  have hq := Nat.cast_nonneg (α:=ℝ) q
  have h₁ := Real.exp_le_exp.mpr (show -(q:ℝ) ≤ -decay * q by
    linarith only [mul_le_mul_of_nonneg_right hdec hq])
  have h₂ := Real.exp_le_exp.mpr (show -c * (ζ * q) / 4 ≤ -decay * q by
    linarith only [mul_le_mul_of_nonneg_right hdec' hq])
  have h₃ := Real.exp_le_exp.mpr (show -b ≤ -decay * q by linarith only [hdec''])
  have hH : (H.card:ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ H
  exact (add_le_add (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _))
    (mul_le_mul hH (add_le_add h₂ h₃) (by positivity) (Nat.cast_nonneg _))).trans_eq (by ring)

/-- The variance before acceptance is at most the accepted mean of the
initial pin variances plus the same error budget used by the reveal steps. -/
theorem accepted_rejection
    (bad : (V → C) → Prop) [DecidablePred bad] (H : Finset V) (b ζ : ℝ)
    (hc : 0 ≤ c) (hc' : Real.exp c ≤ 3/2)
    (hq : ∀ v, A.graph.degree v ≤ q) (ha : 0 < a) (hq' : 0 < q)
    (hh : 2 * n ≤ Fintype.card S)
    (hs : (n : ℝ) * (8 * (1 + 14 / a)) ≤ c * Fintype.card S)
    (ht : (n : ℝ) ≤ Real.exp (-2 / a) * Fintype.card S)
    (hnear : ∀ v ∈ H, ζ * q ≤ (A.near j v).card)
    (hgain : 2 * b ≤ n * ((1 - Real.exp (-1)) * (ζ * q) / (8 * Fintype.card S)))
    (hbad : ∀ σ ∈ A.space, ¬ bad σ → ∀ u, 2 * (a * q) ≤
      (availCard A.graph A.palette σ (j u) : ℝ))
    (hn : finNormSq A.space F = 1) (hdec : decay ≤ 1)
    (hdec' : decay ≤ c * ζ / 4) (hdec'' : decay * q ≤ b) (hR : 3 ≤ R)
    (hE : finInner A.space F (Lop A.graph A.palette F) + finE A.space (Order.exception bad F) +
      Fintype.card V * Real.exp (-decay * q) ≤ E) :
    let P := A.acceptedProfile d j F (a * q) H b n
    A.varianceSeq d j F n ≤ (∑ h, P.μ h * P.W h (P.count h)) + R * E := by
  dsimp only
  rw [acceptedProfile_top]
  refine (A.rejection_actual d j F bad H b ζ hc hc' hq ha hq' hh hs ht hnear hgain hbad).trans
    (add_le_add le_rfl ?_)
  rw [hn,mul_one]
  have he : 0 ≤ finInner A.space F (Lop A.graph A.palette F) := by
    rw [space,finInner_Lop_eq_sum_normSq]
    exact sum_nonneg fun _ _ => finNormSq_nonneg _ _
  have hb : 0 ≤ finE A.space (Order.exception bad F) :=
    finE_nonneg _ fun y _ => Order.exception_nonneg bad F y
  have hpos : 0 ≤ E := (add_nonneg (add_nonneg he hb) (by positivity)).trans hE
  apply le_trans _ (mul_le_mul_of_nonneg_right (show (3 : ℝ) ≤ R by exact_mod_cast hR) hpos)
  linarith only [he,hb,hE,rejection_budget H hdec hdec' hdec'']

end Endpoint.History.Frame
