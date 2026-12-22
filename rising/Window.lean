import Mathlib

/-!
# Subdivision and the error above the inverse-linear window

The first two chains compute the sum over internal states with fixed
endpoints. The last estimates turn a radius bound after subdivision into
a size bound and control the error from deleting positive interactions.
-/

open Finset
noncomputable section
namespace Rising.Window

variable {X : Type*} [Fintype X] [DecidableEq X]

def copy (A : X → X → ℝ) : ℕ → X → X → ℝ
  | 0, i, j => A i j
  | n+1, i, j => ∑ k, (if i=k then (1:ℝ) else 0)*copy A n k j

theorem equality_chain (A : X → X → ℝ) (n : ℕ) (i j : X) :
    copy A n i j = A i j := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [copy,ih]

def alternate (A : Bool → Bool → ℝ) : ℕ → Bool → Bool → ℝ
  | 0, i, j => A i j
  | n+1, i, j => ∑ k, (if i=k then (0:ℝ) else 1)*alternate A n k j

theorem flip (A : Bool → Bool → ℝ) (n : ℕ) (i j : Bool) :
    alternate A (n+1) i j = alternate A n (!i) j := by
  cases i <;> simp [alternate]

theorem even_chain (A : Bool → Bool → ℝ) (m : ℕ) (i j : Bool) :
    alternate A (2*m) i j = A i j := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.mul_succ,show 2*m+2 = 2*m+1+1 by omega,flip,flip,Bool.not_not,ih]

theorem radius {L : ℕ} (hL : 0 < L) {r d : ℝ} (hr : 0 ≤ r) (hd : 2 ≤ d)
    (lift : r^L ≤ d-1) : r ≤ 1+(d-2)/L := by
  have h : (0:ℝ) < L := by exact_mod_cast hL
  have hx : 0 ≤ (d-2)/L := div_nonneg (by linarith) h.le
  apply (pow_le_pow_iff_left₀ hr (by positivity) hL.ne').mp
  refine lift.trans (le_trans ?_ (one_add_mul_le_pow (by linarith : -2 ≤ (d-2)/L) L))
  rw [mul_div_cancel₀ _ h.ne']
  linarith

theorem excess {e n z : ℝ} (hn : 0 < n)
    (h : 1+2*e/n ≤ 1+z) : e ≤ n*z/2 := by
  have h' : 2*e/n ≤ z := by linarith only [h]
  linarith only [(div_le_iff₀ hn).mp h']

theorem delete_edges {T E : Type*} [Fintype T]
    (s : Finset E) (p : T → ℝ) (q : T → E → ℝ) {b : ℝ}
    (hb : 0 < b) (hp : ∀ t, 0 ≤ p t)
    (hq : ∀ t, ∀ e ∈ s, b ≤ q t e ∧ q t e ≤ 1) :
    b^s.card*(∑ t, p t) ≤ ∑ t, p t*(∏ e ∈ s, q t e) ∧
      (∑ t, p t*(∏ e ∈ s, q t e)) ≤ ∑ t, p t := by
  constructor
  · rw [mul_sum]
    refine sum_le_sum fun t _ => ?_
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ (hp t)
    rw [← prod_const]
    exact prod_le_prod (fun _ _ => hb.le) (fun e he => (hq t e he).1)
  · exact sum_le_sum fun t _ => mul_le_of_le_one_right (hp t)
      (prod_le_one (fun e he => hb.le.trans (hq t e he).1) (fun e he => (hq t e he).2))

theorem log_error {z z' b : ℝ} {k : ℕ}
    (hp : 0 < z') (hb : 0 < b) (lo : b^k*z' ≤ z) (hi : z ≤ z') :
    0 ≤ Real.log z' - Real.log z ∧
      Real.log z' - Real.log z ≤ k*Real.log b⁻¹ := by
  have hbp : 0 < b^k*z' := by positivity
  have h := Real.log_le_log hbp lo
  rw [Real.log_mul (by positivity) hp.ne',Real.log_pow] at h
  rw [Real.log_inv]
  exact ⟨sub_nonneg.mpr (Real.log_le_log (hbp.trans_le lo) hi),by linarith only [h]⟩

end Rising.Window
end
