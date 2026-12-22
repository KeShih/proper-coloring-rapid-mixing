import Mathlib

/-!
# An elementary power bound for weighted finite spaces

If a symmetric operator has a geometric bound in any auxiliary norm, the
same rate bounds its quadratic form. Only real finite sums are used.
-/

open Finset Function
noncomputable section
namespace Rising.Rows

variable {X : Type*} [Fintype X]

def dot (μ f g : X → ℝ) := ∑ x, μ x * f x * g x

theorem dot_symm (μ f g : X → ℝ) : dot μ f g = dot μ g f :=
  sum_congr rfl fun x _ => by ring

theorem double_power (μ : X → ℝ) (hm : ∀ x, 0 < μ x) (L : (X → ℝ) → X → ℝ)
    (hs : ∀ f g, dot μ f (L g) = dot μ (L f) g)
    (f : X → ℝ) {a : ℝ} (ha : 0 ≤ a) (hl : a * dot μ f f ≤ dot μ f (L f)) (k : ℕ) :
    a^(2^k) * dot μ f f ≤ dot μ f ((L^[2^k]) f) := by
  have hsym (n : ℕ) (f g : X → ℝ) : dot μ f (L^[n] g) = dot μ (L^[n] f) g := by
    induction n generalizing f with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply',hs,ih,iterate_succ_apply]
  induction k with
  | zero => simpa using hl
  | succ k ih =>
    rw [show (2:ℕ)^(k+1)=2^k+2^k by rw [pow_succ,mul_two],
      pow_add, iterate_add_apply, hsym]
    let v := L^[2^k] f
    let t := a^(2^k)
    have hsq : 0 ≤ dot μ v v - 2*t*dot μ f v + t^2*dot μ f f := by
      unfold dot
      rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
      refine sum_nonneg fun i _ => ?_
      linarith only [mul_nonneg (hm i).le (sq_nonneg (v i - t * f i))]
    have hle : t * dot μ f f ≤ dot μ f v := ih
    change t * t * dot μ f f ≤ dot μ v v
    linarith only [hsq,mul_le_mul_of_nonneg_left hle (pow_nonneg ha (2^k))]

theorem power_bound (μ : X → ℝ) (hm : ∀ x, 0 < μ x) (L : (X → ℝ) → X → ℝ)
    (hs : ∀ f g, dot μ f (L g) = dot μ (L f) g)
    (f : X → ℝ) {D : ℝ} (hD : 0 < D)
    (hg : ∃ C : ℝ, ∀ n : ℕ, dot μ f (L^[n+1] f) ≤ C * D^n) :
    dot μ f (L f) ≤ D * dot μ f f := by
  by_contra! hbad
  have hv : 0 < dot μ f f := by
    have hz : ∀ i ∈ (univ : Finset X), 0 ≤ μ i * f i * f i := by
      intro i _
      rw [mul_assoc, ← sq]
      exact mul_nonneg (hm _).le (sq_nonneg _)
    rcases (sum_nonneg hz).eq_or_lt with h|h
    · have he : f = 0 := by
        ext i
        have hf := (sum_eq_zero_iff_of_nonneg hz).mp h.symm i (mem_univ _)
        simp only [mul_eq_zero,(hm i).ne',false_or,or_self] at hf
        exact hf
      rw [he] at hbad
      simp [dot] at hbad
    · exact h
  let a := dot μ f (L f) / dot μ f f
  have hlt : D < a := (lt_div_iff₀ hv).mpr hbad
  have h₁ : 1 < a/D := (one_lt_div hD).mpr hlt
  have ha : a * dot μ f f ≤ dot μ f (L f) := (div_mul_cancel₀ _ hv.ne').le
  obtain ⟨C,hC⟩ := hg
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (C/(D*dot μ f f)) h₁
  have hk' : C/(D*dot μ f f) < (a/D)^(2^k) :=
    hk.trans_le (pow_le_pow_right₀ h₁.le (Nat.lt_two_pow_self (n := k)).le)
  rw [div_pow,div_lt_div_iff₀ (mul_pos hD hv) (pow_pos hD _)] at hk'
  have he : (2:ℕ)^k-1+1 = 2^k := Nat.sub_add_cancel (by exact Nat.one_le_pow _ _ (by decide))
  have hc := hC (2^k-1)
  rw [he] at hc
  have hg' := mul_le_mul_of_nonneg_right
    ((double_power μ hm L hs f (hD.trans hlt).le ha k).trans hc) hD.le
  rw [mul_assoc C,← pow_succ,he] at hg'
  linarith only [hg',hk']

end Rising.Rows
end
