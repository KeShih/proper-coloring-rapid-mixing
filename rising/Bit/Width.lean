import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.GCongr

/-! Exact binary numerators and denominators. Bounds allow one extra sign
bit and use inclusive powers of two. They also cover the *unreduced*
cross-products before taking a gcd. -/
namespace Bit
open Finset
def Fits (k : ℕ) (x : ℚ) : Prop :=
  x.num.natAbs ≤ 2^k ∧ x.den ≤ 2^k

def height (x : ℚ) : ℕ := Nat.clog 2 (max x.num.natAbs x.den)

namespace Fits
variable {a b k l n : ℕ} {x y : ℚ}

theorem input (x : ℚ) : Fits (height x) x := by
  apply max_le_iff.mp
  exact Nat.le_pow_clog (by decide) _

theorem mono (h : Fits k x) (hk : k ≤ l) : Fits l x :=
  have he : 2^k ≤ (2:ℕ)^l := Nat.pow_le_pow_right (by decide) hk
  ⟨h.1.trans he,h.2.trans he⟩

theorem nat (n : ℕ) : Fits n (n:ℚ) := by
  simp only [Fits,Rat.num_natCast,Int.natAbs_natCast,Rat.den_natCast]
  exact ⟨Nat.lt_two_pow_self.le,Nat.one_le_two_pow⟩

theorem binary (n : ℕ) : Fits (Nat.clog 2 n) (n:ℚ) := by
  simp only [Fits,Rat.num_natCast,Int.natAbs_natCast,Rat.den_natCast]
  exact ⟨Nat.le_pow_clog (by decide) _,Nat.one_le_two_pow⟩

theorem zero : Fits 0 0 := by simp [Fits]
theorem one : Fits 0 1 := by simp [Fits]

theorem neg (h : Fits k x) : Fits k (-x) := by
  simpa only [Fits,Rat.num_neg_eq_neg_num,Rat.den_neg_eq_den,Int.natAbs_neg] using h

theorem inv (h : Fits k x) : Fits k x⁻¹ := by
  unfold Fits
  rw [Rat.num_inv,Rat.den_inv,Int.natAbs_mul,Int.natAbs_natCast]
  constructor
  · have he : x.num.sign.natAbs ≤ 1 := by
      rcases lt_trichotomy x.num 0 with he|he|he
      · simp [Int.sign_eq_neg_one_of_neg he]
      · simp [he]
      · simp [Int.sign_eq_one_of_pos he]
    exact (Nat.mul_le_mul_right _ he).trans (by rw [one_mul]; exact h.2)
  · split
    · exact Nat.one_le_two_pow
    · exact h.1

theorem add_raw (h : Fits k x) (g : Fits l y) :
    (x.num * (y.den:ℤ) + y.num * (x.den:ℤ)).natAbs ≤ 2^(k+l+1) := by
  apply (Int.natAbs_add_le ..).trans
  rw [Int.natAbs_mul, Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,
    pow_succ, pow_add, mul_two, Nat.mul_comm y.num.natAbs]
  exact Nat.add_le_add (Nat.mul_le_mul h.1 g.2) (Nat.mul_le_mul h.2 g.1)

theorem add (h : Fits k x) (g : Fits l y) : Fits (k+l+1) (x+y) := by
  unfold Fits
  rw [Rat.num_add,Rat.den_add]
  exact ⟨(Int.natAbs_ediv_le_natAbs ..).trans (add_raw h g),
    (Nat.div_le_self ..).trans ((Nat.mul_le_mul h.2 g.2).trans
      (by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)))⟩

theorem sub (h : Fits k x) (g : Fits l y) : Fits (k+l+1) (x-y) := by
  rw [sub_eq_add_neg]
  exact h.add g.neg

theorem mul (h : Fits k x) (g : Fits l y) : Fits (k+l) (x*y) := by
  unfold Fits
  rw [Rat.num_mul,Rat.den_mul,pow_add]
  exact ⟨(Int.natAbs_ediv_le_natAbs ..).trans (by rw [Int.natAbs_mul]; exact Nat.mul_le_mul h.1 g.1),
    (Nat.div_le_self ..).trans (Nat.mul_le_mul h.2 g.2)⟩

theorem div (h : Fits k x) (g : Fits l y) : Fits (k+l) (x/y) := by
  rw [div_eq_mul_inv]
  exact h.mul g.inv

theorem pow (h : Fits k x) (n : ℕ) : Fits (n*k) (x^n) := by
  induction n with
  | zero => simpa using one
  | succ n ih => rw [pow_succ,Nat.succ_mul]; exact ih.mul h

theorem prod {ι : Type*} (s : Finset ι) (f : ι → ℚ) (h : ∀ i ∈ s, Fits k (f i)) :
    Fits (s.card * k) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi,prod_insert hi,Nat.succ_mul,Nat.add_comm]
    exact (h _ (mem_insert_self _ _)).mul (ih fun j hj => h _ (mem_insert_of_mem hj))

theorem sum {ι : Type*} (s : Finset ι) (f : ι → ℚ) (h : ∀ i ∈ s, Fits k (f i)) :
    Fits (s.card * (k+1)) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi,sum_insert hi,Nat.succ_mul]
    exact ((h _ (mem_insert_self _ _)).add (ih fun j hj => h _ (mem_insert_of_mem hj))).mono
      (by omega)

end Fits
end Bit
