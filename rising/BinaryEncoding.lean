import Mathlib

/-!
# A single forbidden pair between two binary palettes

Identity edges transmit a bit or its complement. The two occurrence
vertices of a variable are synchronized by two forbidden pairs. Summing
the independent leaves gives the hard-core partition function.
-/

open Finset
namespace Rising.Binary

def wire : ℕ → Bool → Bool
  | 0, a => a
  | n+1, a => !(wire n a)

theorem parity (n : ℕ) (a : Bool) : wire (2*n) a = a ∧ wire (2*n+1) a = !a := by
  induction n with
  | zero => simp [wire]
  | succ n ih => simp [Nat.mul_succ,wire,ih.1]

theorem mate {R : Type*} [CommMonoid R] (h : Bool → R) (a : Bool) :
    h a * h (!a) = h false * h true := by cases a <;> simp [mul_comm]

def allowed (a b : Bool) : Prop := ¬(a = true ∧ b = true)

theorem sync (a b : Bool) : allowed a (!b) ∧ allowed (!a) b ↔ a = b := by
  cases a <;> cases b <;> simp [allowed]

def branch (a : Bool) : ℕ := if a then 2 else 1

theorem choices (a : Bool) : (∑ b : Bool, if (!a && b) then 0 else 1) = branch a := by
  cases a <;> simp [branch]

variable {V E : Type*} [Fintype V]

def selected (x : V → Bool) := (univ.filter fun i => x i = true).card

theorem repeat_branches (x : V → Bool) (t : ℕ) :
    ∏ i, (branch (x i))^t = (2^t)^(selected x) := by
  unfold selected
  rw [← prod_const,prod_filter]
  refine prod_congr rfl fun i _ => ?_
  cases hi : x i <;> simp [branch]

def independent (a b : E → V) (x : V → Bool) := ∀ e, allowed (x (a e)) (x (b e))

def consistent (a b : E → V) (x y : V → Bool) : Prop :=
  (∀ i, allowed (x i) (!(y i)) ∧ allowed (!(x i)) (y i)) ∧
  (∀ e, allowed (x (a e)) (y (b e)))

omit [Fintype V] in
theorem consistent_iff (a b : E → V) (x y : V → Bool) :
    consistent a b x y ↔ x = y ∧ independent a b x := by
  simp only [consistent,sync,← funext_iff]
  constructor
  · rintro ⟨rfl,h⟩; exact ⟨rfl,h⟩
  · rintro ⟨rfl,h⟩; exact ⟨rfl,h⟩

open scoped Classical in
theorem clauses (a b : E → V) (t : ℕ) :
    (∑ x : V → Bool, ∑ y : V → Bool,
      if consistent a b x y then ∏ i, (branch (x i))^t else 0) =
    ∑ x : V → Bool, if independent a b x then (2^t)^(selected x) else 0 := by
  classical
  refine sum_congr rfl fun x _ => ?_
  simp only [consistent_iff,repeat_branches]
  by_cases hi : independent a b x <;> simp [hi]

end Rising.Binary

