import Proofs.BitListOps
import Mathlib.Data.Rat.Floor

/-!
Integers and rationals. Rationals use `Bit.rat`: a sign bit, the numerator and the
denominator of the reduced fraction. Every operation normalizes with Euclid's algorithm.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
namespace Forest.BitLib
open Bit Function

variable {α β γ σ : Type*} [Code α] [Code β] [Code γ] [Code σ]

instance : Code ℤ := ⟨fun z => decide (z < 0) :: nat z.natAbs⟩
instance : Code ℚ := ⟨rat⟩

theorem enc_rat (x : ℚ) : enc x = rat x := rfl

/-- An integer from its sign and its absolute value. -/
def signed (s : Bool) (n : ℕ) : ℤ := bif s then -(n : ℤ) else n

theorem signed_self (z : ℤ) : signed (decide (z < 0)) z.natAbs = z := by
  by_cases h : z < 0
  · simp only [signed, h, decide_true, cond_true]; omega
  · simp only [signed, h, decide_false, cond_false]; omega

theorem signed_lt (s : Bool) (n : ℕ) : signed s n < 0 ↔ s = true ∧ n ≠ 0 := by
  cases s
  · simp only [signed, cond_false]; simp
  · simp only [signed, cond_true]; simp; omega

namespace PT

@[fun_prop] theorem natAbs {z : α → ℤ} (h : PT z) : PT (fun a => (z a).natAbs) :=
  of_enc h.word.wtail fun a => rfl

@[fun_prop] theorem int_isNeg {z : α → ℤ} (h : PT z) : PT (fun a => decide (z a < 0)) :=
  h.word.whd.congr fun a => rfl

@[fun_prop] theorem signed {s : α → Bool} {n : α → ℕ} (hs : PT s) (hn : PT n) :
    PT (fun a => signed (s a) (n a)) := by
  have h : PT (fun a => (BitLib.word (n a)).cons (s a && !decide (n a = 0))) := by fun_prop
  refine of_enc h fun a => ?_
  generalize s a = s
  generalize n a = n
  have h1 : (BitLib.signed s n).natAbs = n := by cases s <;> simp [BitLib.signed]
  have h2 : decide (BitLib.signed s n < 0) = (s && !decide (n = 0)) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, signed_lt]; simp
  change _ = decide (BitLib.signed s n < 0) :: nat (BitLib.signed s n).natAbs
  rw [h1, h2]; rfl

variable {y z : α → ℤ}

@[fun_prop] theorem natCast_int {n : α → ℕ} (h : PT n) : PT (fun a => (n a : ℤ)) :=
  signed (const false) h

@[fun_prop] theorem toNat (h : PT z) : PT (fun a => (z a).toNat) := by
  have h1 : PT (fun a => bif decide (z a < 0) then 0 else (z a).natAbs) := by fun_prop
  refine h1.congr fun a => ?_
  by_cases h : z a < 0 <;> simp [h] <;> omega

@[fun_prop] theorem int_neg (h : PT z) : PT (fun a => - z a) := by
  have h1 : PT (fun a => BitLib.signed (!decide (z a < 0)) (z a).natAbs) := by fun_prop
  refine h1.congr fun a => ?_
  by_cases h : z a < 0 <;> simp [h, BitLib.signed] <;> omega

theorem natSub_int {m n : α → ℕ} (hm : PT m) (hn : PT n) :
    PT (fun a => (m a : ℤ) - (n a : ℤ)) := by
  have h1 : PT (fun a => BitLib.signed (decide (m a < n a)) ((m a - n a) + (n a - m a))) := by
    fun_prop
  refine h1.congr fun a => ?_
  by_cases h : m a < n a <;> simp [h, BitLib.signed] <;> omega

@[fun_prop] theorem int_add (hy : PT y) (hz : PT z) : PT (fun a => y a + z a) :=
  (natSub_int (hy.toNat.add hz.toNat) (hy.int_neg.toNat.add hz.int_neg.toNat)).congr fun a => by
    push_cast; omega

@[fun_prop] theorem int_sub (hy : PT y) (hz : PT z) : PT (fun a => y a - z a) :=
  (hy.int_add hz.int_neg).congr fun a => by omega

@[fun_prop] theorem int_mul (hy : PT y) (hz : PT z) : PT (fun a => y a * z a) := by
  have h1 : PT (fun a => BitLib.signed (Bool.xor (decide (y a < 0)) (decide (z a < 0)))
      ((y a).natAbs * (z a).natAbs)) := by fun_prop
  refine h1.congr fun a => ?_
  generalize y a = y
  generalize z a = z
  by_cases h : y < 0 <;> by_cases h' : z < 0 <;> simp [h, h', BitLib.signed]
  · rw [abs_of_neg h, abs_of_neg h']; ring
  · rw [abs_of_neg h, abs_of_nonneg (by omega : 0 ≤ z)]; ring
  · rw [abs_of_neg h', abs_of_nonneg (by omega : 0 ≤ y)]; ring
  · rw [abs_of_nonneg (by omega : 0 ≤ z), abs_of_nonneg (by omega : 0 ≤ y)]

@[fun_prop] theorem int_dec_le (hy : PT y) (hz : PT z) : PT (fun a => decide (y a ≤ z a)) :=
  ((hz.int_sub hy).int_isNeg.not).congr fun a => by
    rw [← decide_not]; exact decide_eq_decide.2 (by omega)

@[fun_prop] theorem int_dec_lt (hy : PT y) (hz : PT z) : PT (fun a => decide (y a < z a)) :=
  ((hy.int_sub hz).int_isNeg).congr fun a => decide_eq_decide.2 (by omega)

@[fun_prop] theorem int_dec_eq (hy : PT y) (hz : PT z) : PT (fun a => decide (y a = z a)) :=
  ((hy.int_dec_le hz).and (hz.int_dec_le hy)).congr fun a => by
    rw [← Bool.decide_and]; exact decide_eq_decide.2 (by omega)

/-! Rationals. -/

variable {u v : α → ℚ}

theorem rat_parts (h : PT u) : PT (fun a => (BitLib.digits (u a).num.natAbs, (u a).den)) :=
  of_enc h.word.wtail fun a => rfl

@[fun_prop] theorem num (h : PT u) : PT (fun a => (u a).num) := by
  have h1 : PT (fun a => decide ((u a).num < 0)) := h.word.whd.congr fun a => rfl
  have h2 := (rat_parts h).fst.val
  refine (h1.signed h2).congr fun a => ?_
  rw [val_digits, signed_self]

@[fun_prop] theorem den (h : PT u) : PT (fun a => (u a).den) := (rat_parts h).snd

/-- The reduced fraction of an integer and a natural number. -/
@[fun_prop] theorem mkRat {d : α → ℕ} (hz : PT z) (hd : PT d) :
    PT (fun a => mkRat (z a) (d a)) := by
  have h1 : PT (fun a => if d a = 0 then (0 : ℚ) else _root_.mkRat (z a) (d a)) := by
    have h2 : PT (fun a => if d a = 0 then BitLib.word (0 : ℚ) else
        (BitLib.word (BitLib.digits ((z a).natAbs / Nat.gcd (d a) (z a).natAbs),
          d a / Nat.gcd (d a) (z a).natAbs)).cons (decide (z a < 0))) := by fun_prop
    refine of_enc h2 fun a => ?_
    split
    · rfl
    · rename_i h0
      generalize z a = z at *
      generalize d a = d at *
      have hg : 0 < Nat.gcd d z.natAbs := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero h0)
      have hdvd : ((Nat.gcd d z.natAbs : ℕ) : ℤ) ∣ z :=
        Int.natCast_dvd.2 (Nat.gcd_dvd_right _ _)
      have e1 : (_root_.mkRat z d).num = z / (Nat.gcd d z.natAbs : ℕ) := by
        rw [Rat.num_mkRat, if_neg h0]
      have e2 : (_root_.mkRat z d).den = d / Nat.gcd d z.natAbs := by
        rw [Rat.den_mkRat, if_neg h0]
      have e3 : decide ((_root_.mkRat z d).num < 0) = decide (z < 0) := by
        rw [e1]; refine decide_eq_decide.2 ?_
        obtain ⟨k, hk⟩ := hdvd
        have hg' : ((Nat.gcd d z.natAbs : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
        have hg'' : (0 : ℤ) < (Nat.gcd d z.natAbs : ℕ) := by exact_mod_cast hg
        generalize ((Nat.gcd d z.natAbs : ℕ) : ℤ) = g at *
        rw [hk, Int.mul_ediv_cancel_left _ hg']
        exact ⟨fun h => mul_neg_of_pos_of_neg hg'' h, fun h => (pos_iff_neg_of_mul_neg h).1 hg''⟩
      have e4 : (_root_.mkRat z d).num.natAbs = z.natAbs / Nat.gcd d z.natAbs := by
        rw [e1, Int.natAbs_ediv_of_dvd hdvd, Int.natAbs_natCast]
      change _ = decide ((_root_.mkRat z d).num < 0) ::
        (nat (_root_.mkRat z d).num.natAbs ++ nat (_root_.mkRat z d).den)
      rw [e2, e3, e4]; rfl
  refine h1.congr fun a => ?_
  split
  · rename_i h; rw [h]; rfl
  · rfl

@[fun_prop] theorem rat_add (hu : PT u) (hv : PT v) : PT (fun a => u a + v a) := by
  have h : PT (fun a => _root_.mkRat ((u a).num * (v a).den + (v a).num * (u a).den)
    ((u a).den * (v a).den)) := by fun_prop
  exact h.congr fun a => (Rat.add_def' _ _).symm

@[fun_prop] theorem rat_mul (hu : PT u) (hv : PT v) : PT (fun a => u a * v a) := by
  have h : PT (fun a => _root_.mkRat ((u a).num * (v a).num) ((u a).den * (v a).den)) := by
    fun_prop
  exact h.congr fun a => (Rat.mul_def' _ _).symm

@[fun_prop] theorem rat_neg (hu : PT u) : PT (fun a => - u a) := by
  have h : PT (fun a => _root_.mkRat (- (u a).num) (u a).den) := by fun_prop
  exact h.congr fun a => by rw [← Rat.neg_mkRat, Rat.mkRat_self]

@[fun_prop] theorem rat_sub (hu : PT u) (hv : PT v) : PT (fun a => u a - v a) :=
  (hu.rat_add hv.rat_neg).congr fun a => (sub_eq_add_neg _ _).symm

@[fun_prop] theorem rat_inv (hu : PT u) : PT (fun a => (u a)⁻¹) := by
  have h : PT (fun a => _root_.mkRat (BitLib.signed (decide ((u a).num < 0)) (u a).den)
    (u a).num.natAbs) := by fun_prop
  refine h.congr fun a => ?_
  generalize u a = u
  rw [Rat.mkRat_eq_div]
  conv_rhs => rw [← Rat.num_div_den u, inv_div]
  by_cases h : u.num < 0
  · have e : ((u.num.natAbs : ℕ) : ℚ) = -(u.num : ℚ) := by
      have : ((u.num.natAbs : ℕ) : ℤ) = - u.num := by omega
      rw [← Int.cast_natCast, this]; push_cast; rfl
    simp only [h, decide_true, BitLib.signed, cond_true, e]
    push_cast
    rw [neg_div_neg_eq]
  · have e : ((u.num.natAbs : ℕ) : ℚ) = (u.num : ℚ) := by
      have : ((u.num.natAbs : ℕ) : ℤ) = u.num := by omega
      rw [← Int.cast_natCast, this]
    simp only [h, decide_false, BitLib.signed, cond_false, e]
    push_cast; rfl

@[fun_prop] theorem rat_div (hu : PT u) (hv : PT v) : PT (fun a => u a / v a) :=
  (hu.rat_mul hv.rat_inv).congr fun a => (div_eq_mul_inv _ _).symm

@[fun_prop] theorem intCast_rat (hz : PT z) : PT (fun a => (z a : ℚ)) :=
  (hz.mkRat (const 1)).congr fun a => by rw [Rat.mkRat_eq_div]; simp

@[fun_prop] theorem natCast_rat {n : α → ℕ} (h : PT n) : PT (fun a => (n a : ℚ)) :=
  h.natCast_int.intCast_rat.congr fun a => by simp

@[fun_prop] theorem rat_dec_le (hu : PT u) (hv : PT v) : PT (fun a => decide (u a ≤ v a)) := by
  have h : PT (fun a => decide ((u a).num * (v a).den ≤ (v a).num * (u a).den)) := by fun_prop
  exact h.congr fun a => decide_eq_decide.2 (Rat.le_iff _ _).symm

@[fun_prop] theorem rat_dec_lt (hu : PT u) (hv : PT v) : PT (fun a => decide (u a < v a)) := by
  have h : PT (fun a => decide ((u a).num * (v a).den < (v a).num * (u a).den)) := by fun_prop
  exact h.congr fun a => decide_eq_decide.2 (Rat.lt_iff _ _).symm

@[fun_prop] theorem rat_dec_eq (hu : PT u) (hv : PT v) : PT (fun a => decide (u a = v a)) :=
  ((hu.rat_dec_le hv).and (hv.rat_dec_le hu)).congr fun a => by
    rw [← Bool.decide_and]; exact decide_eq_decide.2 le_antisymm_iff.symm

/-- The natural ceiling, for instance of `1 / ε`. -/
@[fun_prop] theorem natCeil (hu : PT u) : PT (fun a => ⌈u a⌉₊) := by
  have h : PT (fun a => ((u a).num.toNat + ((u a).den - 1)) / (u a).den) := by fun_prop
  refine h.congr fun a => ?_
  generalize u a = u
  have hd := u.den_pos
  refine eq_of_forall_ge_iff fun c => ?_
  rw [Nat.ceil_le, Rat.le_iff]
  have e1 : (u.num.toNat + (u.den - 1)) / u.den ≤ c ↔
      u.num.toNat + (u.den - 1) < (c + 1) * u.den := by
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hd]
  rw [e1, add_mul, one_mul]
  have e2 : ((c : ℚ).num * (u.den : ℤ)) = ((c * u.den : ℕ) : ℤ) := by simp
  rw [e2]
  simp only [Rat.den_natCast, Nat.cast_one, mul_one]
  generalize c * u.den = k
  omega

end PT
end Forest.BitLib
