import Proofs.BitIter
import Mathlib.Data.Nat.Size

/-!
Binary natural numbers, encoded by `Bit.nat`. Digits, successor, addition, truncated
subtraction and comparison.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Forest.BitLib
open Bit Function

variable {α β γ σ : Type*} [Code α] [Code β] [Code γ] [Code σ]

instance : Code ℕ := ⟨nat⟩

theorem enc_nat (n : ℕ) : enc n = nat n := rfl

/-- The binary digits as a raw word, least significant digit first. -/
def digits (n : ℕ) : Word := n.bits
/-- The value of a raw word, with leading zeros allowed. -/
def Word.val (w : Word) : ℕ := List.foldr Nat.bit 0 w

@[simp] theorem len_digits (n : ℕ) : (digits n).len = n.size := Nat.size_eq_bits_len n

theorem size_nat (n : ℕ) : size n = 2 * n.size + 1 := by
  rw [size, enc_nat, nat, length_frame, Nat.size_eq_bits_len]

namespace Word
@[simp] theorem val_nil : val nil = 0 := rfl
@[simp] theorem val_cons (b : Bool) (w : Word) : (cons b w).val = Nat.bit b w.val := rfl

/-- Put a digit in front of a number without creating a leading zero. -/
def norm (b : Bool) (w : Word) : Word := bif w.isNil && !b then nil else w.cons b

theorem val_append (v w : Word) : (v.append w).val = v.val + 2 ^ v.len * w.val := by
  induction v using Word.ind with
  | nil => simp
  | cons b v ih =>
    rw [cons_append, val_cons, val_cons, ih, len_cons, Nat.bit_val, Nat.bit_val, pow_succ]
    ring

theorem val_lt (w : Word) : w.val < 2 ^ w.len := by
  induction w using Word.ind with
  | nil => simp
  | cons b w ih =>
    rw [val_cons, len_cons, Nat.bit_val, pow_succ]
    have := Bool.toNat_le b
    omega

theorem val_reverse_cons (b : Bool) (w : Word) :
    (w.cons b).reverse.val = w.reverse.val + 2 ^ w.len * b.toNat := by
  have e : (w.cons b).reverse = w.reverse.append (cons b nil) := List.reverse_cons
  rw [e, val_append, val_cons, len_reverse]
  simp [Nat.bit_val]
end Word

theorem digits_bit (b : Bool) (n : ℕ) : digits (Nat.bit b n) = Word.norm b (digits n) := by
  by_cases h : n = 0 → b = true
  · rw [digits, Nat.bits_append_bit n b h]
    have : ((digits n).isNil && !b) = false := by
      rw [Word.isNil_iff, len_digits]
      by_cases hn : n = 0
      · simp [h hn]
      · simp [Nat.size_eq_zero, hn]
    rw [Word.norm, this]; rfl
  · push Not at h
    obtain ⟨rfl, hb⟩ := h
    obtain rfl : b = false := by simpa using hb
    simp [digits, Word.norm, Word.isNil, Nat.bit]; rfl

@[simp] theorem val_digits (n : ℕ) : (digits n).val = n := by
  induction n using Nat.binaryRec' with
  | zero => simp [digits, Word.val]
  | bit b n h ih =>
    rw [digits, Nat.bits_append_bit n b h]
    exact congrArg (Nat.bit b) ih

theorem digits_val (w : Word) : digits w.val = List.foldr Word.norm Word.nil w := by
  induction w using Word.ind with
  | nil => simp [digits]; rfl
  | cons b w ih => rw [Word.val_cons, digits_bit, ih]; rfl

theorem digits_half (n : ℕ) : digits (n / 2) = (digits n).tail := by
  rw [← Nat.div2_val]; exact Nat.div2_bits_eq_tail n

theorem hd_digits (n : ℕ) : (digits n).hd = decide (n % 2 = 1) := by
  have h := Nat.bodd_eq_bits_head n
  have e : (digits n).hd = n.bits.headI := by
    unfold digits; cases n.bits <;> rfl
  rw [e, ← h, Nat.mod_two_of_bodd]
  cases n.bodd <;> simp

namespace PT

theorem of_enc {f : α → β} {g : α → γ} (hg : PT g) (h : ∀ a, enc (g a) = enc (f a)) : PT f :=
  Calc.out hg fun i => h i.2

@[fun_prop] theorem digits {f : α → ℕ} (h : PT f) : PT (fun a => digits (f a)) := by
  have : PT (fun n : ℕ => (BitLib.digits n, ())) := recode fun n => by
    simp [enc_pair, enc_nat, nat, BitLib.digits, enc_word, Code.enc]
  exact (this.comp h).fst

@[fun_prop] theorem wnorm {t : α → Bool} {w : α → Word} (ht : PT t) (hw : PT w) :
    PT (fun a => Word.norm (t a) (w a)) := by
  unfold Word.norm; fun_prop

/-- Decimal value of a raw word. -/
@[fun_prop] theorem val {w : α → Word} (h : PT w) : PT (fun a => (w a).val) := by
  have h1 : PT (fun a => Word.foldl (fun s b => Word.norm b s) Word.nil (w a).reverse) := by
    refine wfoldl_growth (f := fun _ s b => Word.norm b s) h.wreverse (const _) (by fun_prop)
      ⟨⟨0, 0⟩, fun a s b => ?_⟩
    rw [size_word, size_word, Word.norm]
    cases s.isNil && !b <;> simp [Budget.atSize]
  refine of_enc (h1.prodMk (const ())) fun a => ?_
  have e : Word.foldl (fun s b => Word.norm b s) Word.nil (w a).reverse =
      BitLib.digits (w a).val := by
    rw [digits_val]; exact List.foldl_reverse
  rw [e]
  simp [enc_pair, enc_nat, nat, BitLib.digits, enc_word, Code.enc]

variable {x y : α → ℕ}

@[fun_prop] theorem half (h : PT x) : PT (fun a => x a / 2) :=
  (h.digits.wtail.val).congr fun a => by rw [← digits_half, val_digits]

@[fun_prop] theorem odd (h : PT x) : PT (fun a => decide (x a % 2 = 1)) :=
  h.digits.whd.congr fun a => hd_digits _

@[fun_prop] theorem bit {t : α → Bool} (ht : PT t) (h : PT x) :
    PT (fun a => Nat.bit (t a) (x a)) :=
  (wcons ht h.digits).val.congr fun a => by simp

end PT

/-! Addition with carry and subtraction with borrow. -/

def addStep (p : ℕ × ℕ × Bool × Word) : ℕ × ℕ × Bool × Word :=
  let a := decide (p.1 % 2 = 1)
  let b := decide (p.2.1 % 2 = 1)
  let c := p.2.2.1
  (p.1 / 2, p.2.1 / 2, (a && b) || ((a && c) || (b && c)),
    p.2.2.2.cons (Bool.xor (Bool.xor a b) c))

def subStep (p : ℕ × ℕ × Bool × Word) : ℕ × ℕ × Bool × Word :=
  let a := decide (p.1 % 2 = 1)
  let b := decide (p.2.1 % 2 = 1)
  let c := p.2.2.1
  (p.1 / 2, p.2.1 / 2, (!a && b) || ((!a && c) || (b && c)),
    p.2.2.2.cons (Bool.xor (Bool.xor a b) c))

theorem addStep_inv (x y : ℕ) : ∀ k, let p := addStep^[k] (x, y, false, Word.nil)
    p.2.2.2.len = k ∧
      p.2.2.2.reverse.val + 2 ^ k * (p.1 + p.2.1 + p.2.2.1.toNat) = x + y := by
  intro k
  induction k with
  | zero => simp [show Word.nil.reverse = Word.nil from rfl]
  | succ k ih =>
    rw [iterate_succ_apply']
    revert ih
    generalize addStep^[k] (x, y, false, Word.nil) = p
    intro ih
    obtain ⟨u, v, c, w⟩ := p
    obtain ⟨h1, h2⟩ := ih
    simp only at h1 h2
    refine ⟨by simp [addStep, h1], ?_⟩
    simp only [addStep, Word.val_reverse_cons, h1]
    rw [← h2, pow_succ, add_assoc, mul_assoc, ← mul_add]
    congr 2
    rcases Nat.mod_two_eq_zero_or_one u with hu | hu <;>
      rcases Nat.mod_two_eq_zero_or_one v with hv | hv <;> cases c <;> simp [hu, hv] <;> omega

theorem subStep_inv (x y : ℕ) : ∀ k, let p := subStep^[k] (x, y, false, Word.nil)
    p.2.2.2.len = k ∧ p.1 = x / 2 ^ k ∧ p.2.1 = y / 2 ^ k ∧
      (p.2.2.2.reverse.val : ℤ) + 2 ^ k * (p.1 - p.2.1 - p.2.2.1.toNat) = x - y := by
  intro k
  induction k with
  | zero => simp [show Word.nil.reverse = Word.nil from rfl]
  | succ k ih =>
    rw [iterate_succ_apply']
    revert ih
    generalize subStep^[k] (x, y, false, Word.nil) = p
    intro ih
    obtain ⟨u, v, c, w⟩ := p
    obtain ⟨h1, h2, h3, h4⟩ := ih
    simp only at h1 h2 h3 h4
    refine ⟨by simp [subStep, h1], ?_, ?_, ?_⟩
    · simp only [subStep, h2, pow_succ, Nat.div_div_eq_div_mul]
    · simp only [subStep, h3, pow_succ, Nat.div_div_eq_div_mul]
    simp only [subStep, Word.val_reverse_cons, h1]
    push_cast
    rw [← h4, pow_succ, add_assoc, mul_assoc, ← mul_add]
    congr 2
    rcases Nat.mod_two_eq_zero_or_one u with hu | hu <;>
      rcases Nat.mod_two_eq_zero_or_one v with hv | hv <;> cases c <;> simp [hu, hv] <;> omega

/-- A counter that is long enough for two numbers. -/
def counter₂ (x y : ℕ) : Word := ((digits x).append (digits y)).cons true

@[simp] theorem len_counter₂ (x y : ℕ) : (counter₂ x y).len = x.size + y.size + 1 := by
  simp [counter₂]

theorem addStep_val (x y : ℕ) :
    (addStep^[(counter₂ x y).len] (x, y, false, Word.nil)).2.2.2.reverse.val = x + y := by
  obtain ⟨h1, h2⟩ := addStep_inv x y (counter₂ x y).len
  rw [len_counter₂] at h1 h2 ⊢
  have hx := Nat.lt_size_self x
  have hy := Nat.lt_size_self y
  have h3 : x + y < 2 ^ (x.size + y.size + 1) := by
    have e1 := Nat.pow_le_pow_right (show 0 < 2 by omega) (show x.size ≤ x.size + y.size by omega)
    have e2 := Nat.pow_le_pow_right (show 0 < 2 by omega) (show y.size ≤ x.size + y.size by omega)
    rw [pow_succ]; omega
  rcases Nat.eq_zero_or_pos ((addStep^[x.size + y.size + 1] (x, y, false, Word.nil)).1 +
    (addStep^[x.size + y.size + 1] (x, y, false, Word.nil)).2.1 +
    (addStep^[x.size + y.size + 1] (x, y, false, Word.nil)).2.2.1.toNat) with h | h
  · rw [h] at h2; simpa using h2
  · have := Nat.le_mul_of_pos_right (2 ^ (x.size + y.size + 1)) h
    omega

theorem subStep_val (x y : ℕ) :
    let p := subStep^[(counter₂ x y).len] (x, y, false, Word.nil)
    p.2.2.1 = decide (x < y) ∧ (bif p.2.2.1 then 0 else p.2.2.2.reverse.val) = x - y := by
  obtain ⟨h1, h2, h3, h4⟩ := subStep_inv x y (counter₂ x y).len
  intro p
  change p.2.2.2.len = _ at h1
  change p.1 = _ at h2
  change p.2.1 = _ at h3
  change ((p.2.2.2.reverse.val : ℕ) : ℤ) + _ * ((p.1 : ℕ) - (p.2.1 : ℕ) - (p.2.2.1.toNat : ℕ)) = _
    at h4
  have hx := Nat.lt_size_self x
  have hy := Nat.lt_size_self y
  have hv := Word.val_lt p.2.2.2.reverse
  rw [Word.len_reverse, h1] at hv
  rw [len_counter₂] at h2 h3 h4 hv
  have e1 := Nat.pow_le_pow_right (show 0 < 2 by omega)
    (show x.size ≤ x.size + y.size + 1 by omega)
  have e2 := Nat.pow_le_pow_right (show 0 < 2 by omega)
    (show y.size ≤ x.size + y.size + 1 by omega)
  rw [Nat.div_eq_of_lt (by omega)] at h2 h3
  rw [h2, h3] at h4
  have hv' : ((p.2.2.2.reverse.val : ℕ) : ℤ) < 2 ^ (x.size + y.size + 1) := by exact_mod_cast hv
  cases hc : p.2.2.1 with
  | false =>
    rw [hc] at h4
    simp only [Bool.toNat_false, Nat.cast_zero, sub_zero, mul_zero, add_zero] at h4
    refine ⟨?_, ?_⟩
    · symm; rw [decide_eq_false_iff_not]; omega
    · simp only [cond_false]; omega
  | true =>
    rw [hc] at h4
    simp only [Bool.toNat_true, Nat.cast_zero, Nat.cast_one, sub_zero, zero_sub, mul_neg,
      mul_one] at h4
    refine ⟨?_, ?_⟩
    · symm; rw [decide_eq_true_iff]; omega
    · simp only [cond_true]; omega

theorem size_half (n : ℕ) : size (n / 2) ≤ size n := by
  rw [size_nat, size_nat]
  have := Nat.size_le_size (Nat.div_le_self n 2)
  omega

namespace PT
variable {x y : α → ℕ}

@[fun_prop] theorem counter₂ (hx : PT x) (hy : PT y) : PT (fun a => counter₂ (x a) (y a)) := by
  unfold BitLib.counter₂; fun_prop

theorem addStep : PT addStep := by unfold BitLib.addStep; fun_prop
theorem subStep : PT subStep := by unfold BitLib.subStep; fun_prop

@[fun_prop] theorem add (hx : PT x) (hy : PT y) : PT (fun a => x a + y a) := by
  have h : PT (fun a => BitLib.addStep^[(BitLib.counter₂ (x a) (y a)).len]
      (x a, y a, false, Word.nil)) := by
    refine iterate_growth (f := fun _ => BitLib.addStep) (hx.counter₂ hy) (by fun_prop)
      (addStep.comp snd') ⟨⟨0, 1⟩, fun a s => ?_⟩
    have h1 := size_half s.1
    have h2 := size_half s.2.1
    simp only [size_prod s, size_prod s.2, size_prod s.2.2, BitLib.addStep, size_pair, size_bool,
      size_word, Word.len_cons, Budget.atSize, pow_one]
    omega
  exact (h.snd.snd.snd.wreverse.val).congr fun a => addStep_val _ _
where
  snd' : PT (fun p : α × (ℕ × ℕ × Bool × Word) => p.2) := by fun_prop

theorem sub_aux (hx : PT x) (hy : PT y) :
    PT (fun a => BitLib.subStep^[(BitLib.counter₂ (x a) (y a)).len]
      (x a, y a, false, Word.nil)) := by
  refine iterate_growth (f := fun _ => BitLib.subStep) (hx.counter₂ hy) (by fun_prop)
    (subStep.comp (g := fun p : α × (ℕ × ℕ × Bool × Word) => p.2) (by fun_prop))
    ⟨⟨0, 1⟩, fun a s => ?_⟩
  have h1 := size_half s.1
  have h2 := size_half s.2.1
  simp only [size_prod s, size_prod s.2, size_prod s.2.2, BitLib.subStep, size_pair, size_bool,
    size_word, Word.len_cons, Budget.atSize, pow_one]
  omega

@[fun_prop] theorem sub (hx : PT x) (hy : PT y) : PT (fun a => x a - y a) := by
  have h := sub_aux hx hy
  exact (h.snd.snd.fst.cond (const 0) h.snd.snd.snd.wreverse.val).congr fun a =>
    (subStep_val _ _).2

@[fun_prop] theorem dec_lt (hx : PT x) (hy : PT y) : PT (fun a => decide (x a < y a)) :=
  (sub_aux hx hy).snd.snd.fst.congr fun a => (subStep_val _ _).1

@[fun_prop] theorem dec_le (hx : PT x) (hy : PT y) : PT (fun a => decide (x a ≤ y a)) :=
  (hy.dec_lt hx).not.congr fun a => by simp [← decide_not]

@[fun_prop] theorem dec_eq (hx : PT x) (hy : PT y) : PT (fun a => decide (x a = y a)) :=
  ((hx.dec_le hy).and (hy.dec_le hx)).congr fun a => by
    rw [← Bool.decide_and]; exact decide_eq_decide.2 (by omega)

@[fun_prop] theorem succ (hx : PT x) : PT (fun a => Nat.succ (x a)) := hx.add (const 1)

@[fun_prop] theorem min (hx : PT x) (hy : PT y) : PT (fun a => Min.min (x a) (y a)) :=
  ((hx.dec_le hy).cond hx hy).congr fun a => by
    by_cases h : x a ≤ y a <;> simp [h]; omega

@[fun_prop] theorem max (hx : PT x) (hy : PT y) : PT (fun a => Max.max (x a) (y a)) :=
  ((hx.dec_le hy).cond hy hx).congr fun a => by
    by_cases h : x a ≤ y a <;> simp [h]; omega

end PT
end Forest.BitLib
