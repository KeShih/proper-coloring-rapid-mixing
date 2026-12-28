import Proofs.BitNum

/-!
Multiplication, long division, powers with unary exponents, Euclid's algorithm, and
conversion between unary counters and binary numbers.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
namespace Forest.BitLib
open Bit Function

variable {α β γ σ : Type*} [Code α] [Code β] [Code γ] [Code σ]

/-! Bit lengths. -/

theorem natSize_mul (x y : ℕ) : (x * y).size ≤ x.size + y.size := by
  rw [Nat.size_le, pow_add]
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simp
  · exact Nat.mul_lt_mul_of_lt_of_le (Nat.lt_size_self x) (Nat.lt_size_self y).le
      (Nat.pow_pos (by omega))

theorem natSize_add (x y : ℕ) : (x + y).size ≤ max x.size y.size + 1 := by
  rw [Nat.size_le, pow_succ]
  have h1 := (Nat.lt_size_self x).trans_le
    (Nat.pow_le_pow_right (show 0 < 2 by omega) (le_max_left x.size y.size))
  have h2 := (Nat.lt_size_self y).trans_le
    (Nat.pow_le_pow_right (show 0 < 2 by omega) (le_max_right x.size y.size))
  omega

theorem natSize_bit (b : Bool) (x : ℕ) : (Nat.bit b x).size ≤ x.size + 1 := by
  rw [Nat.size_le, Nat.bit_val, pow_succ]
  have := Nat.lt_size_self x
  have := Bool.toNat_le b
  omega

theorem natSize_le_self (x : ℕ) : x.size ≤ x := by
  rw [Nat.size_le]; exact Nat.lt_two_pow_self

theorem size_nat_mono {x y : ℕ} (h : x ≤ y) : size x ≤ size y := by
  have := Nat.size_le_size h
  rw [size_nat, size_nat]; omega

omit [Code σ] in
theorem foldl_reverse (f : σ → Bool → σ) (s : σ) (w : Word) :
    Word.foldl f s w.reverse = List.foldr (fun b s => f s b) s w := List.foldl_reverse

/-! Specifications of the digit loops. -/

theorem mul_spec (x : ℕ) (w : Word) :
    List.foldr (fun b s => Nat.bit false s + (bif b then x else 0)) 0 w = x * w.val := by
  induction w using Word.ind with
  | nil => rfl
  | cons b w ih =>
    change Nat.bit false (List.foldr _ 0 w) + _ = _
    rw [ih, Word.val_cons, Nat.bit_val, Nat.bit_val]
    cases b <;> simp <;> ring

/-- One round of long division by `y`, on quotient and remainder. -/
def divStep (y : ℕ) (s : ℕ × ℕ) (b : Bool) : ℕ × ℕ :=
  if y ≠ 0 ∧ y ≤ Nat.bit b s.2 then (Nat.bit true s.1, Nat.bit b s.2 - y)
  else (Nat.bit false s.1, Nat.bit b s.2)

theorem div_spec (y : ℕ) (w : Word) :
    List.foldr (fun b s => divStep y s b) (0, 0) w = (w.val / y, w.val % y) := by
  induction w using Word.ind with
  | nil => change ((0 : ℕ), (0 : ℕ)) = _; simp
  | cons b w ih =>
    change divStep y (List.foldr _ (0, 0) w) b = _
    rw [ih, Word.val_cons]
    generalize w.val = m
    unfold divStep
    simp only [Nat.bit_val]
    have hb := Bool.toNat_le b
    rcases Nat.eq_zero_or_pos y with rfl | hy
    · simp
    · have h1 := Nat.div_add_mod m y
      have h2 := Nat.mod_lt m hy
      have key : ∀ q r, r + y * q = 2 * m + b.toNat → r < y →
          (q, r) = ((2 * m + b.toNat) / y, (2 * m + b.toNat) % y) := by
        intro q r h h'
        obtain ⟨h3, h4⟩ := (Nat.div_mod_unique hy).2 ⟨h, h'⟩
        rw [h3, h4]
      split
      · rename_i h
        refine key _ _ ?_ (by omega)
        simp only [Bool.toNat_true]
        rw [mul_add, mul_left_comm, mul_one]; omega
      · rename_i h
        refine key _ _ ?_ (by omega)
        simp only [Bool.toNat_false, add_zero]
        rw [mul_left_comm]; omega

/-- One round of Euclid's algorithm. -/
def gcdStep (p : ℕ × ℕ) : ℕ × ℕ := if p.1 = 0 then p else (p.2 % p.1, p.1)

theorem gcdStep_gcd (p : ℕ × ℕ) : Nat.gcd (gcdStep p).1 (gcdStep p).2 = Nat.gcd p.1 p.2 := by
  unfold gcdStep
  split
  · rfl
  · exact (Nat.gcd_rec p.1 p.2).symm

theorem gcdStep_zero (n k : ℕ) : gcdStep^[k] (0, n) = (0, n) :=
  iterate_fixed (by simp [gcdStep]) k

theorem gcdStep_done : ∀ (N m n : ℕ), m ≤ n → m * n < 2 ^ N → (gcdStep^[N] (m, n)).1 = 0 := by
  intro N
  induction N with
  | zero => intro m n h h'; simp only [pow_zero, iterate_zero, id] at h' ⊢; nlinarith
  | succ N ih =>
    intro m n h h'
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [gcdStep_zero]
    · rw [iterate_succ_apply]
      have e : gcdStep (m, n) = (n % m, m) := by simp [gcdStep, hm.ne']
      rw [e]
      have h1 := Nat.mod_lt n hm
      refine ih _ _ h1.le ?_
      have h2 := Nat.div_add_mod n m
      have h3 : 1 ≤ n / m := Nat.div_pos h hm
      have h4 : 2 * (n % m) ≤ n := by nlinarith
      rw [pow_succ] at h'
      nlinarith

theorem gcdStep_spec (x y : ℕ) : (gcdStep^[(counter₂ x y).len] (x, y)).2 = Nat.gcd x y := by
  have hg : ∀ k, Nat.gcd (gcdStep^[k] (x, y)).1 (gcdStep^[k] (x, y)).2 = Nat.gcd x y := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply', gcdStep_gcd, ih]
  have hxy : x * y < 2 ^ (x.size + y.size) := Nat.size_le.1 (natSize_mul x y)
  have h0 : (gcdStep^[x.size + y.size + 1] (x, y)).1 = 0 := by
    rcases le_total x y with h | h
    · exact gcdStep_done _ _ _ h (hxy.trans (Nat.pow_lt_pow_right (by omega) (by omega)))
    · rcases Nat.eq_zero_or_pos x with rfl | hx
      · rw [gcdStep_zero]
      · rw [iterate_succ_apply]
        have e : gcdStep (x, y) = (y % x, x) := by simp [gcdStep, hx.ne']
        rw [e]
        refine gcdStep_done _ _ _ (Nat.mod_lt _ hx).le (lt_of_le_of_lt ?_ hxy)
        rw [mul_comm]
        exact Nat.mul_le_mul_left _ (Nat.mod_le _ _)
  have := hg (x.size + y.size + 1)
  rw [h0, Nat.gcd_zero_left] at this
  rw [len_counter₂, this]

theorem gcdStep_le (x y k : ℕ) :
    (gcdStep^[k] (x, y)).1 ≤ max x y ∧ (gcdStep^[k] (x, y)).2 ≤ max x y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', gcdStep]
    split
    · exact ih
    · exact ⟨(Nat.mod_le _ _).trans ih.2, ih.1⟩

namespace PT
variable {x y : α → ℕ} {w : α → Word}

@[fun_prop] theorem mul (hx : PT x) (hy : PT y) : PT (fun a => x a * y a) := by
  have h : PT (fun a => Word.foldl (fun s b => Nat.bit false s + (bif b then x a else 0)) 0
      (BitLib.digits (y a)).reverse) := by
    refine wfoldl_growth (f := fun a s b => Nat.bit false s + (bif b then x a else 0))
      hy.digits.wreverse (const 0) (by fun_prop) ?_
    obtain ⟨B, hB⟩ := hx.size_le.add (.const 4)
    refine ⟨B, fun a s b => (?_ : _ ≤ size s + (size (x a) + 4)).trans
      (Nat.add_le_add_left (hB a) _)⟩
    have h1 := natSize_bit false s
    have h2 := natSize_add (Nat.bit false s) (bif b then x a else 0)
    have h3 : (bif b then x a else 0).size ≤ (x a).size := by cases b <;> simp
    rw [size_nat, size_nat, size_nat]
    omega
  exact h.congr fun a => by rw [foldl_reverse, mul_spec, val_digits]

theorem divStep : PT (fun p : ℕ × (ℕ × ℕ) × Bool => divStep p.1 p.2.1 p.2.2) := by
  unfold BitLib.divStep; fun_prop

theorem divMod (hx : PT x) (hy : PT y) : PT (fun a => (x a / y a, x a % y a)) := by
  have h : PT (fun a => Word.foldl (BitLib.divStep (y a)) (0, 0) (BitLib.digits (x a)).reverse) := by
    refine wfoldl_growth (f := fun a => BitLib.divStep (y a)) hx.digits.wreverse (const (0, 0))
      (divStep.comp (g := fun p : α × (ℕ × ℕ) × Bool => (y p.1, p.2.1, p.2.2)) (by fun_prop))
      ⟨⟨5, 0⟩, fun a s b => ?_⟩
    have h1 := natSize_bit true s.1
    have h2 := natSize_bit false s.1
    have h3 := natSize_bit b s.2
    have h4 := Nat.size_le_size (Nat.sub_le (Nat.bit b s.2) (y a))
    unfold BitLib.divStep
    simp only [Budget.atSize, pow_zero, mul_one]
    split <;> simp only [size_prod s, size_pair, size_nat] <;> omega
  exact h.congr fun a => by rw [foldl_reverse, div_spec, val_digits]

@[fun_prop] theorem div (hx : PT x) (hy : PT y) : PT (fun a => x a / y a) := (divMod hx hy).fst
@[fun_prop] theorem mod (hx : PT x) (hy : PT y) : PT (fun a => x a % y a) := (divMod hx hy).snd

@[fun_prop] theorem dec_dvd (hx : PT x) (hy : PT y) : PT (fun a => decide (x a ∣ y a)) :=
  ((hy.mod hx).dec_eq (const 0)).congr fun a =>
    decide_eq_decide.2 (Nat.dvd_iff_mod_eq_zero).symm

/-- Powers. The exponent is given in unary. -/
@[fun_prop] theorem pow_len (hx : PT x) (hw : PT w) : PT (fun a => x a ^ (w a).len) := by
  have h : PT (fun a => (fun s => s * x a)^[(w a).len] 1) := by
    refine iterate_growth (f := fun a s => s * x a) hw (const 1) (by fun_prop) ?_
    obtain ⟨B, hB⟩ := hx.size_le
    refine ⟨B, fun a s => (?_ : _ ≤ size s + size (x a)).trans (Nat.add_le_add_left (hB a) _)⟩
    have := natSize_mul s (x a)
    rw [size_nat, size_nat, size_nat]; omega
  refine h.congr fun a => ?_
  rw [mul_right_iterate]; simp

@[fun_prop] theorem gcd (hx : PT x) (hy : PT y) : PT (fun a => Nat.gcd (x a) (y a)) := by
  have hs : PT gcdStep := by unfold gcdStep; fun_prop
  obtain ⟨B, hB⟩ := ((PB.const 2).mul (hx.size_le.add hy.size_le)).add
    ((hx.size_le.add hy.size_le).add (.const 1))
  have h : PT (fun a => gcdStep^[(BitLib.counter₂ (x a) (y a)).len] (x a, y a)) := by
    refine iterate (f := fun _ => gcdStep) (hx.counter₂ hy) (by fun_prop)
      (hs.comp (g := fun p : α × ℕ × ℕ => p.2) (by fun_prop))
      ⟨B, fun a k _ => le_trans ?_ (hB a)⟩
    obtain ⟨h1, h2⟩ := gcdStep_le (x a) (y a) k
    have e : size (Max.max (x a) (y a)) ≤ size (x a) + size (y a) := by
      rcases le_total (x a) (y a) with h | h <;> simp [h]
    have h1 := (size_nat_mono h1).trans e
    have h2 := (size_nat_mono h2).trans e
    rw [size_prod]; beta_reduce; omega
  exact h.snd.congr fun a => gcdStep_spec _ _

/-! Unary counters. -/

/-- The value of a unary counter, or the length of a word, in binary. -/
@[fun_prop] theorem len (hw : PT w) : PT (fun a => (w a).len) := by
  have h : PT (fun a => Nat.succ^[(w a).len] 0) :=
    iterate_growth (f := fun _ => Nat.succ) hw (const 0)
      (succ (x := fun p : α × ℕ => p.2) (by fun_prop)) ⟨⟨1, 0⟩, fun a s => by
        have h := natSize_add s 1
        have := Nat.size_one
        rw [size_nat, size_nat]
        simp only [Budget.atSize, pow_zero]
        rcases Nat.eq_zero_or_pos s with rfl | hs
        · simp
        · have := Nat.size_pos.2 hs
          simp only [Nat.succ_eq_add_one]; omega⟩
  exact h.congr fun a => (Nat.succ_iterate 0 _).trans (Nat.zero_add _)

/-- A number that is at most the length of an available word, in unary. -/
theorem unary (hx : PT x) (hw : PT w) (h : ∀ a, x a ≤ (w a).len) :
    PT (fun a => Word.unary (x a)) := by
  have hs : PT (fun p : α × ℕ × Word =>
      if p.2.1 = 0 then p.2 else (p.2.1 - 1, p.2.2.cons true)) := by fun_prop
  have h1 : PT (fun a => (fun p : ℕ × Word =>
      if p.1 = 0 then p else (p.1 - 1, p.2.cons true))^[(w a).len] (x a, Word.nil)) := by
    refine iterate_growth (f := fun _ (p : ℕ × Word) =>
      if p.1 = 0 then p else (p.1 - 1, p.2.cons true)) hw (by fun_prop) hs
      ⟨⟨0, 0⟩, fun a s => ?_⟩
    have := size_nat_mono (Nat.sub_le s.1 1)
    split
    · exact Nat.le_add_right _ _
    · simp only [size_prod s, size_pair, size_word, Word.len_cons, Budget.atSize, pow_zero]
      omega
  refine h1.snd.congr fun a => ?_
  have key : ∀ k : ℕ, (fun p : ℕ × Word => if p.1 = 0 then p else (p.1 - 1, p.2.cons true))^[k]
      (x a, Word.nil) = (x a - k, Word.unary (Min.min k (x a))) := by
    intro k
    induction k with
    | zero => simp [Word.unary, Word.nil]
    | succ k ih =>
      rw [iterate_succ_apply', ih]
      by_cases hk : x a - k = 0
      · simp only [hk, if_true]
        congr 1
        · omega
        · congr 1; omega
      · simp only [hk, if_false]
        congr 1
        rw [show Min.min (k + 1) (x a) = k + 1 by omega, show Min.min k (x a) = k by omega]
        rfl
  rw [key]
  exact congrArg Word.unary (Nat.min_eq_right (h a))

end PT

/-- A binary number in unary, in time polynomial in its value. The size measure
must therefore dominate the value. -/
theorem Calc.unary {I : Type*} {orc : I → Option Oracle} {sz : I → ℕ} {u : I → α} {n : I → ℕ}
    (h : Calc orc sz u n) (hn : PB sz n) : Calc orc sz u (fun i => Word.unary (n i)) := by
  let s : I → ℕ → ℕ × Word := fun i k => (n i - k, Word.unary k)
  suffices h : Calc orc sz u (fun i => s i (n i)) from h.snd
  have h0 : PT (fun m : ℕ => (decide (0 < m), (m, Word.nil))) := by fun_prop
  have hs : PT (fun p : ℕ × Word => (decide (1 < p.1), (p.1 - 1, p.2.cons true))) := by fun_prop
  refine Calc.loop (s := s) ((h0.calc h).congr fun i => rfl) ?_ hn
  have hsz : PB (fun p : {p : I × ℕ // p.2 < n p.1} => sz p.1.1)
      (fun p => size (s p.1.1 p.1.2)) := by
    refine (((PB.const 7).mul (hn.comap fun p : {p : I × ℕ // p.2 < n p.1} => p.1.1)).add
      (.const 9)).mono fun p => ?_
    have h1 := natSize_le_self (n p.1.1 - p.1.2)
    have h2 := p.2
    simp only [s, size_pair, size_nat, size_word, Word.len_unary]
    omega
  refine (hs.calc (Calc.refl hsz)).congr fun p => ?_
  have h2 := p.2
  simp only [s, Prod.mk.injEq]
  refine ⟨decide_eq_decide.2 (by omega), by omega, rfl⟩

end Forest.BitLib
