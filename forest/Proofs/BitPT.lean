import Proofs.BitCompile
import Proofs.BitLoop

/-!
Polynomial-time functions between encoded types. `PT f` says that one fixed command
rewrites `enc a` to `enc (f a)` in time polynomial in the size of `enc a`, without using
its oracle. The theorems below are in compositional form, so `fun_prop` proves goals
`PT fun a => ...` for expressions built from the listed operations.
-/

set_option autoImplicit false
namespace Forest.BitLib
open Bit Function

variable {I α β γ σ : Type*} [Code α] [Code β] [Code γ] [Code σ]
variable {orc : I → Option Oracle} {sz : I → ℕ}

@[fun_prop]
def PT (f : α → β) : Prop :=
  Calc (I := Option Oracle × α) Prod.fst (fun i => size i.2) Prod.snd (fun i => f i.2)

/-- Use of a polynomial-time function inside an arbitrary computation. -/
theorem PT.calc {f : β → γ} (hf : PT f) {u : I → α} {v : I → β} (h : Calc orc sz u v) :
    Calc orc sz u (fun i => f (v i)) :=
  h.trans ((hf.comap fun i => (orc i, v i)).resize h.size_out)

/-- The word of an object, as raw data. -/
def word (a : α) : Word := enc a

@[simp] theorem enc_word' (a : α) : enc (word a) = enc a := rfl

namespace PT
variable {f : α → β} {g : α → γ}

theorem refl : Calc (I := Option Oracle × α) Prod.fst (fun i => size i.2) Prod.snd Prod.snd :=
  Calc.refl .self

@[fun_prop] theorem id : PT (fun a : α => a) := refl

@[fun_prop] theorem const (b : β) : PT (fun _ : α => b) :=
  Calc.const (I := Option Oracle × α) .self b

@[fun_prop] theorem comp {f : β → γ} {g : α → β} (hf : PT f) (hg : PT g) :
    PT (fun a => f (g a)) := hf.calc hg

@[fun_prop] theorem prodMk (hf : PT f) (hg : PT g) : PT (fun a => (f a, g a)) := hf.pair hg

@[fun_prop] theorem fst {f : α → β × γ} (hf : PT f) : PT (fun a => (f a).1) := Calc.fst hf

@[fun_prop] theorem snd {f : α → β × γ} (hf : PT f) : PT (fun a => (f a).2) := Calc.snd hf

/-- Two types with the same words. -/
theorem recode (h : ∀ a, enc a = enc (f a)) : PT f :=
  Calc.recode .self fun i => h i.2

theorem congr {f' : α → β} (hf : PT f) (e : ∀ a, f a = f' a) : PT f' := by rwa [← funext e]

/-- The output of a polynomial-time function is polynomially long. -/
theorem size_le (hf : PT f) : PB (fun a => size a) (fun a => size (f a)) :=
  (Calc.size_out hf).comap fun a => (none, a)

@[fun_prop] theorem word (hf : PT f) : PT (fun a => word (f a)) :=
  comp (f := fun b : β => BitLib.word b) (recode fun _ => rfl) hf

@[fun_prop] theorem ite {p : α → Prop} [∀ a, Decidable (p a)] {f f' : α → β}
    (hp : PT (fun a => decide (p a))) (hf : PT f) (hf' : PT f') :
    PT (fun a => if p a then f a else f' a) :=
  (Calc.ite hp hf hf').congr fun i => by by_cases h : p i.2 <;> simp [h]

@[fun_prop] theorem cond {t : α → Bool} {f f' : α → β} (hp : PT t) (hf : PT f) (hf' : PT f') :
    PT (fun a => bif t a then f a else f' a) :=
  (Calc.ite hp hf hf').congr fun i => by cases h : t i.2 <;> simp [h]

@[fun_prop] theorem not {t : α → Bool} (h : PT t) : PT (fun a => !t a) :=
  (h.cond (const false) (const true)).congr fun a => by cases t a <;> rfl
@[fun_prop] theorem and {s t : α → Bool} (h : PT s) (h' : PT t) : PT (fun a => s a && t a) :=
  (h.cond h' (const false)).congr fun a => by cases s a <;> rfl
@[fun_prop] theorem or {s t : α → Bool} (h : PT s) (h' : PT t) : PT (fun a => s a || t a) :=
  (h.cond (const true) h').congr fun a => by cases s a <;> rfl
@[fun_prop] theorem xor {s t : α → Bool} (h : PT s) (h' : PT t) :
    PT (fun a => Bool.xor (s a) (t a)) :=
  (h.cond h'.not h').congr fun a => by cases s a <;> simp
@[fun_prop] theorem beq_bool {s t : α → Bool} (h : PT s) (h' : PT t) :
    PT (fun a => s a == t a) :=
  (h.cond h' h'.not).congr fun a => by cases s a <;> cases t a <;> rfl

@[fun_prop] theorem dec_true {t : α → Bool} (h : PT t) : PT (fun a => decide (t a = true)) :=
  h.congr fun a => by simp
@[fun_prop] theorem dec_not {p : α → Prop} [∀ a, Decidable (p a)]
    (h : PT fun a => decide (p a)) : PT (fun a => decide (¬ p a)) :=
  h.not.congr fun a => by simp
@[fun_prop] theorem dec_and {p q : α → Prop} [∀ a, Decidable (p a)] [∀ a, Decidable (q a)]
    (h : PT fun a => decide (p a)) (h' : PT fun a => decide (q a)) :
    PT (fun a => decide (p a ∧ q a)) :=
  (h.and h').congr fun a => by simp
@[fun_prop] theorem dec_or {p q : α → Prop} [∀ a, Decidable (p a)] [∀ a, Decidable (q a)]
    (h : PT fun a => decide (p a)) (h' : PT fun a => decide (q a)) :
    PT (fun a => decide (p a ∨ q a)) :=
  (h.or h').congr fun a => by simp

/-! Raw words. -/
section
variable {v w : α → Word}
@[fun_prop] theorem wcons {t : α → Bool} (ht : PT t) (h : PT w) :
    PT (fun a => (w a).cons (t a)) := Calc.cons ht h
@[fun_prop] theorem wtail (h : PT w) : PT (fun a => (w a).tail) := Calc.tail h
@[fun_prop] theorem whd (h : PT w) : PT (fun a => (w a).hd) := Calc.hd h
@[fun_prop] theorem wisNil (h : PT w) : PT (fun a => (w a).isNil) := Calc.isNil h
@[fun_prop] theorem wreverse (h : PT w) : PT (fun a => (w a).reverse) := Calc.reverse h
@[fun_prop] theorem wappend (h : PT v) (h' : PT w) : PT (fun a => (v a).append (w a)) :=
  Calc.append h h'
/-- The length of an encoding, in unary. -/
@[fun_prop] theorem unary_size (h : PT f) : PT (fun a => Word.unary (size (f a))) := Calc.ones h
@[fun_prop] theorem unary_len (h : PT w) : PT (fun a => Word.unary (w a).len) := Calc.ones h
end

/-! Fixed programs. -/

theorem _root_.Forest.BitLib.Calc.program {u : I → α} {v : I → β} (h : Calc orc sz u v) :
    ∃ (M : Program) (B : Budget), ∀ (i : I) (t : ℕ) (w : Bits), B.atSize (sz i) ≤ t →
      M.run t (enc (u i)) w (orc i) = some (enc (v i)) := by
  obtain ⟨_, c, B, h⟩ := h
  obtain ⟨C, hC⟩ := Budget.exists_add B ⟨0, 0⟩
  refine ⟨c.program, C, fun i t w ht => ?_⟩
  exact (h i w).program (((hC _).trans' (by simp [Budget.atSize])).trans ht)

/-- One program computes a polynomial-time function on all encoded arguments,
for all larger fuels, all coins and all oracles. -/
theorem program (hf : PT f) : ∃ (M : Program) (B : Budget), ∀ (a : α) (t : ℕ) (w : Bits)
    (O : Option Oracle), B.atSize (size a) ≤ t → M.run t (enc a) w O = some (enc (f a)) := by
  obtain ⟨M, B, h⟩ := Calc.program hf
  exact ⟨M, B, fun a t w O ht => h (O, a) t w ht⟩

end PT

/-- Polynomial-time functions on raw words. -/
def FP (f : Bits → Bits) : Prop := PT (α := Word) (β := Word) f

theorem FP.program {f : Bits → Bits} (h : FP f) : ∃ (M : Program) (B : Budget),
    ∀ (x : Bits) (t : ℕ) (w : Bits) (O : Option Oracle), B.atSize x.length ≤ t →
      M.run t x w O = some (f x) := PT.program h

theorem FP.length_le {f : Bits → Bits} (h : FP f) :
    ∃ B : Budget, ∀ x, (f x).length ≤ B.atSize x.length := PT.size_le h

/-- A total function on words that agrees with `f` on encodings. -/
theorem FP.toPT {f : α → β} {g : Bits → Bits} (hg : FP g) (h : ∀ a, g (enc a) = enc (f a)) :
    PT f :=
  Calc.out (PT.comp (β := Word) (γ := Word) (f := g) (g := word) hg (PT.word PT.id)) fun i => h i.2

section test
example : PT (fun p : Word × (Word × Bool) => (p.2.1.cons p.2.2, p.1.tail)) := by fun_prop
example (f : Word → Bool) (hf : PT f) : PT (fun p : Word × Word =>
    if f p.1 = true ∧ ¬ (p.2.hd = true) then (p.1.append p.2).tail else p.2) := by fun_prop
end test

end Forest.BitLib
