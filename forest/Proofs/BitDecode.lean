import Proofs.BitMore

/-!
Total decoders. Unframing is defined and polynomial-time on every raw word, also on words
that are not frames. Hence every `PT` function between the listed types comes from a
function `g : Bits → Bits` with `FP g`, that is, from a machine that halts in polynomial
time on every input word.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
namespace Forest.BitLib
open Bit Function

variable {α β γ σ : Type*} [Code α] [Code β] [Code γ] [Code σ]
variable {O : Option Oracle}

/-- Read a unary header `1^n 0`, then split the rest after `n` symbols. -/
def Word.unframe (w : Word) : Word × Word :=
  let n := (List.takeWhile (fun b => b) w).length
  let z : List Bool := (List.dropWhile (fun b => b) w).tail
  (List.take n z, List.drop n z)

theorem run_header (w : Bits) : ∀ (x m : Bits),
    Run O (.loop 1 .skip (.ite 0 .skip (.pop 0) (.pop 0 ;; .push 2 true ;; .push 1 true)))
      (st 0 x [true] m []) w (7 * x.length + 8)
      (st 0 (x.dropWhile (fun b => b)).tail []
        (List.replicate (x.takeWhile (fun b => b)).length true ++ m) []) w := by
  intro x
  induction x with
  | nil =>
    intro m
    refine ((Run.loopT (l := []) (st_1 ..) (Run.iteE ?_ .skip) (.loopE ?_)).le
      (by simp)).cast ?_
    · rw [st_u1 0, st_0]
    · rw [st_u1 0, st_1 0]
    · rw [st_u1 0]; simp
  | cons b x ih =>
    intro m
    cases b with
    | false =>
      refine ((Run.loopT (l := []) (st_1 ..) (Run.iteF (l := x) ?_ .pop) (.loopE ?_)).le
        (by simp only [List.length_cons]; omega)).cast ?_
      · rw [st_u1 0, st_0]
      · rw [st_u1 0, st_u0, st_1 0]
      · rw [st_u1 0, st_u0, st_0]; simp
    | true =>
      refine ((Run.loopT (l := []) (st_1 ..) (Run.iteT (l := x) ?_ (.seq .pop (.seq .push .push)))
        (n := 3 + 2) ?_).le (m := 7 * (x.length + 1) + 8) (n := 5 + (7 * x.length + 8) + 2)
          (by omega)).cast (s' := st 0 (x.dropWhile (fun b => b)).tail []
            (List.replicate (x.takeWhile (fun b => b)).length true ++ (true :: m)) []) ?_
      · rw [st_u1 0, st_0]
      · rw [st_u1 0, st_u0, st_2 0, st_u2 0, st_1 0, st_u1 0, st_0]
        exact ih (true :: m)
      · have e : ∀ n : ℕ, List.replicate n true ++ true :: m = List.replicate (n + 1) true ++ m := by
          intro n; rw [List.replicate_succ']; simp
        rw [e]; simp

theorem run_split (w : Bits) : ∀ (n : ℕ) (z d : Bits),
    Run O (.loop 2 .skip (.ite 0 .skip (.pop 0 ;; .push 3 false) (.pop 0 ;; .push 3 true)))
      (st 0 z [] (List.replicate n true) d) w (6 * n + 1)
      (st 0 (z.drop n) [] [] ((z.take n).reverse ++ d)) w := by
  intro n
  induction n with
  | zero => intro z d; exact Run.loopE (st_2 ..)
  | succ n ih =>
    intro z d
    have h2 : st 0 z [] (List.replicate (n + 1) true) d 2 = true :: List.replicate n true := by
      rw [st_2 0]; rfl
    match z with
    | [] =>
      refine (Run.loopT h2 (Run.iteE ?_ .skip) (n := 0 + 2) (m := 6 * n + 1) ?_).le (by omega)
      · rw [st_u2 0, st_0]
      · rw [st_u2 0]; simpa using ih [] d
    | false :: z =>
      refine (Run.loopT h2 (Run.iteF (l := z) ?_ (.seq .pop .push)) (n := 2 + 2)
        (m := 6 * n + 1) ?_).le (by omega)
      · rw [st_u2 0, st_0]
      · rw [st_u2 0, st_u0, st_3 0, st_u3 0, st_0]
        simpa using ih z (false :: d)
    | true :: z =>
      refine (Run.loopT h2 (Run.iteT (l := z) ?_ (.seq .pop .push)) (n := 2 + 2)
        (m := 6 * n + 1) ?_).le (by omega)
      · rw [st_u2 0, st_0]
      · rw [st_u2 0, st_u0, st_3 0, st_u3 0, st_0]
        simpa using ih z (true :: d)

theorem run_unframe_total (x w : Bits) :
    Run O BitLib.unframe (init x) w (13 * x.length + 10)
      (st 0 (Word.unframe x).2 [] [] (List.reverse (Word.unframe x).1)) w := by
  have h1 : Run O (.push 1 true) (init x) w 1 (st 0 x [true] [] []) w := by
    rw [init_eq_st 0]
    exact Run.push.cast (by rw [st_1 0, st_u1 0])
  have h2 := run_header (O := O) w x []
  rw [List.append_nil] at h2
  have h3 := run_split (O := O) w (x.takeWhile (fun b => b)).length
    (x.dropWhile (fun b => b)).tail []
  rw [List.append_nil] at h3
  have h4 : (x.takeWhile (fun b => b)).length ≤ x.length := (List.takeWhile_sublist _).length_le
  exact (Run.seq h1 (.seq h2 h3)).le (by omega)

theorem Word.unframe_frame (x y : Bits) : Word.unframe (frame x ++ y) = (x, y) := by
  have h1 : ∀ n : ℕ, ∀ z : Bits, List.takeWhile (fun b => b) (List.replicate n true ++ false :: z) =
      List.replicate n true ∧ List.dropWhile (fun b => b) (List.replicate n true ++ false :: z) =
      false :: z := by
    intro n z
    induction n with
    | zero => simp
    | succ n ih => simp [List.replicate_succ, ih.1, ih.2]
  have e : frame x ++ y = List.replicate x.length true ++ false :: (x ++ y) := by simp [frame]
  obtain ⟨h2, h3⟩ := h1 x.length (x ++ y)
  simp only [Word.unframe, e, h2, h3, List.length_replicate, List.tail_cons]
  exact Prod.ext (List.take_left' rfl) (List.drop_left' rfl)

theorem Word.unframe_len (w : Word) :
    (Word.unframe w).1.len ≤ w.len ∧ (Word.unframe w).2.len ≤ w.len := by
  have h1 : (List.dropWhile (fun b => b) w).length ≤ w.len :=
    (List.dropWhile_sublist _).length_le
  constructor
  · simp only [Word.unframe, Word.len, List.length_take, List.length_tail] at h1 ⊢; omega
  · simp only [Word.unframe, Word.len, List.length_drop, List.length_tail] at h1 ⊢; omega

theorem run_first {x p q w : Bits} {N n : ℕ} (h : Run O BitLib.unframe (init x) w N
    (st 0 q [] [] p.reverse) w) (hp : p.length ≤ n) (hq : q.length ≤ n) :
    Run O (BitLib.unframe ;; clr 0 ;; mov 3 0) (init x) w (N + ((2 * n + 1) + (3 * n + 1)))
      (init p) w := by
  refine .seq h (.seq (Run.cast (s'' := st 0 [] [] [] p.reverse) ((run_clr _ _ _).le ?_) ?_)
    (Run.cast ((run_mov (by omega) _ _).le ?_) ?_))
  · rw [st_0]; omega
  · rw [st_u0]
  · rw [st_3 0, List.length_reverse]; omega
  · rw [st_3 0, st_0, st_u3 0, st_u0, init_eq_st 0, List.reverse_reverse, List.append_nil]

theorem run_second {x p q w : Bits} {N n : ℕ} (h : Run O BitLib.unframe (init x) w N
    (st 0 q [] [] p.reverse) w) (hp : p.length ≤ n) :
    Run O (BitLib.unframe ;; clr 3) (init x) w (N + (2 * n + 1)) (init q) w := by
  refine .seq h (Run.cast ((run_clr _ _ _).le ?_) ?_)
  · rw [st_3 0, List.length_reverse]; omega
  · rw [st_u3 0, init_eq_st 0]

namespace PT

/-- First part of a framed pair, on every raw word. -/
@[fun_prop] theorem unframe_fst {w : α → Word} (h : PT w) : PT (fun a => (w a).unframe.1) := by
  refine comp (f := fun x : Word => x.unframe.1) ?_ h
  exact Calc.mk .self (BitLib.unframe ;; clr 0 ;; mov 3 0)
    (g := fun i => 13 * size i.2 + 10 + ((2 * size i.2 + 1) + (3 * size i.2 + 1)))
    ((((PB.const 13).mul .self).add (.const 10)).add ((((PB.const 2).mul .self).add (.const 1)).add
      (((PB.const 3).mul .self).add (.const 1)))) fun i w =>
    run_first (run_unframe_total i.2 w) (Word.unframe_len i.2).1 (Word.unframe_len i.2).2

/-- Second part of a framed pair, on every raw word. -/
@[fun_prop] theorem unframe_snd {w : α → Word} (h : PT w) : PT (fun a => (w a).unframe.2) := by
  refine comp (f := fun x : Word => x.unframe.2) ?_ h
  exact Calc.mk .self (BitLib.unframe ;; clr 3)
    (g := fun i => 13 * size i.2 + 10 + (2 * size i.2 + 1))
    ((((PB.const 13).mul .self).add (.const 10)).add (((PB.const 2).mul .self).add (.const 1)))
    fun i w => run_second (run_unframe_total i.2 w) (Word.unframe_len i.2).1

end PT

/-- A total polynomial-time decoder. Malformed words are sent to arbitrary objects. -/
def Decodes (β : Type*) [Code β] : Prop :=
  ∃ dec : Word → β, PT dec ∧ ∀ b, dec (word b) = b

namespace Decodes

theorem raw : Decodes Word := ⟨fun w => w, .id, fun _ => rfl⟩
theorem bool : Decodes Bool := ⟨Word.hd, by fun_prop, fun _ => rfl⟩
theorem unit : Decodes Unit := ⟨fun _ => (), .const (), fun _ => rfl⟩

theorem pair (h : Decodes β) (h' : Decodes γ) : Decodes (β × γ) := by
  obtain ⟨d, hd, e⟩ := h
  obtain ⟨d', hd', e'⟩ := h'
  refine ⟨fun w => (d w.unframe.1, d' w.unframe.2), by fun_prop, fun p => ?_⟩
  have h1 : (word p).unframe = (word p.1, word p.2) := Word.unframe_frame _ _
  simp only [h1, e, e']

theorem nat : Decodes ℕ := by
  refine ⟨fun w => w.unframe.1.val, by fun_prop, fun n => ?_⟩
  have h1 : (word n).unframe = (digits n, Word.nil) := by
    have h2 : word n = (frame n.bits ++ [] : Bits) := (List.append_nil _).symm
    rw [h2]; exact Word.unframe_frame _ _
  simp only [h1, val_digits]

theorem int : Decodes ℤ := by
  obtain ⟨d, hd, e⟩ := nat
  refine ⟨fun w => signed w.hd (d w.tail), by fun_prop, fun z => ?_⟩
  have h1 : (word z).tail = word z.natAbs := rfl
  have h2 : (word z).hd = decide (z < 0) := rfl
  simp only [h1, h2, e, signed_self]

theorem rat : Decodes ℚ := by
  obtain ⟨d, hd, e⟩ := nat
  refine ⟨fun w => mkRat (signed w.hd w.tail.unframe.1.val) (d w.tail.unframe.2), by fun_prop,
    fun x => ?_⟩
  have h1 : (word x).tail.unframe = (digits x.num.natAbs, word x.den) := Word.unframe_frame _ _
  have h2 : (word x).hd = decide (x.num < 0) := rfl
  simp only [h1, h2, e, val_digits, signed_self, Rat.mkRat_self]

theorem option (h : Decodes β) : Decodes (Option β) := by
  obtain ⟨d, hd, e⟩ := h
  refine ⟨fun w => bif w.hd then some (d w.tail) else none, by fun_prop, fun o => ?_⟩
  cases o with
  | none => rfl
  | some b => exact congrArg some (e b)

theorem list (h : Decodes β) : Decodes (List β) := by
  obtain ⟨d, hd, e⟩ := h
  let f : ℕ × Word × List β → ℕ × Word × List β := fun s =>
    if s.1 = 0 then s else (s.1 - 1, s.2.1.unframe.2, d s.2.1.unframe.1 :: s.2.2)
  have hf : PT f := by simp only [f]; fun_prop
  have h1 : PT (fun w : Word => f^[w.len] (w.unframe.1.val, w.unframe.2, [])) := by
    refine PT.iterate_inv (f := fun _ => f) (fun w s => s.2.1.len ≤ w.len) .id (by fun_prop)
      (hf.comp (g := fun p : Word × ℕ × Word × List β => p.2) (by fun_prop))
      (fun w => (Word.unframe_len w).2) (fun w s hs => ?_) ?_
    · simp only [f]
      split
      · exact hs
      · exact (Word.unframe_len _).2.trans hs
    · obtain ⟨F, hF⟩ := hd.size_le
      obtain ⟨B, hB⟩ := ((PB.const 2).mul (PB.budget (sz := fun w : Word => size w) F)).add
        (.const 3)
      refine ⟨B, fun w s hs => ?_⟩
      have h1 := size_cons_le (d s.2.1.unframe.1) s.2.2
      have h2 := (hF s.2.1.unframe.1).trans
        (Budget.atSize_mono F ((Word.unframe_len s.2.1).1.trans hs))
      have h3 := hB w
      have h4 := size_nat_mono (Nat.sub_le s.1 1)
      have h5 := (Word.unframe_len s.2.1).2
      beta_reduce at h2 h3
      simp only [size_word] at h2 h3 ⊢
      simp only [f]
      split
      · omega
      · rw [size_prod s, size_prod s.2, size_pair, size_pair, size_word, size_word]; omega
  refine ⟨fun w => (f^[w.len] (w.unframe.1.val, w.unframe.2, [])).2.2.reverse, by fun_prop,
    fun xs => ?_⟩
  have h2 : (word xs).unframe = (digits xs.length, body xs) := by
    exact (congrArg Word.unframe (enc_list_eq xs)).trans (Word.unframe_frame _ _)
  simp only [h2, val_digits]
  have key : ∀ (l acc : List β) (k : ℕ), l.length ≤ k →
      (f^[k] (l.length, body l, acc)).2.2 = l.reverse ++ acc := by
    intro l
    induction l with
    | nil =>
      intro acc k _
      have : f^[k] (([] : List β).length, body ([] : List β), acc) =
        (([] : List β).length, body ([] : List β), acc) := iterate_fixed (by simp [f]) k
      rw [this]; rfl
    | cons b l ih =>
      intro acc k hk
      obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by simp at hk; omega⟩
      have h3 : (body (b :: l)).unframe = (word b, body l) := by
        rw [body_cons]; exact Word.unframe_frame _ _
      have h4 : f ((b :: l).length, body (b :: l), acc) = (l.length, body l, b :: acc) := by
        simp only [f, h3, e]; simp
      rw [iterate_succ_apply, h4, ih _ _ (by simpa using hk)]
      simp
  rw [key xs [] (word xs).len (length_le_size xs)]
  simp

end Decodes

/-- A polynomial-time function between encoded types is the restriction of a function on
all words whose machine halts in polynomial time on every word. -/
theorem PT.toFP (hα : Decodes α) {f : α → β} (hf : PT f) :
    ∃ g : Bits → Bits, FP g ∧ ∀ a, g (enc a) = enc (f a) := by
  obtain ⟨d, hd, e⟩ := hα
  refine ⟨fun w => enc (f (d w)), (hf.comp hd).word, fun a => ?_⟩
  exact congrArg (fun a => enc (f a)) (e a)

/-- The project framing of two words. -/
def pairBits (x y : Bits) : Bits := frame x ++ y

theorem FP.rat_add : ∃ g, FP g ∧ ∀ x y : ℚ, g (pairBits (Bit.rat x) (Bit.rat y)) =
    Bit.rat (x + y) := by
  obtain ⟨g, hg, h⟩ := PT.toFP (.pair .rat .rat) (show PT fun p : ℚ × ℚ => p.1 + p.2 by fun_prop)
  exact ⟨g, hg, fun x y => h (x, y)⟩

theorem FP.nat_mul : ∃ g, FP g ∧ ∀ x y : ℕ, g (pairBits (Bit.nat x) (Bit.nat y)) =
    Bit.nat (x * y) := by
  obtain ⟨g, hg, h⟩ := PT.toFP (.pair .nat .nat) (show PT fun p : ℕ × ℕ => p.1 * p.2 by fun_prop)
  exact ⟨g, hg, fun x y => h (x, y)⟩

theorem FP.comp {f g : Bits → Bits} (hf : FP f) (hg : FP g) : FP (fun w => f (g w)) :=
  PT.comp (β := Word) hf hg

theorem FP.pair {f g : Bits → Bits} (hf : FP f) (hg : FP g) :
    FP (fun w => pairBits (f w) (g w)) :=
  PT.word (β := Word × Word) (f := fun w : Word => ((f w : Word), (g w : Word)))
    (PT.prodMk (β := Word) (γ := Word) hf hg)

end Forest.BitLib
