import Proofs.BitTarget
import Mathlib.Data.List.Sort

/-!
Equality tests, folds under an invariant, updates of a list entry, sorting, powers with
bounded exponents, and running times `poly * exp(O(H))`.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
namespace Forest.BitLib
open Bit Function

variable {α β γ σ : Type*} [Code α] [Code β] [Code γ] [Code σ]

/-! Injective encodings and equality tests. -/

theorem frame_append_inj {u v x y : Bits} (h : frame u ++ x = frame v ++ y) : u = v ∧ x = y := by
  have key : ∀ (m n : ℕ) (a b : Bits), List.replicate m true ++ false :: a =
      List.replicate n true ++ false :: b → m = n ∧ a = b := by
    intro m
    induction m with
    | zero =>
      intro n a b h
      cases n with
      | zero => simpa using h
      | succ n => simp [List.replicate_succ] at h
    | succ m ih =>
      intro n a b h
      cases n with
      | zero => simp [List.replicate_succ] at h
      | succ n =>
        simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
        obtain ⟨rfl, rfl⟩ := ih n a b h
        exact ⟨rfl, rfl⟩
  simp only [frame, List.append_assoc, List.cons_append] at h
  obtain ⟨h1, h2⟩ := key _ _ _ _ h
  exact List.append_inj h2 h1

/-- Encodings that determine the object. -/
def Faithful (β : Type*) [Code β] : Prop := Injective (enc : β → Bits)

namespace Faithful
theorem word : Faithful Word := fun _ _ h => h
theorem bool : Faithful Bool := fun _ _ h => List.singleton_injective h
theorem unit : Faithful Unit := fun _ _ _ => rfl
theorem nat : Faithful ℕ := fun _ _ h => enc_nat_injective h
theorem rat : Faithful ℚ := rat_injective
theorem pair (h : Faithful β) (h' : Faithful γ) : Faithful (β × γ) := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ e
  obtain ⟨h1, h2⟩ := frame_append_inj e
  exact Prod.ext (h h1) (h' h2)
theorem option (h : Faithful β) : Faithful (Option β) := by
  intro x y e
  cases x <;> cases y
  · rfl
  · exact absurd (List.cons.inj e).1 (by simp)
  · exact absurd (List.cons.inj e).1 (by simp)
  · rw [h (List.cons.inj e).2]
theorem list (h : Faithful β) : Faithful (List β) := by
  intro x y e
  rw [enc_list_eq, enc_list_eq] at e
  obtain ⟨h1, h2⟩ := frame_append_inj e
  have h3 : x.length = y.length := by rw [← val_digits x.length, ← val_digits y.length]; exact congrArg Word.val h1
  clear h1 e
  induction x generalizing y with
  | nil => exact (List.length_eq_zero_iff.1 h3.symm).symm
  | cons a x ih =>
    cases y with
    | nil => simp at h3
    | cons b y =>
      rw [body_cons, body_cons] at h2
      obtain ⟨h4, h5⟩ := frame_append_inj h2
      exact congrArg₂ List.cons (h h4) (ih h5 (by simpa using h3))
end Faithful

theorem Word.eq_iff (v w : Word) :
    v = w ↔ (v.append (Word.nil.cons true)).val = (w.append (Word.nil.cons true)).val := by
  have key : ∀ u : Word, digits (u.append (Word.nil.cons true)).val =
      u.append (Word.nil.cons true) := by
    intro u
    induction u using Word.ind with
    | nil => rw [Word.nil_append, digits_val]; rfl
    | cons b u ih =>
      rw [Word.cons_append, Word.val_cons, digits_bit, ih, Word.norm, Word.isNil_iff]
      simp
  refine ⟨fun h => by rw [h], fun h => ?_⟩
  have h1 := congrArg digits h
  rw [key, key] at h1
  exact List.append_cancel_right h1

namespace PT

/-- Equality of raw words. -/
theorem wdec_eq {v w : α → Word} [∀ a, Decidable (v a = w a)] (hv : PT v) (hw : PT w) :
    PT (fun a => decide (v a = w a)) := by
  have h : PT (fun a => decide (((v a).append (Word.nil.cons true)).val =
    ((w a).append (Word.nil.cons true)).val)) := by fun_prop
  exact h.congr fun a => decide_eq_decide.2 (Word.eq_iff _ _).symm

/-- Equality of objects with an injective encoding. -/
theorem dec_eq_of_faithful (hβ : Faithful β) {f g : α → β} [∀ a, Decidable (f a = g a)]
    (hf : PT f) (hg : PT g) : PT (fun a => decide (f a = g a)) := by
  classical
  exact (wdec_eq hf.word hg.word).congr fun a =>
    decide_eq_decide.2 ⟨fun h => hβ h, fun h => by rw [h]⟩

theorem dec_congr {p q : α → Prop} [∀ a, Decidable (p a)] [∀ a, Decidable (q a)]
    (h : PT (fun a => decide (p a))) (e : ∀ a, p a ↔ q a) : PT (fun a => decide (q a)) :=
  h.congr fun a => decide_eq_decide.2 (e a)

theorem dec_mem (hβ : Faithful β) [DecidableEq β] {x : α → β} {xs : α → List β} (hx : PT x)
    (h : PT xs) : PT (fun a => decide (x a ∈ xs a)) := by
  refine (any (p := fun a b => decide (x a = b)) h
    (dec_eq_of_faithful hβ (hx.comp fst') snd')).congr fun a => ?_
  rw [Bool.eq_iff_iff]; simp
where
  fst' : PT (fun p : α × β => p.1) := by fun_prop
  snd' : PT (fun p : α × β => p.2) := by fun_prop

/-- The bit length of a natural number. -/
@[fun_prop] theorem natSize {x : α → ℕ} (h : PT x) : PT (fun a => (x a).size) :=
  h.digits.len.congr fun a => len_digits _

/-! Folds under an invariant. -/

theorem foldl_inv {xs : α → List β} {s₀ : α → σ} {f : α → σ → β → σ} (P : α → σ → Prop)
    (hxs : PT xs) (h0 : PT s₀) (hf : PT (fun p : α × σ × β => f p.1 p.2.1 p.2.2))
    (hP0 : ∀ a, P a (s₀ a)) (hP : ∀ a s b, b ∈ xs a → P a s → P a (f a s b))
    (hg : ∃ B : Budget, ∀ a s, P a s → size s ≤ B.atSize (size a)) :
    PT (fun a => (xs a).foldl (f a) (s₀ a)) := by
  obtain ⟨B, hB⟩ := hg
  refine foldl hxs h0 hf ⟨B, fun a l hl => hB a _ ?_⟩
  have key : ∀ (l : List β) (s : σ), (∀ b ∈ l, b ∈ xs a) → P a s → P a (l.foldl (f a) s) := by
    intro l
    induction l with
    | nil => intro s _ h; exact h
    | cons b l ih =>
      intro s h hs
      exact ih _ (fun c hc => h c (by simp [hc])) (hP a s b (h b (by simp)) hs)
  exact key l _ (fun b hb => hl.subset hb) (hP0 a)

/-! Lists: update, repetition, prefixes by a predicate, sorting. -/

variable {xs : α → List β}

@[fun_prop] theorem set {i : α → ℕ} {x : α → β} (h : PT xs) (hi : PT i) (hx : PT x) :
    PT (fun a => (xs a).set (i a) (x a)) := by
  have h1 : PT (fun a => if i a < (xs a).length then
      (xs a).take (i a) ++ x a :: (xs a).drop (i a + 1) else xs a) := by fun_prop
  exact h1.congr fun a => List.set_eq_take_append_cons_drop.symm

theorem replicate {n : α → ℕ} {x : α → β} {w : α → Word} (hn : PT n) (hx : PT x) (hw : PT w)
    (h : ∀ a, n a ≤ (w a).len) : PT (fun a => List.replicate (n a) (x a)) :=
  (map (f := fun a _ => x a) (range hn hw h) (by fun_prop)).congr fun a => by simp

theorem takeWhile {p : α → β → Bool} (h : PT xs) (hp : PT (fun q : α × β => p q.1 q.2)) :
    PT (fun a => (xs a).takeWhile (p a)) := by
  let f : α → Bool × List β → β → Bool × List β := fun a s b =>
    bif s.1 && p a b then (true, b :: s.2) else (false, s.2)
  have h1 : PT (fun a => (xs a).foldl (f a) (true, [])) := by
    refine foldl_growth h (const _) ?_ ?_
    · have : PT (fun q : α × (Bool × List β) × β => p q.1 q.2.2) :=
        hp.comp (g := fun q : α × (Bool × List β) × β => (q.1, q.2.2)) (by fun_prop)
      simp only [f]; fun_prop
    obtain ⟨B, hB⟩ := h.size_le.add (.const 3)
    refine ⟨B, fun a s b hb => ?_⟩
    have h1 := size_cons_le b s.2
    have h2 := size_elem_le hb
    have h3 := hB a
    beta_reduce at h3
    simp only [f]
    cases s.1 && p a b <;> simp only [cond_true, cond_false, size_prod s, size_pair, size_bool] <;>
      omega
  refine h1.snd.reverse.congr fun a => ?_
  have key1 : ∀ (l s : List β), l.foldl (f a) (false, s) = (false, s) := by
    intro l
    induction l with
    | nil => intro s; rfl
    | cons b l ih => intro s; exact ih s
  have key : ∀ (l s : List β), (l.foldl (f a) (true, s)).2 = (l.takeWhile (p a)).reverse ++ s := by
    intro l
    induction l with
    | nil => intro s; rfl
    | cons b l ih =>
      intro s
      cases hb : p a b
      · rw [List.foldl_cons, show f a (true, s) b = (false, s) by simp [f, hb], key1]
        simp [hb]
      · rw [List.foldl_cons, show f a (true, s) b = (true, b :: s) by simp [f, hb], ih]
        simp [hb]
  rw [key]; simp

theorem dropWhile {p : α → β → Bool} (h : PT xs) (hp : PT (fun q : α × β => p q.1 q.2)) :
    PT (fun a => (xs a).dropWhile (p a)) :=
  (drop (takeWhile h hp).length h).congr fun a => by
    generalize xs a = l
    induction l with
    | nil => rfl
    | cons b l ih => cases hb : p a b <;> simp [hb, ih]

theorem orderedInsert (r : β → β → Prop) [DecidableRel r]
    (hr : PT (fun p : β × β => decide (r p.1 p.2))) :
    PT (fun p : List β × β => p.1.orderedInsert r p.2) := by
  have h2 : PT (fun q : (List β × β) × β => !decide (r q.1.2 q.2)) :=
    (hr.comp (g := fun q : (List β × β) × β => (q.1.2, q.2)) (id.fst.snd.prodMk id.snd)).not
  have h3 := takeWhile (xs := fun p : List β × β => p.1) (p := fun p b => !decide (r p.2 b))
    id.fst h2
  have h4 := dropWhile (xs := fun p : List β × β => p.1) (p := fun p b => !decide (r p.2 b))
    id.fst h2
  refine (h3.append (id.snd.cons h4)).congr fun p => ?_
  rw [List.orderedInsert_eq_take_drop]
  simp only [decide_not]

theorem _root_.Forest.BitLib.size_perm {u v : List β} (huv : u.Perm v) : size u = size v := by
  rw [size_list, size_list, huv.length_eq]
  congr 2
  induction huv with
  | nil => rfl
  | cons x _ ih => rw [len_body_cons, len_body_cons, ih]
  | swap x y l => rw [len_body_cons, len_body_cons, len_body_cons, len_body_cons]; omega
  | trans _ _ ih ih' => exact ih.trans ih'

/-- Insertion sort by a relation that is tested in polynomial time. -/
theorem insertionSort (r : β → β → Prop) [DecidableRel r]
    (hr : PT (fun p : β × β => decide (r p.1 p.2))) (h : PT xs) :
    PT (fun a => (xs a).insertionSort r) := by
  have h1 : PT (fun p : α × List β × β => p.2.1.orderedInsert r p.2.2) :=
    (orderedInsert r hr).comp (g := fun p : α × List β × β => p.2) id.snd
  obtain ⟨B, hB⟩ := h.reverse.size_le.add (.const 3)
  have h2 := foldl_growth (f := fun _ s b => List.orderedInsert r b s) h.reverse (const []) h1
    ⟨B, fun a s b hb => by
      have h1 := size_cons_le b s
      have h2 := size_elem_le hb
      have h3 := hB a
      beta_reduce at h3
      rw [size_perm (List.perm_orderedInsert r b s)]
      omega⟩
  exact h2.congr fun a => List.foldl_reverse

/-- The sorted list used in the median of the estimator. -/
theorem rat_mergeSort {l : α → List ℚ} (h : PT l) :
    PT (fun a => (l a).mergeSort (fun x y => decide (x ≤ y))) :=
  (insertionSort (· ≤ ·) (by fun_prop) h).congr fun a =>
    (List.mergeSort_eq_insertionSort (· ≤ ·) _).symm

/-! Powers with a binary exponent below the length of an available word. -/

theorem pow {x n : α → ℕ} {w : α → Word} (hx : PT x) (hn : PT n) (hw : PT w)
    (h : ∀ a, n a ≤ (w a).len) : PT (fun a => x a ^ n a) :=
  (hx.pow_len (unary hn hw h)).congr fun a => by rw [Word.len_unary]

theorem rat_pow {x : α → ℚ} {n : α → ℕ} {w : α → Word} (hx : PT x) (hn : PT n) (hw : PT w)
    (h : ∀ a, n a ≤ (w a).len) : PT (fun a => x a ^ n a) :=
  (hx.rat_pow_len (unary hn hw h)).congr fun a => by rw [Word.len_unary]

/-- Powers with a fixed exponent. -/
@[fun_prop] theorem pow_const {x : α → ℕ} (hx : PT x) (k : ℕ) : PT (fun a => x a ^ k) :=
  (hx.pow_len (const (Word.unary k))).congr fun a => by rw [Word.len_unary]

@[fun_prop] theorem rat_pow_const {x : α → ℚ} (hx : PT x) (k : ℕ) : PT (fun a => x a ^ k) :=
  (hx.rat_pow_len (const (Word.unary k))).congr fun a => by rw [Word.len_unary]

/-! More list functions. With these attributes `fun_prop` also enters the function argument of
`map`, `filter`, `all`, `any`, `flatMap` and similar operations. -/

attribute [fun_prop] map filter all any flatMap option_elim option_map takeWhile dropWhile

theorem countP {p : α → β → Bool} (h : PT xs) (hp : PT (fun q : α × β => p q.1 q.2)) :
    PT (fun a => (xs a).countP (p a)) :=
  (filter h hp).length.congr fun a => List.countP_eq_length_filter.symm

theorem find? {p : α → β → Bool} (h : PT xs) (hp : PT (fun q : α × β => p q.1 q.2)) :
    PT (fun a => (xs a).find? (p a)) :=
  (filter h hp).head?.congr fun a => by simp

theorem zipWith {ys : α → List γ} {f : α → β → γ → σ} (h : PT xs) (h' : PT ys)
    (hf : PT (fun p : α × β × γ => f p.1 p.2.1 p.2.2)) :
    PT (fun a => List.zipWith (f a) (xs a) (ys a)) :=
  (map (f := fun a (p : β × γ) => f a p.1 p.2) (h.zip h') hf).congr fun a => by
    simp [List.zip, List.map_zipWith]

@[fun_prop] theorem getLast? (h : PT xs) : PT (fun a => (xs a).getLast?) :=
  h.reverse.head?.congr fun a => by simp

@[fun_prop] theorem isEmpty (h : PT xs) : PT (fun a => (xs a).isEmpty) :=
  (h.length.dec_eq (const 0)).congr fun a => by cases xs a <;> simp

attribute [fun_prop] countP find? zipWith

end PT

instance {n : ℕ} : Code (Fin n) := ⟨fun i => enc i.val⟩

@[fun_prop] theorem PT.fin_val {n : ℕ} {f : α → Fin n} (h : PT f) : PT (fun a => (f a).val) :=
  PT.of_enc h fun _ => rfl

theorem PT.fin_mk {n : ℕ} {f : α → ℕ} (h : PT f) (hf : ∀ a, f a < n) :
    PT (fun a => (⟨f a, hf a⟩ : Fin n)) := PT.of_enc h fun _ => rfl

/-- Prove a polynomial bound from sums, products, powers, constants and sizes of
polynomial-time values. -/
macro "pb" : tactic => `(tactic| repeat first
  | assumption
  | with_reducible exact PB.self
  | with_reducible exact PB.const _
  | with_reducible exact PB.budget _
  | with_reducible refine PB.add ?_ ?_
  | with_reducible refine PB.mul ?_ ?_
  | with_reducible refine PB.pow ?_ _
  | with_reducible refine PB.max ?_ ?_
  | exact PT.size_le (by fun_prop))

example : PB (fun a : ℕ × List ℚ => size a) (fun a => 3 * size a.1 ^ 2 + size a.2.sum + 5) := by
  pb

end Forest.BitLib
