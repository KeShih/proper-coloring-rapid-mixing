import Proofs.BitArith

/-!
Lists, encoded by `Bit.seq`, and options. The basic operation is `PT.foldl`; the
other list functions are derived from it.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
namespace Forest.BitLib
open Bit Function

variable {α β γ σ : Type*} [Code α] [Code β] [Code γ] [Code σ]

instance : Code (List β) := ⟨fun xs => seq (xs.map enc)⟩

theorem enc_list (xs : List β) : enc xs = seq (xs.map enc) := rfl

/-- The framed entries of a list, without the length header. -/
def body (xs : List β) : Word := (xs.map enc).flatMap frame

theorem body_nil : body ([] : List β) = Word.nil := rfl
theorem body_cons (x : β) (xs : List β) : body (x :: xs) = word (x, body xs) := by
  simp only [body, List.map_cons, List.flatMap_cons, word]; rfl

theorem isNil_body (xs : List β) : (body xs).isNil = decide (xs.length = 0) := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    rw [body_cons, Word.isNil_iff]
    have : (word (x, body xs)).len = size (x, body xs) := rfl
    rw [this, size_pair]
    simp

theorem enc_list_eq (xs : List β) : enc xs = enc (digits xs.length, body xs) := by
  rw [enc_list, seq, List.length_map]; rfl

theorem size_list (xs : List β) : size xs = 2 * xs.length.size + (body xs).len + 1 := by
  rw [show size xs = (enc xs).length from rfl, enc_list_eq,
    show (enc (digits xs.length, body xs)).length = size (digits xs.length, body xs) from rfl,
    size_pair, size_word, size_word, len_digits]

@[simp] theorem size_nil : size ([] : List β) = 1 := by
  rw [size_list, body_nil]; simp

theorem len_body_cons (x : β) (xs : List β) :
    (body (x :: xs)).len = 2 * size x + 1 + (body xs).len := by
  rw [body_cons]
  have : (word (x, body xs)).len = size (x, body xs) := rfl
  rw [this, size_pair, size_word]; omega

theorem size_cons_le (x : β) (xs : List β) : size (x :: xs) ≤ size xs + 2 * size x + 3 := by
  rw [size_list, size_list, len_body_cons, List.length_cons]
  have h := natSize_add xs.length 1
  rcases Nat.eq_zero_or_pos xs.length with h0 | h0
  · simp [h0]; omega
  · have := Nat.size_pos.2 h0
    have := Nat.size_one
    omega

theorem size_le_cons (x : β) (xs : List β) : size xs ≤ size (x :: xs) := by
  rw [size_list, size_list, len_body_cons, List.length_cons]
  have := Nat.size_le_size (Nat.le_succ xs.length)
  simp only [Nat.succ_eq_add_one] at this
  omega

theorem size_elem_le {x : β} {xs : List β} (h : x ∈ xs) : 2 * size x + 2 ≤ size xs := by
  rw [size_list]
  have : 2 * size x + 1 ≤ (body xs).len := by
    induction xs with
    | nil => simp at h
    | cons y xs ih =>
      rw [len_body_cons]
      rcases List.mem_cons.1 h with rfl | h
      · omega
      · have := ih h; omega
  omega

theorem length_le_size (xs : List β) : xs.length ≤ size xs := by
  rw [size_list]
  have : xs.length ≤ (body xs).len := by
    induction xs with
    | nil => simp
    | cons y xs ih => rw [len_body_cons, List.length_cons]; omega
  omega

theorem size_sublist {xs ys : List β} (h : xs.Sublist ys) : size xs ≤ size ys := by
  rw [size_list, size_list]
  have h1 := Nat.size_le_size h.length_le
  have : (body xs).len ≤ (body ys).len := by
    clear h1
    induction h with
    | slnil => exact le_rfl
    | cons a _ ih => rw [len_body_cons]; omega
    | cons_cons a _ ih => rw [len_body_cons, len_body_cons]; omega
  omega

namespace PT
variable {xs ys : α → List β}

@[fun_prop] theorem length (h : PT xs) : PT (fun a => (xs a).length) := by
  have h1 : PT (fun a => (BitLib.digits (xs a).length, body (xs a))) :=
    of_enc h fun a => enc_list_eq _
  exact h1.fst.val.congr fun a => by simp

@[fun_prop] theorem body (h : PT xs) : PT (fun a => body (xs a)) := by
  have h1 : PT (fun a => (BitLib.digits (xs a).length, BitLib.body (xs a))) :=
    of_enc h fun a => enc_list_eq _
  exact h1.snd

@[fun_prop] theorem cons {x : α → β} (hx : PT x) (h : PT xs) : PT (fun a => x a :: xs a) := by
  refine of_enc (((h.length.add (const 1)).digits).prodMk
    (word (hx.prodMk h.body))) fun a => ?_
  rw [enc_list_eq, List.length_cons, body_cons]

/-- Fold over a list with polynomially bounded accumulators. The step may use the input. -/
theorem foldl {s₀ : α → σ} {f : α → σ → β → σ} (hxs : PT xs) (h0 : PT s₀)
    (hf : PT (fun p : α × σ × β => f p.1 p.2.1 p.2.2))
    (hsz : ∃ B : Budget, ∀ a l, l <+: xs a → size (l.foldl (f a) (s₀ a)) ≤ B.atSize (size a)) :
    PT (fun a => (xs a).foldl (f a) (s₀ a)) := by
  obtain ⟨S, hS⟩ := hsz
  let I := Option Oracle × α
  let s : I → ℕ → α × Word × σ := fun i k =>
    (i.2, BitLib.body ((xs i.2).drop k), ((xs i.2).take k).foldl (f i.2) (s₀ i.2))
  have hid : Calc (I := I) Prod.fst (fun i => size i.2) Prod.snd Prod.snd := PT.id
  have hn : PB (fun i : I => size i.2) (fun i => (xs i.2).length) :=
    (hxs.size_le.comap fun i : I => i.2).mono fun i => length_le_size _
  suffices h : Calc (I := I) Prod.fst (fun i => size i.2) Prod.snd
      (fun i => s i (xs i.2).length) from
    h.snd.snd.congr fun i => by simp only [s, List.take_length]
  refine Calc.loop (s := s) (n := fun i => (xs i.2).length) ?_ ?_ hn
  · have h00 : PT (fun a => (decide (0 < (xs a).length), (a, BitLib.body (xs a), s₀ a))) := by
      refine (hxs.body.wisNil.not.prodMk (id.prodMk (hxs.body.prodMk h0))).congr fun a => ?_
      simp only [isNil_body, Prod.mk.injEq, and_true]
      rw [← decide_not]; exact decide_eq_decide.2 (by omega)
    exact h00
  · let J := {p : I × ℕ // p.2 < (xs p.1.2).length}
    have hsize : PB (fun p : J => size p.1.1.2) (fun p => size (s p.1.1 p.1.2)) := by
      refine (((PB.const 2).mul PB.self).add (((PB.const 2).mul (hxs.size_le.comap
        fun p : J => p.1.1.2)).add ((PB.budget S).add (.const 2)))).mono fun p => ?_
      have h1 := hS p.1.1.2 _ (List.take_prefix p.1.2 (xs p.1.1.2))
      have h2 := size_sublist (List.drop_sublist p.1.2 (xs p.1.1.2))
      have h3 := size_list ((xs p.1.1.2).drop p.1.2)
      simp only [s, size_pair, size_word]
      omega
    have hid := Calc.refl (orc := fun p : J => p.1.1.1) hsize
    have hcut : Calc (fun p : J => p.1.1.1) (fun p => size p.1.1.2) (fun p => s p.1.1 p.1.2)
        (fun p => ((xs p.1.1.2)[p.1.2]'p.2, BitLib.body ((xs p.1.1.2).drop (p.1.2 + 1)))) :=
      hid.snd.fst.out fun p => by
        simp only [s]
        rw [List.drop_eq_getElem_cons p.2, body_cons]; rfl
    have hacc := hf.calc (hid.fst.pair (hid.snd.snd.pair hcut.fst))
    refine ((((PT.id.wisNil).not.calc hcut.snd).pair
      (hid.fst.pair (hcut.snd.pair hacc)))).congr fun p => ?_
    simp only [isNil_body, s, List.length_drop, Prod.mk.injEq, true_and]
    refine ⟨?_, ?_⟩
    · rw [← decide_not]; exact decide_eq_decide.2 (by omega)
    · rw [List.take_succ_eq_append_getElem p.2, List.foldl_append]; rfl

/-- Fold whose steps lengthen the accumulator by a bounded amount. -/
theorem foldl_growth {s₀ : α → σ} {f : α → σ → β → σ} (hxs : PT xs) (h0 : PT s₀)
    (hf : PT (fun p : α × σ × β => f p.1 p.2.1 p.2.2))
    (hg : ∃ B : Budget, ∀ a s b, b ∈ xs a → size (f a s b) ≤ size s + B.atSize (size a)) :
    PT (fun a => (xs a).foldl (f a) (s₀ a)) := by
  obtain ⟨G, hG⟩ := hg
  obtain ⟨S, hS⟩ := h0.size_le.add (hxs.size_le.mul (PB.budget G))
  refine foldl hxs h0 hf ⟨S, fun a l hl => le_trans ?_ (hS a)⟩
  have key : ∀ (l : List β) (s : σ), (∀ b ∈ l, b ∈ xs a) →
      size (l.foldl (f a) s) ≤ size s + l.length * G.atSize (size a) := by
    intro l
    induction l with
    | nil => intro s _; simp
    | cons b l ih =>
      intro s h
      have h1 := hG a s b (h b (by simp))
      have h2 := ih (f a s b) fun c hc => h c (by simp [hc])
      rw [List.foldl_cons, List.length_cons, Nat.succ_mul]
      omega
  refine (key l _ fun b hb => hl.subset hb).trans ?_
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (hl.length_le.trans (length_le_size _))) _

/-- Values on list entries are polynomially small. -/
theorem size_map {f : α → β → γ} (hxs : PT xs) (hf : PT (fun p : α × β => f p.1 p.2)) :
    ∃ B : Budget, ∀ a, ∀ b ∈ xs a, size (f a b) ≤ B.atSize (size a) := by
  obtain ⟨F, hF⟩ := hf.size_le
  obtain ⟨B, hB⟩ := PB.atSize F (((PB.const 2).mul (PB.self (sz := fun a : α => size a))).add
    (hxs.size_le.add (.const 1)))
  refine ⟨B, fun a b hb => (hF (a, b)).trans ((Budget.atSize_mono F ?_).trans (hB a))⟩
  have := size_elem_le hb
  beta_reduce
  rw [size_pair]; omega

@[fun_prop] theorem reverse (h : PT xs) : PT (fun a => (xs a).reverse) := by
  have h1 : PT (fun a => (xs a).foldl (fun s b => b :: s) []) := by
    refine foldl_growth (f := fun _ s b => b :: s) h (const []) (by fun_prop) ?_
    obtain ⟨B, hB⟩ := h.size_le.add (.const 3)
    refine ⟨B, fun a s b hb => ?_⟩
    have h1 := size_cons_le b s
    have h2 := size_elem_le hb
    have h3 := hB a
    simp only at h3; omega
  exact h1.congr fun a => by simp

theorem map {f : α → β → γ} (h : PT xs) (hf : PT (fun p : α × β => f p.1 p.2)) :
    PT (fun a => (xs a).map (f a)) := by
  have h1 : PT (fun a => (xs a).foldl (fun s b => f a b :: s) []) := by
    refine foldl_growth (f := fun a s b => f a b :: s) h (const []) ?_ ?_
    · have : PT (fun p : α × List γ × β => f p.1 p.2.2) :=
        hf.comp (g := fun p : α × List γ × β => (p.1, p.2.2)) (by fun_prop)
      fun_prop
    obtain ⟨F, hF⟩ := size_map h hf
    obtain ⟨B, hB⟩ := ((PB.const 2).mul (PB.budget (sz := fun a : α => size a) F)).add (.const 3)
    refine ⟨B, fun a s b hb => ?_⟩
    have h1 := size_cons_le (f a b) s
    have h2 := hF a b hb
    have h3 := hB a
    simp only at h3; omega
  exact h1.reverse.congr fun a => by
    rw [List.foldl_flip_cons_eq_append]; simp

theorem filter {p : α → β → Bool} (h : PT xs) (hp : PT (fun q : α × β => p q.1 q.2)) :
    PT (fun a => (xs a).filter (p a)) := by
  have h1 : PT (fun a => (xs a).foldl (fun s b => bif p a b then b :: s else s) []) := by
    refine foldl_growth (f := fun a s b => bif p a b then b :: s else s) h (const []) ?_ ?_
    · have : PT (fun q : α × List β × β => p q.1 q.2.2) :=
        hp.comp (g := fun q : α × List β × β => (q.1, q.2.2)) (by fun_prop)
      fun_prop
    obtain ⟨B, hB⟩ := h.size_le.add (.const 3)
    refine ⟨B, fun a s b hb => ?_⟩
    have h1 := size_cons_le b s
    have h2 := size_elem_le hb
    have h3 := hB a
    simp only at h3
    cases p a b <;> simp only [cond_true, cond_false] <;> omega
  refine h1.reverse.congr fun a => ?_
  have key : ∀ (l s : List β), l.foldl (fun s b => bif p a b then b :: s else s) s =
      (l.filter (p a)).reverse ++ s := by
    intro l
    induction l with
    | nil => intro s; rfl
    | cons b l ih => intro s; cases hb : p a b <;> simp [ih, hb]
  rw [key]; simp

@[fun_prop] theorem append (h : PT xs) (h' : PT ys) : PT (fun a => xs a ++ ys a) := by
  have h1 : PT (fun a => (xs a).reverse.foldl (fun s b => b :: s) (ys a)) := by
    refine foldl_growth (f := fun _ s b => b :: s) h.reverse h' (by fun_prop) ?_
    obtain ⟨B, hB⟩ := h.reverse.size_le.add (.const 3)
    refine ⟨B, fun a s b hb => ?_⟩
    have h1 := size_cons_le b s
    have h2 := size_elem_le hb
    have h3 := hB a
    simp only at h3; omega
  exact h1.congr fun a => by simp

end PT
end Forest.BitLib
