import Proofs.BitList

/-!
Further list functions: options, indexing, `take`, `drop`, `flatMap`, `range`, `zip`,
`all`, `any`, sums, and conversion between raw words and lists of bits.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
namespace Forest.BitLib
open Bit Function

variable {α β γ σ : Type*} [Code α] [Code β] [Code γ] [Code σ]

instance : Code (Option β) := ⟨fun o => match o with
  | none => [false]
  | some b => true :: enc b⟩

@[simp] theorem size_none : size (none : Option β) = 1 := rfl
@[simp] theorem size_some (b : β) : size (some b) = size b + 1 := rfl

/-- The bits of a raw word, as a list encoded with `Bit.seq`. -/
def Word.toList (w : Word) : List Bool := w
/-- The raw word of a list of bits. -/
def Word.ofList (l : List Bool) : Word := l

namespace PT
variable {xs ys : α → List β}

@[fun_prop] theorem some {f : α → β} (h : PT f) : PT (fun a => some (f a)) :=
  of_enc (wcons (const true) h.word) fun a => rfl

theorem option_elim {o : α → Option β} {g : α → γ} {f : α → β → γ} (ho : PT o) (hg : PT g)
    (hf : PT (fun p : α × β => f p.1 p.2)) : PT (fun a => (o a).elim (g a) (f a)) := by
  have h1 : PT (fun a => (BitLib.word (o a)).hd) := by fun_prop
  have e : ∀ a, (BitLib.word (o a)).hd = (o a).isSome := by
    intro a; cases o a <;> rfl
  refine (Calc.ite_sub (v := fun i => (o i.2).elim (g i.2) (f i.2))
    (v' := fun i => (o i.2).elim (g i.2) (f i.2)) h1 ?_ ?_).congr fun i => by
      split <;> rfl
  · let J := {i : Option Oracle × α // (BitLib.word (o i.2)).hd = true}
    have hs : ∀ i : J, (o i.1.2).isSome = true := fun i => (e _).symm.trans i.2
    have h2 : Calc (fun i : J => i.1.1) (fun i => size i.1.2) (fun i => i.1.2)
        (fun i => (o i.1.2).get (hs i)) := by
      have h3 : PT (fun a => (BitLib.word (o a)).tail) := by fun_prop
      refine Calc.out (h3.comap (fun i : J => i.1)) fun i => ?_
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (hs i)
      simp only [hb, Option.get_some]
      rfl
    have h4 : Calc (fun i : J => i.1.1) (fun i => size i.1.2) (fun i => i.1.2)
        (fun i => i.1.2) := Calc.refl PB.self
    refine (hf.calc (h4.pair h2)).congr fun i => ?_
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (hs i)
    simp only [hb, Option.get_some, Option.elim_some]
  · refine (Calc.comap hg Subtype.val).congr fun i => ?_
    have h2 := (e i.1.2).symm.trans i.2
    simp only [Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h2
    simp only [h2, Option.elim_none]

@[fun_prop] theorem isSome {o : α → Option β} (h : PT o) : PT (fun a => (o a).isSome) := by
  have h1 : PT (fun a => (BitLib.word (o a)).hd) := by fun_prop
  exact h1.congr fun a => by cases o a <;> rfl

@[fun_prop] theorem isNone {o : α → Option β} (h : PT o) : PT (fun a => (o a).isNone) :=
  h.isSome.not.congr fun a => by cases o a <;> rfl

@[fun_prop] theorem getD {o : α → Option β} {g : α → β} (h : PT o) (hg : PT g) :
    PT (fun a => (o a).getD (g a)) :=
  (option_elim (f := fun _ b => b) h hg (by fun_prop)).congr fun a => by cases o a <;> rfl

theorem option_map {o : α → Option β} {f : α → β → γ} (ho : PT o)
    (hf : PT (fun p : α × β => f p.1 p.2)) : PT (fun a => (o a).map (f a)) :=
  (option_elim (f := fun a b => Option.some (f a b)) ho (const none) hf.some).congr fun a => by
    cases o a <;> rfl

/-! Indexing. -/

@[fun_prop] theorem drop {k : α → ℕ} (hk : PT k) (h : PT xs) :
    PT (fun a => (xs a).drop (k a)) := by
  let f : ℕ × List β → β → ℕ × List β := fun s b => if s.1 = 0 then (0, b :: s.2) else (s.1 - 1, s.2)
  have h1 : PT (fun a => (xs a).foldl f (k a, [])) := by
    refine foldl_growth (f := fun _ => f) h (by fun_prop) (by simp only [f]; fun_prop) ?_
    obtain ⟨B, hB⟩ := h.size_le.add (.const 3)
    refine ⟨B, fun a s b hb => ?_⟩
    have h1 := size_cons_le b s.2
    have h2 := size_elem_le hb
    have h3 := hB a
    have h4 := size_nat_mono (Nat.sub_le s.1 1)
    simp only at h3
    simp only [f]
    split
    · rename_i hs; rw [size_prod s, size_pair, hs]; omega
    · rw [size_prod s, size_pair]; omega
  refine h1.snd.reverse.congr fun a => ?_
  have key : ∀ (l : List β) (m : ℕ) (s : List β),
      (l.foldl f (m, s)).2 = (l.drop m).reverse ++ s := by
    intro l
    induction l with
    | nil => intro m s; simp
    | cons b l ih =>
      intro m s
      rcases m with _ | m
      · rw [List.foldl_cons, show f (0, s) b = (0, b :: s) from rfl, ih]; simp
      · rw [List.foldl_cons, show f (m + 1, s) b = (m, s) from rfl, ih]; simp
  rw [key]; simp

@[fun_prop] theorem take {k : α → ℕ} (hk : PT k) (h : PT xs) :
    PT (fun a => (xs a).take (k a)) :=
  (drop ((h.length).sub hk) h.reverse).reverse.congr fun a => by
    rw [List.drop_reverse, List.reverse_reverse]
    rcases le_total (k a) (xs a).length with h | h
    · rw [Nat.sub_sub_self h]
    · rw [Nat.sub_eq_zero_of_le h, Nat.sub_zero, List.take_length, List.take_of_length_le h]

@[fun_prop] theorem tail (h : PT xs) : PT (fun a => (xs a).tail) :=
  (drop (const 1) h).congr fun a => by simp

@[fun_prop] theorem getElem? {k : α → ℕ} (h : PT xs) (hk : PT k) :
    PT (fun a => (xs a)[k a]?) := by
  let f : Option β → β → Option β := fun o b => bif o.isSome then o else Option.some b
  have h1 : PT (fun a => ((xs a).drop (k a)).foldl f none) := by
    have hd := drop hk h
    refine foldl_growth (f := fun _ => f) hd (const none) (by simp only [f]; fun_prop) ?_
    obtain ⟨B, hB⟩ := hd.size_le
    refine ⟨B, fun a s b hb => ?_⟩
    have h2 := size_elem_le hb
    have h3 := hB a
    beta_reduce at h3
    cases s <;> simp [f]
    omega
  refine h1.congr fun a => ?_
  have key : ∀ (l : List β) (b : β), l.foldl f (Option.some b) = Option.some b := by
    intro l
    induction l with
    | nil => intro b; rfl
    | cons c l ih => intro b; exact ih b
  rw [← List.head?_drop]
  cases (xs a).drop (k a) with
  | nil => rfl
  | cons b l => exact key l b

@[fun_prop] theorem head? (h : PT xs) : PT (fun a => (xs a).head?) :=
  (h.getElem? (const 0)).congr fun a => List.head?_eq_getElem?.symm

@[fun_prop] theorem listGetD {k : α → ℕ} {g : α → β} (h : PT xs) (hk : PT k) (hg : PT g) :
    PT (fun a => (xs a).getD (k a) (g a)) :=
  ((h.getElem? hk).getD hg).congr fun a => by simp

/-! Quantifiers over lists. -/

theorem all {p : α → β → Bool} (h : PT xs) (hp : PT (fun q : α × β => p q.1 q.2)) :
    PT (fun a => (xs a).all (p a)) := by
  have h1 : PT (fun a => (xs a).foldl (fun s b => s && p a b) true) := by
    refine foldl_growth (f := fun a s b => s && p a b) h (const true) ?_ ⟨⟨0, 0⟩, by simp⟩
    have : PT (fun q : α × Bool × β => p q.1 q.2.2) :=
      hp.comp (g := fun q : α × Bool × β => (q.1, q.2.2)) (by fun_prop)
    fun_prop
  refine h1.congr fun a => ?_
  have key : ∀ (l : List β) (s : Bool), l.foldl (fun s b => s && p a b) s = (s && l.all (p a)) := by
    intro l
    induction l with
    | nil => intro s; simp
    | cons b l ih => intro s; simp [ih, Bool.and_assoc]
  rw [key]; simp

theorem any {p : α → β → Bool} (h : PT xs) (hp : PT (fun q : α × β => p q.1 q.2)) :
    PT (fun a => (xs a).any (p a)) :=
  (all (p := fun a b => !p a b) h hp.not).not.congr fun a => by simp [List.any_eq_not_all_not]

/-! Concatenation of lists of lists. -/

theorem flatMap {f : α → β → List γ} (h : PT xs) (hf : PT (fun p : α × β => f p.1 p.2)) :
    PT (fun a => (xs a).flatMap (f a)) := by
  let w : List γ → List (List γ) → List γ := fun s l => l.foldl (fun s b => b ++ s) s
  have hsize : ∀ (u v : List γ), size (u ++ v) ≤ size u + size v := by
    intro u v
    induction u with
    | nil => simp
    | cons x u ih =>
      have h1 := size_list (x :: (u ++ v))
      have h2 := size_list (x :: u)
      have h3 := size_list (u ++ v)
      have h4 := size_list u
      have h5 := size_list v
      have h6 := len_body_cons x (u ++ v)
      have h7 := len_body_cons x u
      have h8 : (BitLib.body (u ++ v)).len = (BitLib.body u).len + (BitLib.body v).len := by
        clear ih h1 h2 h3 h4 h5 h6 h7
        induction u with
        | nil => simp [body_nil]
        | cons y u ih => rw [List.cons_append, len_body_cons, len_body_cons, ih]; omega
      have h9 : ((x :: (u ++ v)).length).size ≤ (x :: u).length.size + v.length.size := by
        have e : (x :: (u ++ v)).length = (x :: u).length + v.length := by simp; omega
        rw [e]
        have h10 := natSize_add (x :: u).length v.length
        rcases Nat.eq_zero_or_pos v.length with h0 | h0
        · rw [h0]; simp
        · have := Nat.size_pos.2 h0
          have := Nat.size_pos.2 (show 0 < (x :: u).length by simp)
          omega
      rw [List.cons_append]
      omega
  have h1 : PT (fun a => (xs a).reverse.foldl (fun s b => f a b ++ s) []) := by
    refine foldl_growth (f := fun a s b => f a b ++ s) h.reverse (const []) ?_ ?_
    · have : PT (fun p : α × List γ × β => f p.1 p.2.2) :=
        hf.comp (g := fun p : α × List γ × β => (p.1, p.2.2)) (by fun_prop)
      fun_prop
    obtain ⟨F, hF⟩ := size_map h.reverse hf
    refine ⟨F, fun a s b hb => ?_⟩
    have h1 := hsize (f a b) s
    have h2 := hF a b hb
    omega
  refine h1.congr fun a => ?_
  rw [List.foldl_reverse]
  generalize xs a = l
  induction l with
  | nil => rfl
  | cons b l ih => rw [List.foldr_cons, ih, List.flatMap_cons]

@[fun_prop] theorem flatten {l : α → List (List β)} (h : PT l) : PT (fun a => (l a).flatten) :=
  (flatMap (f := fun _ x => x) h (by fun_prop)).congr fun a => List.flatMap_id

/-! Sums and products of naturals, ranges and pairings. -/

@[fun_prop] theorem natSum {l : α → List ℕ} (h : PT l) : PT (fun a => (l a).sum) := by
  have h1 : PT (fun a => (l a).foldl (fun s b => s + b) 0) := by
    refine foldl_growth (f := fun _ s b => s + b) h (const 0) (by fun_prop) ?_
    obtain ⟨B, hB⟩ := h.size_le.add (.const 2)
    refine ⟨B, fun a s b hb => ?_⟩
    have h1 := natSize_add s b
    have h2 := size_elem_le hb
    have h3 := hB a
    simp only at h3
    rw [size_nat] at h2
    rw [size_nat, size_nat]
    omega
  exact h1.congr fun a => List.sum_eq_foldl.symm

@[fun_prop] theorem natProd {l : α → List ℕ} (h : PT l) : PT (fun a => (l a).prod) := by
  have h1 : PT (fun a => (l a).foldl (fun s b => s * b) 1) := by
    refine foldl_growth (f := fun _ s b => s * b) h (const 1) (by fun_prop) ?_
    obtain ⟨B, hB⟩ := h.size_le
    refine ⟨B, fun a s b hb => ?_⟩
    have h1 := natSize_mul s b
    have h2 := size_elem_le hb
    have h3 := hB a
    beta_reduce at h3
    rw [size_nat] at h2
    rw [size_nat, size_nat]
    omega
  exact h1.congr fun a => List.prod_eq_foldl.symm

/-- The range below the length of a counter. -/
@[fun_prop] theorem range_len {w : α → Word} (h : PT w) : PT (fun a => List.range (w a).len) := by
  let f : ℕ × List ℕ → ℕ × List ℕ := fun s => (s.1 - 1, (s.1 - 1) :: s.2)
  have h1 : PT (fun a => f^[(w a).len] ((w a).len, [])) := by
    refine iterate_inv (f := fun _ => f) (fun a s => s.1 ≤ (w a).len) h (by fun_prop)
      (by simp only [f]; fun_prop) (fun a => le_rfl) (fun a s hs => (Nat.sub_le _ _).trans hs) ?_
    obtain ⟨B, hB⟩ := ((PB.const 2).mul h.len.size_le).add (.const 3)
    refine ⟨B, fun a s hs => ?_⟩
    have h1 := size_cons_le (s.1 - 1) s.2
    have h2 := size_nat_mono (Nat.sub_le s.1 1)
    have h3 := size_nat_mono hs
    have h4 := hB a
    simp only at h4
    simp only [f]
    rw [size_prod s, size_pair]
    omega
  refine h1.snd.congr fun a => ?_
  generalize (w a).len = n
  have key : ∀ k, k ≤ n → f^[k] (n, []) = (n - k, (List.range k).map (· + (n - k))) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [iterate_succ_apply', ih (by omega)]
      simp only [f, Prod.mk.injEq]
      refine ⟨by omega, ?_⟩
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      · omega
      · refine List.map_congr_left fun i _ => ?_
        simp only [comp_apply]; omega
  rw [key n le_rfl]
  simp

theorem range {n : α → ℕ} {w : α → Word} (hn : PT n) (hw : PT w) (h : ∀ a, n a ≤ (w a).len) :
    PT (fun a => List.range (n a)) :=
  (range_len (unary hn hw h)).congr fun a => by simp

/-- Indices of a list. -/
@[fun_prop] theorem range_length (h : PT xs) : PT (fun a => List.range (xs a).length) :=
  range h.length (unary_size h) fun a => by simpa using length_le_size (xs a)

@[fun_prop] theorem zip {ys : α → List γ} (h : PT xs) (h' : PT ys) :
    PT (fun a => (xs a).zip (ys a)) := by
  have h1 : PT (fun a => (List.range (xs a).length).flatMap fun i =>
      (((xs a)[i]?).elim [] fun x => ((ys a)[i]?).elim [] fun y => [(x, y)])) := by
    refine flatMap (f := fun a i => ((xs a)[i]?).elim [] fun x =>
      ((ys a)[i]?).elim [] fun y => [(x, y)]) h.range_length ?_
    refine option_elim (α := α × ℕ) (g := fun _ => [])
      (f := fun p x => ((ys p.1)[p.2]?).elim [] fun y => [(x, y)]) (by fun_prop) (const []) ?_
    exact option_elim (α := (α × ℕ) × β) (o := fun p => (ys p.1.1)[p.1.2]?) (g := fun _ => [])
      (f := fun p y => [(p.2, y)]) (by fun_prop) (const []) (by fun_prop)
  refine h1.congr fun a => ?_
  generalize xs a = u
  generalize ys a = v
  induction u generalizing v with
  | nil => simp
  | cons x u ih =>
    cases v with
    | nil =>
      simp only [List.getElem?_nil, Option.elim_none, List.zip_nil_right, List.flatMap_eq_nil_iff]
      intro i _; cases (x :: u)[i]? <;> rfl
    | cons y v =>
      rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
        List.zip_cons_cons, ← ih v]
      simp

/-! Raw words as lists of bits. -/

@[fun_prop] theorem toList {w : α → Word} (h : PT w) : PT (fun a => (w a).toList) := by
  have h1 : PT (fun a => Word.foldl (fun (s : List Bool) b => b :: s) [] (w a).reverse) :=
    wfoldl_growth (f := fun _ (s : List Bool) b => b :: s) h.wreverse (const []) (by fun_prop)
      ⟨⟨4, 0⟩, fun a s b => by
        have := size_cons_le b s
        simp only [size_bool, Budget.atSize, pow_zero] at this ⊢; omega⟩
  refine h1.congr fun a => ?_
  rw [BitLib.foldl_reverse]
  exact List.foldr_cons_nil

/-- The raw word of a list of bits. -/
@[fun_prop] theorem ofList {l : α → List Bool} (h : PT l) : PT (fun a => Word.ofList (l a)) := by
  have h1 : PT (fun a => (l a).reverse.foldl (fun (s : Word) b => s.cons b) Word.nil) :=
    foldl_growth (f := fun _ (s : Word) b => s.cons b) h.reverse (const _) (by fun_prop)
      ⟨⟨0, 0⟩, fun a s b _ => by simp [Budget.atSize]⟩
  refine h1.congr fun a => ?_
  rw [List.foldl_reverse]
  exact List.foldr_cons_nil

end PT
end Forest.BitLib
