import Endpoint.ExploreTests

/-! # Encoding the ordered discovery tree

Read parent blocks in order of discovery. An end symbol closes the
current parent. An addition records the stage and the number of its
children minus one, since failed stages are omitted.
-/

namespace Endpoint.Explore

inductive Stage
  | direct
  | large
  | bin (index : ℕ)
  deriving DecidableEq

inductive Event
  | finish
  | add (stage : Stage) (extra : ℕ)
  deriving DecidableEq

namespace Event

def unary (n : ℕ) (x : List Bool) := List.replicate n false ++ true :: x

private theorem unary_cancel {n m : ℕ} {x y : List Bool}
    (h : unary n x = unary m y) : n = m ∧ x = y := by
  induction n generalizing m with
  | zero => cases m <;> simp_all [unary, List.replicate_succ]
  | succ n ih =>
    cases m with
    | zero => simp [unary, List.replicate_succ] at h
    | succ m =>
      have hm : unary n x = unary m y := by
        simpa [unary, List.replicate_succ] using h
      exact ⟨congrArg Nat.succ (ih hm).1, (ih hm).2⟩

def bits : Event → List Bool
  | finish => [false]
  | add .direct n => true :: false :: false :: unary n []
  | add .large n => true :: false :: true :: unary n []
  | add (.bin ℓ) n => true :: true :: unary ℓ (unary n [])

@[simp] theorem unary_append (n : ℕ) (x y : List Bool) :
    unary n x ++ y = unary n (x ++ y) := by simp [unary]

private theorem bits_cancel {a b : Event} {x y : List Bool}
    (h : a.bits ++ x = b.bits ++ y) : a = b ∧ x = y := by
  cases a with
  | finish =>
    cases b with
    | finish => simpa [bits] using h
    | add t _ => cases t <;> simp [bits] at h
  | add s n =>
    cases b with
    | finish => cases s <;> simp [bits] at h
    | add t m =>
      cases s <;> cases t <;> simp [bits] at *
      all_goals first
        | exact unary_cancel h
        | exact ⟨⟨(unary_cancel h).1, (unary_cancel (unary_cancel h).2).1⟩,
            (unary_cancel (unary_cancel h).2).2⟩

def word (p : List Event) := p.flatMap bits

theorem word_injective : Function.Injective word := by
  intro p
  induction p with
  | nil =>
    rintro (_ | ⟨h,t⟩) he
    · rfl
    · cases h with
      | finish => simp [word, bits] at he
      | add s _ => cases s <;> simp [word, bits] at he
  | cons a p ih =>
    rintro (_ | ⟨b,t⟩) he
    · cases a with
      | finish => simp [word, bits] at he
      | add s _ => cases s <;> simp [word, bits] at he
    obtain ⟨e,h⟩ := bits_cancel (a := a) (b := b) (x := word p) (y := word t) he
    exact congrArg₂ List.cons e (ih h)

@[simp] theorem word_append (p t : List Event) : word (p ++ t) = word p ++ word t := by
  simp [word]

def pad (n : ℕ) (p : List Event) := unary (6*n - ((word p).length + 1)) (word p)

def code (n : ℕ) (p : List Event) (k : Fin (6*n)) := (pad n p)[k.val]?.getD false

theorem length_pad {p : List Event} {n : ℕ} (h : (word p).length < 6*n) :
    (pad n p).length = 6*n := by
  simp only [pad, unary, List.length_append, List.length_replicate, List.length_cons]
  omega

/-- The initial unary word of padding separates the length from the data. -/
theorem code_cancel {p t : List Event} {n : ℕ}
    (hp : (word p).length < 6*n) (ht : (word t).length < 6*n)
    (h : code n p = code n t) : p = t := by
  have hpad : pad n p = pad n t := by
    apply List.ext_getElem
    · rw [length_pad hp, length_pad ht]
    intro k hk hk'
    have hkn : k < 6*n := by rwa [length_pad hp] at hk
    simpa only [code, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk',
      Option.getD_some] using congrFun h ⟨k, hkn⟩
  exact word_injective (unary_cancel hpad).2

end Event

end Endpoint.Explore
