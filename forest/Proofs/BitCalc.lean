import Proofs.BitMacro
import Proofs.BitPoly

/-!
Uniform computation of families of words. `Calc orc sz u v` says that one fixed
command rewrites the word of `u i` to the word of `v i`, for every index `i`,
with oracle `orc i` and time at most one `Budget` at the size `sz i`. Indices may
carry an instance, an oracle, a precision or a loop counter, so promises and
size measures other than the input length need no extra machinery.
-/

set_option autoImplicit false
namespace Forest.BitLib
open Bit Function

/-- A type with a binary encoding. -/
class Code (α : Type*) where
  enc : α → Bits

export Code (enc)

abbrev size {α : Type*} [Code α] (a : α) : ℕ := (enc a).length

/-- Raw words. The encoding of a raw word is the word itself. -/
def Word := Bits

def Word.append (x y : Word) : Word := List.append x y

instance : Code Word := ⟨fun w => w⟩
instance : Code Bool := ⟨fun b => [b]⟩
instance : Code Unit := ⟨fun _ => []⟩
/-- Pairs use the framing of the project: the first component is framed. -/
instance {α β : Type*} [Code α] [Code β] : Code (α × β) := ⟨fun p => frame (enc p.1) ++ enc p.2⟩
instance {α : Type*} [Code α] {p : α → Prop} : Code {a // p a} := ⟨fun a => enc a.1⟩

theorem enc_word (w : Word) : enc w = w := rfl
@[simp] theorem enc_bool (b : Bool) : enc b = [b] := rfl
theorem enc_pair {α β : Type*} [Code α] [Code β] (a : α) (b : β) :
    enc (a, b) = frame (enc a) ++ enc b := rfl

theorem length_frame (x : Bits) : (frame x).length = 2 * x.length + 1 := by
  simp [frame]; omega

theorem size_pair {α β : Type*} [Code α] [Code β] (a : α) (b : β) :
    size (a, b) = 2 * size a + size b + 1 := by
  simp only [size, enc_pair, List.length_append, length_frame]; omega

theorem size_prod {α β : Type*} [Code α] [Code β] (p : α × β) :
    size p = 2 * size p.1 + size p.2 + 1 := size_pair p.1 p.2

@[simp] theorem size_bool (b : Bool) : size b = 1 := rfl
@[simp] theorem size_unit (b : Unit) : size b = 0 := rfl

variable {I J α β γ σ : Type*} [Code α] [Code β] [Code γ] [Code σ]
variable {orc : I → Option Oracle} {sz : I → ℕ}

def Calc (orc : I → Option Oracle) (sz : I → ℕ) (u : I → α) (v : I → β) : Prop :=
  PB sz (fun i => size (u i)) ∧ ∃ (c : Cmd) (B : Budget), ∀ i w,
    Run (orc i) c (init (enc (u i))) w (B.atSize (sz i)) (init (enc (v i))) w

namespace Calc
variable {u : I → α} {v : I → β}

theorem mk (hu : PB sz (fun i => size (u i))) (c : Cmd) {g : I → ℕ} (hg : PB sz g)
    (h : ∀ i w, Run (orc i) c (init (enc (u i))) w (g i) (init (enc (v i))) w) :
    Calc orc sz u v := by
  obtain ⟨B, hB⟩ := hg
  exact ⟨hu, c, B, fun i w => (h i w).le (hB i)⟩

theorem size_in (h : Calc orc sz u v) : PB sz (fun i => size (u i)) := h.1

theorem size_out (h : Calc orc sz u v) : PB sz (fun i => size (v i)) := by
  obtain ⟨h1, c, B, h2⟩ := h
  exact (h1.add (PB.budget B)).mono fun i => (h2 i []).init_length

/-- The same words under two types. -/
theorem recode (hu : PB sz (fun i => size (u i))) (h : ∀ i, enc (u i) = enc (v i)) :
    Calc orc sz u v :=
  mk hu .skip (PB.const 0) fun i w => by rw [h i]; exact .skip

theorem refl (hu : PB sz (fun i => size (u i))) : Calc orc sz u u := recode hu fun _ => rfl

theorem trans {v' : I → γ} (h : Calc orc sz u v) (h' : Calc orc sz v v') : Calc orc sz u v' := by
  obtain ⟨h1, c, B, h2⟩ := h
  obtain ⟨_, d, C, h3⟩ := h'
  exact mk h1 (c ;; d) ((PB.budget B).add (PB.budget C)) fun i w => .seq (h2 i w) (h3 i w)

theorem congr {v' : I → β} (h : Calc orc sz u v) (e : ∀ i, v i = v' i) : Calc orc sz u v' := by
  rwa [← funext e]

/-- Output with the same word but another type. -/
theorem out {v' : I → γ} (h : Calc orc sz u v) (e : ∀ i, enc (v i) = enc (v' i)) :
    Calc orc sz u v' := h.trans (recode h.size_out e)

/-- Restriction to, or duplication of, indices. -/
theorem comap (h : Calc orc sz u v) (φ : J → I) :
    Calc (fun j => orc (φ j)) (fun j => sz (φ j)) (fun j => u (φ j)) (fun j => v (φ j)) := by
  obtain ⟨h1, c, B, h2⟩ := h
  exact ⟨h1.comap φ, c, B, fun j w => h2 (φ j) w⟩

theorem resize {sz' : I → ℕ} (h : Calc orc sz' u v) (hs : PB sz sz') : Calc orc sz u v := by
  obtain ⟨h1, c, B, h2⟩ := h
  exact mk (h1.trans hs) c ((PB.budget B).trans hs) h2

theorem bd_le₂ (c d : Cmd) : c.bd ≤ c.bd + d.bd ∧ d.bd ≤ c.bd + d.bd := by omega

/-- Two results from the same input. -/
theorem pair {v' : I → γ} (h : Calc orc sz u v) (h' : Calc orc sz u v') :
    Calc orc sz u (fun i => (v i, v' i)) := by
  have s1 := h.size_out
  have s2 := h'.size_out
  obtain ⟨h1, c, B, h2⟩ := h
  obtain ⟨_, d, C, h3⟩ := h'
  let K := c.bd + d.bd
  refine mk h1 (mov2 0 (K+1) (K+2) ;; mov (K+1) 0 ;; c ;; mov 0 (K+1) ;; mov (K+2) 0 ;; d ;;
    movc (K+1) 0 (K+2) ;; .push 0 false ;; mov (K+2) 0)
    (g := fun i => (4 * size (u i) + 1) + ((3 * size (u i) + 1) + (B.atSize (sz i) +
      ((3 * size (v i) + 1) + ((3 * size (u i) + 1) + (C.atSize (sz i) +
      ((4 * size (v i) + 1) + (1 + (3 * size (v i) + 1)))))))))
    ?_ fun i w => ?_
  · exact (((PB.const 4).mul h1).add (.const 1)).add ((((PB.const 3).mul h1).add (.const 1)).add
      ((PB.budget B).add ((((PB.const 3).mul s1).add (.const 1)).add
      ((((PB.const 3).mul h1).add (.const 1)).add ((PB.budget C).add
      ((((PB.const 4).mul s1).add (.const 1)).add ((PB.const 1).add
      (((PB.const 3).mul s1).add (.const 1)))))))))
  · set x := enc (u i)
    set y := enc (v i)
    set z := enc (v' i)
    have e : enc (v i, v' i) = List.replicate y.length true ++ false :: (y ++ z) := by
      simp [enc_pair, frame, y, z]
    rw [init_eq_st K x, init_eq_st K, e]
    refine .seq (Run.cast (s'' := st K [] x.reverse x.reverse []) ((run_mov2 (by omega) (by omega)
      (by omega) _ _).le ?_) ?_) <| .seq (Run.cast (s'' := st K x [] x.reverse [])
      ((run_mov (by omega) _ _).le ?_) ?_) <| .seq ((h2 i w).frame (K := K) (by omega) _ _ _) <|
      .seq (Run.cast (s'' := st K [] y.reverse x.reverse []) ((run_mov (by omega) _ _).le ?_) ?_) <|
      .seq (Run.cast (s'' := st K x y.reverse [] []) ((run_mov (by omega) _ _).le ?_) ?_) <|
      .seq ((h3 i w).frame (K := K) (by omega) _ _ _) <|
      .seq (Run.cast (s'' := st K (y ++ z) [] (List.replicate y.length true) [])
        ((run_movc (by omega) (by omega) (by omega) _ _).le ?_) ?_) <|
      .seq (Run.push.cast (s'' := st K (false :: (y ++ z)) [] (List.replicate y.length true) [])
        ?_) (Run.cast ((run_mov (by omega) _ _).le ?_) ?_) <;>
      simp [size, x, y, z]

/-- Concatenation of the words of two results. -/
theorem append {v v' : I → Word} (h : Calc orc sz u v) (h' : Calc orc sz u v') :
    Calc orc sz u (fun i => (v i).append (v' i)) := by
  have s1 := h.size_out
  have s2 := h'.size_out
  obtain ⟨h1, c, B, h2⟩ := h
  obtain ⟨_, d, C, h3⟩ := h'
  let K := c.bd + d.bd
  refine mk h1 (mov2 0 (K+1) (K+2) ;; mov (K+1) 0 ;; c ;; mov 0 (K+1) ;; mov (K+2) 0 ;; d ;;
    mov (K+1) 0)
    (g := fun i => (4 * size (u i) + 1) + ((3 * size (u i) + 1) + (B.atSize (sz i) +
      ((3 * size (v i) + 1) + ((3 * size (u i) + 1) + (C.atSize (sz i) +
      (3 * size (v i) + 1)))))))
    ?_ fun i w => ?_
  · exact (((PB.const 4).mul h1).add (.const 1)).add ((((PB.const 3).mul h1).add (.const 1)).add
      ((PB.budget B).add ((((PB.const 3).mul s1).add (.const 1)).add
      ((((PB.const 3).mul h1).add (.const 1)).add ((PB.budget C).add
      (((PB.const 3).mul s1).add (.const 1)))))))
  · set x := enc (u i)
    set y := enc (v i)
    set z := enc (v' i)
    have e : enc ((v i).append (v' i)) = y ++ z := rfl
    rw [init_eq_st K x, init_eq_st K, e]
    refine .seq (Run.cast (s'' := st K [] x.reverse x.reverse []) ((run_mov2 (by omega) (by omega)
      (by omega) _ _).le ?_) ?_) <| .seq (Run.cast (s'' := st K x [] x.reverse [])
      ((run_mov (by omega) _ _).le ?_) ?_) <| .seq ((h2 i w).frame (K := K) (by omega) _ _ _) <|
      .seq (Run.cast (s'' := st K [] y.reverse x.reverse []) ((run_mov (by omega) _ _).le ?_) ?_) <|
      .seq (Run.cast (s'' := st K x y.reverse [] []) ((run_mov (by omega) _ _).le ?_) ?_) <|
      .seq ((h3 i w).frame (K := K) (by omega) _ _ _) <|
      (Run.cast ((run_mov (by omega) _ _).le ?_) ?_) <;>
      simp [size, x, y, z]

theorem fst {v : I → β × γ} (h : Calc orc sz u v) : Calc orc sz u (fun i => (v i).1) := by
  have s1 := h.size_out
  refine h.trans (mk s1 (unframe ;; clr 0 ;; mov 3 0)
    (g := fun i => 13 * size (v i) + 10 + ((2 * size (v i) + 1) + (3 * size (v i) + 1)))
    ((((PB.const 13).mul s1).add (.const 10)).add ((((PB.const 2).mul s1).add (.const 1)).add
      (((PB.const 3).mul s1).add (.const 1)))) fun i w => ?_)
  have e := size_prod (v i)
  rw [show enc (v i) = frame (enc (v i).1) ++ enc (v i).2 from rfl]
  refine .seq ((run_unframe _ _ _).le ?_) (.seq (Run.cast (s'' := st 0 [] [] []
    (enc (v i).1).reverse) ((run_clr _ _ _).le ?_) ?_) (Run.cast ((run_mov (by omega) _ _).le ?_) ?_))
  · simp only [size] at e ⊢; omega
  · simp only [size, st_0] at e ⊢; omega
  · simp
  · rw [st_3 0]; simp only [size, List.length_reverse] at e ⊢; omega
  · rw [st_3 0, st_0, st_u3 0, st_u0, init_eq_st 0]; simp

theorem snd {v : I → β × γ} (h : Calc orc sz u v) : Calc orc sz u (fun i => (v i).2) := by
  have s1 := h.size_out
  refine h.trans (mk s1 (unframe ;; clr 3)
    (g := fun i => 13 * size (v i) + 10 + (2 * size (v i) + 1))
    ((((PB.const 13).mul s1).add (.const 10)).add (((PB.const 2).mul s1).add (.const 1)))
    fun i w => ?_)
  have e := size_prod (v i)
  rw [show enc (v i) = frame (enc (v i).1) ++ enc (v i).2 from rfl]
  refine .seq ((run_unframe _ _ _).le ?_) (Run.cast ((run_clr _ _ _).le ?_) ?_)
  · simp only [size] at e ⊢; omega
  · rw [st_3 0]; simp only [size, List.length_reverse] at e ⊢; omega
  · rw [st_u3 0, init_eq_st 0]

/-- Write a fixed word. -/
def lit : Bits → Cmd
  | [] => .skip
  | b :: l => lit l ;; .push 0 b

theorem run_lit (O : Option Oracle) (l x w : Bits) :
    Run O (lit l) (init x) w l.length (init (l ++ x)) w := by
  induction l with
  | nil => exact .skip
  | cons b l ih =>
    refine .seq ih (Run.push.cast ?_)
    rw [init_eq_st 0, init_eq_st 0, st_u0, st_0]; rfl

theorem const (hu : PB sz (fun i => size (u i))) (b : β) : Calc orc sz u (fun _ => b) := by
  refine mk hu (clr 0 ;; lit (enc b))
    (((((PB.const 2).mul hu).add (.const 1))).add (.const (enc b).length)) fun i w => ?_
  refine .seq (Run.cast (s'' := init []) (run_clr _ _ _) ?_) ?_
  · rw [init_eq_st 0, init_eq_st 0, st_u0]
  · simpa using run_lit (orc i) (enc b) [] w

/-- Prefix a fixed word. -/
theorem prepend {v v' : I → Word} (h : Calc orc sz u v) (l : Bits)
    (e : ∀ i, v' i = Word.append l (v i)) : Calc orc sz u v' :=
  h.trans (mk h.size_out (lit l) (.const l.length) fun i w => by
    rw [e i]; exact run_lit _ _ _ _)

/-- Test the last answer bit and store it in register `K+1`. -/
theorem cond_aux {O : Option Oracle} {K : ℕ} {b : Bool} {r w : Bits} :
    Run O (.ite 0 .skip .skip (.push (K+1) true) ;; clr 0) (st K [b] [] r []) w 6
      (st K [] (if b then [true] else []) r []) w := by
  cases b with
  | false =>
    exact ((Run.seq (.iteF (l := []) (by simp) .skip) (run_clr 0 (st K [false] [] r []) _)).le
      (by simp)).cast (by simp)
  | true =>
    refine ((Run.seq (.iteT (l := []) (by simp) (Run.push.cast (s'' := st K [true] [true] r [])
      (by simp))) (run_clr 0 _ _)).le (by simp)).cast (by simp)

/-- Case distinction. Each branch is only needed where it is taken. -/
theorem ite_sub {t : I → Bool} {v v' : I → β} (ht : Calc orc sz u t)
    (h : Calc (I := {i // t i = true}) (fun i => orc i) (fun i => sz i) (fun i => u i)
      (fun i => v i))
    (h' : Calc (I := {i // t i = false}) (fun i => orc i) (fun i => sz i) (fun i => u i)
      (fun i => v' i)) :
    Calc orc sz u (fun i => if t i then v i else v' i) := by
  obtain ⟨h1, a, A, h2⟩ := ht
  obtain ⟨_, c, B, h3⟩ := h
  obtain ⟨_, d, C, h4⟩ := h'
  let K := a.bd + c.bd + d.bd
  refine mk h1 (mov2 0 (K+1) (K+2) ;; mov (K+1) 0 ;; a ;;
    (.ite 0 .skip .skip (.push (K+1) true) ;; clr 0) ;; mov (K+2) 0 ;;
    .ite (K+1) d d (.pop (K+1) ;; c))
    (g := fun i => (4 * size (u i) + 1) + ((3 * size (u i) + 1) + (A.atSize (sz i) +
      (6 + ((3 * size (u i) + 1) + (1 + B.atSize (sz i) + C.atSize (sz i) + 2))))))
    ?_ fun i w => ?_
  · exact (((PB.const 4).mul h1).add (.const 1)).add ((((PB.const 3).mul h1).add (.const 1)).add
      ((PB.budget A).add ((PB.const 6).add ((((PB.const 3).mul h1).add (.const 1)).add
      ((((PB.const 1).add (PB.budget B)).add (PB.budget C)).add (.const 2))))))
  · set x := enc (u i)
    rw [init_eq_st K x, init_eq_st K]
    refine .seq (Run.cast (s'' := st K [] x.reverse x.reverse []) ((run_mov2 (by omega) (by omega)
      (by omega) _ _).le ?_) ?_) <| .seq (Run.cast (s'' := st K x [] x.reverse [])
      ((run_mov (by omega) _ _).le ?_) ?_) <| .seq ((h2 i w).frame (K := K) (by omega) _ _ _) <|
      .seq cond_aux <| .seq (Run.cast (s'' := st K x (if t i then [true] else []) [] [])
        ((run_mov (by omega) _ _).le ?_) ?_) ?_
    iterate 6 simp [size, x]
    cases ht : t i with
    | false =>
      refine Run.iteE (by simp) ?_
      exact ((h4 ⟨i, ht⟩ w).frame (K := K) (by omega) _ _ _).le (by simp)
    | true =>
      refine Run.iteT (l := []) (by simp) ?_
      exact (Run.seq (Run.pop.cast (s'' := st K x [] [] []) (by simp))
        ((h3 ⟨i, ht⟩ w).frame (K := K) (by omega) _ _ _)).le (by simp)

theorem ite {t : I → Bool} {v v' : I → β} (ht : Calc orc sz u t)
    (h : Calc orc sz u v) (h' : Calc orc sz u v') :
    Calc orc sz u (fun i => if t i then v i else v' i) :=
  ht.ite_sub (h.comap Subtype.val) (h'.comap Subtype.val)

/-- One query. The question is the word of `v`. -/
theorem ask (h : Calc orc sz u v) (f : I → Oracle) (hf : ∀ i, orc i = some (f i)) :
    Calc orc sz u (fun i => f i (enc (v i))) := by
  have s1 := h.size_out
  refine h.trans (mk s1 (.ask 1 ;; clr 0 ;; mov 1 0) (g := fun i => 1 + ((2 * size (v i) + 1) + 4))
    ((PB.const 1).add ((((PB.const 2).mul s1).add (.const 1)).add (.const 4))) fun i w => ?_)
  rw [init_eq_st 0, init_eq_st 0]
  refine .seq (Run.cast (s'' := st 0 (enc (v i)) [f i (enc (v i))] [] []) (.ask (hf i)) ?_)
    (.seq (Run.cast (s'' := st 0 [] [f i (enc (v i))] [] []) ((run_clr _ _ _).le ?_) ?_)
    (Run.cast ((run_mov (by omega) _ _).le ?_) ?_))
  · rw [st_1 0, st_u1 0, st_0]
  · simp [size]
  · simp
  · rw [st_1 0]; simp
  · rw [st_1 0, st_u1 0, st_u0, st_0]; simp

end Calc
end Forest.BitLib
