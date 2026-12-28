import Proofs.BitCalc

/-!
Loops. `Calc.loop` runs a body until its own flag says stop; `Calc.iterate` runs a
body once for every symbol of a counter word. Both only ask for the body on
the states that are really reached, and these states must stay polynomially small.
-/

set_option autoImplicit false
namespace Forest.BitLib
open Bit Function

namespace Word
def nil : Word := ([] : List Bool)
def cons (b : Bool) (w : Word) : Word := List.cons b w
def tail (w : Word) : Word := List.tail w
def hd (w : Word) : Bool := List.headD w false
def isNil (w : Word) : Bool := List.isEmpty w
def reverse (w : Word) : Word := List.reverse w
def drop (k : ℕ) (w : Word) : Word := List.drop k w
/-- The unary counter of length `n`. -/
def unary (n : ℕ) : Word := List.replicate n true
def len (w : Word) : ℕ := List.length w

@[elab_as_elim] theorem ind {P : Word → Prop} (nil : P nil)
    (cons : ∀ (b : Bool) (w : Word), P w → P (w.cons b)) : ∀ w, P w
  | [] => nil
  | b :: w => cons b w (ind nil cons w)

@[simp] theorem nil_append (w : Word) : nil.append w = w := rfl
@[simp] theorem cons_append (b : Bool) (v w : Word) :
    (v.cons b).append w = (v.append w).cons b := rfl
@[simp] theorem hd_nil : nil.hd = false := rfl
@[simp] theorem hd_cons (b : Bool) (w : Word) : (w.cons b).hd = b := rfl
@[simp] theorem tail_nil : nil.tail = nil := rfl
@[simp] theorem tail_cons (b : Bool) (w : Word) : (w.cons b).tail = w := rfl
@[simp] theorem isNil_nil : nil.isNil = true := rfl
@[simp] theorem isNil_cons (b : Bool) (w : Word) : (w.cons b).isNil = false := rfl

@[simp] theorem len_nil : nil.len = 0 := rfl
@[simp] theorem len_cons (b : Bool) (w : Word) : (cons b w).len = w.len + 1 := rfl
@[simp] theorem len_tail (w : Word) : w.tail.len = w.len - 1 := List.length_tail
@[simp] theorem len_append (v w : Word) : (v.append w).len = v.len + w.len := List.length_append
@[simp] theorem len_reverse (w : Word) : w.reverse.len = w.len := List.length_reverse
@[simp] theorem len_drop (k : ℕ) (w : Word) : (w.drop k).len = w.len - k := List.length_drop
@[simp] theorem len_unary (n : ℕ) : (unary n).len = n := List.length_replicate
theorem isNil_iff (w : Word) : w.isNil = decide (w.len = 0) := by
  match w with
  | [] => rfl
  | _ :: _ => rfl
@[simp] theorem drop_zero (w : Word) : w.drop 0 = w := rfl
theorem tail_drop (k : ℕ) (w : Word) : (w.drop k).tail = w.drop (k + 1) := List.tail_drop
end Word

@[simp] theorem size_word (w : Word) : size w = w.len := rfl

variable {I J α β γ σ : Type*} [Code α] [Code β] [Code γ] [Code σ]
variable {orc : I → Option Oracle} {sz : I → ℕ}

namespace Calc
variable {u : I → α} {v : I → β}

theorem tail {v : I → Word} (h : Calc orc sz u v) : Calc orc sz u (fun i => (v i).tail) :=
  h.trans (mk h.size_out (.pop 0) (.const 1) fun i w => by
    rw [init_eq_st 0, init_eq_st 0]
    exact Run.pop.cast (by rw [st_0, st_u0]; rfl))

theorem cons {t : I → Bool} {v : I → Word} (ht : Calc orc sz u t) (h : Calc orc sz u v) :
    Calc orc sz u (fun i => (v i).cons (t i)) :=
  (ht.pair h).trans (mk (ht.pair h).size_out (.pop 0 ;; .pop 0) (.const (1 + 1)) fun i w => by
    rw [init_eq_st 0, init_eq_st 0]
    exact (Run.seq .pop .pop).cast (by simp only [st_0, st_u0]; rfl))

theorem reverse {v : I → Word} (h : Calc orc sz u v) :
    Calc orc sz u (fun i => (v i).reverse) := by
  have s1 := h.size_out
  have s2 := ((PB.const 3).mul s1).add (.const 1)
  refine h.trans (mk s1 (mov 0 1 ;; mov 1 2 ;; mov 2 0) (s2.add (s2.add s2)) fun i w => ?_)
  rw [init_eq_st 0, init_eq_st 0]
  refine .seq (Run.cast (s'' := st 0 [] (enc (v i)).reverse [] []) ((run_mov (by omega) _ _).le
    ?_) ?_) (.seq (Run.cast (s'' := st 0 [] [] (enc (v i)) []) ((run_mov (by omega) _ _).le ?_) ?_)
    (Run.cast ((run_mov (by omega) _ _).le ?_) ?_))
  · simp
  · rw [st_1 0, st_0, st_u0, st_u1 0]; simp
  · rw [st_1 0]; simp
  · rw [st_1 0, st_2 0, st_u1 0, st_u2 0]; simp
  · rw [st_2 0]
  · rw [st_2 0, st_u2 0, st_0, st_u0, List.append_nil]; rfl

theorem ones {v : I → β} (h : Calc orc sz u v) :
    Calc orc sz u (fun i => Word.unary (size (v i))) := by
  have s1 := h.size_out
  refine h.trans (mk s1 (movc 0 2 1 ;; clr 2 ;; mov 1 0)
    ((((PB.const 4).mul s1).add (.const 1)).add ((((PB.const 2).mul s1).add (.const 1)).add
      (((PB.const 3).mul s1).add (.const 1)))) fun i w => ?_)
  rw [init_eq_st 0, init_eq_st 0]
  refine .seq (Run.cast (s'' := st 0 [] (List.replicate (size (v i)) true) (enc (v i)).reverse [])
    ((run_movc (by omega) (by omega) (by omega) _ _).le ?_) ?_)
    (.seq (Run.cast (s'' := st 0 [] (List.replicate (size (v i)) true) [] [])
    ((run_clr _ _ _).le ?_) ?_) (Run.cast ((run_mov (by omega) _ _).le ?_) ?_))
  · simp
  · rw [st_1 0, st_2 0, st_0, st_u0, st_u2 0, st_u1 0]; simp
  · rw [st_2 0]; simp
  · rw [st_u2 0]
  · rw [st_1 0]; simp
  · rw [st_1 0, st_u1 0, st_0, st_u0, List.append_nil, List.reverse_replicate]; rfl

/-- Any function of the top of a word. -/
theorem top {v : I → Word} (h : Calc orc sz u v) (e f t : Bool) :
    Calc orc sz u (fun i => bif (v i).isNil then e else bif (v i).hd then t else f) := by
  have s1 := h.size_out
  refine h.trans (mk s1 (.ite 0 (.push 1 e) (.push 1 f) (.push 1 t) ;; clr 0 ;; mov 1 0)
    ((PB.const 3).add ((((PB.const 2).mul s1).add (.const 1)).add (.const 4))) fun i w => ?_)
  rw [init_eq_st 0, init_eq_st 0]
  have key : ∀ (x : Word), Run (orc i) (.ite 0 (.push 1 e) (.push 1 f) (.push 1 t))
      (st 0 (enc x) [] [] []) w 3
      (st 0 (enc x) [bif x.isNil then e else bif x.hd then t else f] [] []) w := by
    intro x
    match x with
    | [] => exact Run.iteE (st_0 ..) (Run.push.cast (by rw [st_1 0, st_u1 0]; rfl))
    | false :: x => exact Run.iteF (st_0 ..) (Run.push.cast (by rw [st_1 0, st_u1 0]; rfl))
    | true :: x => exact Run.iteT (st_0 ..) (Run.push.cast (by rw [st_1 0, st_u1 0]; rfl))
  refine .seq (key (v i)) (.seq (Run.cast (s'' := st 0 []
    [bif (v i).isNil then e else bif (v i).hd then t else f] [] []) ((run_clr _ _ _).le ?_) ?_)
    (Run.cast ((run_mov (by omega) _ _).le ?_) ?_))
  · rw [st_0]
  · rw [st_u0]
  · rw [st_1 0]; simp
  · rw [st_1 0, st_u1 0, st_u0, st_0]; simp

theorem hd {v : I → Word} (h : Calc orc sz u v) : Calc orc sz u (fun i => (v i).hd) :=
  (h.top false false true).congr fun i => by
    match v i with
    | [] => rfl
    | false :: _ => rfl
    | true :: _ => rfl

theorem isNil {v : I → Word} (h : Calc orc sz u v) : Calc orc sz u (fun i => (v i).isNil) :=
  (h.top true false false).congr fun i => by
    match v i with
    | [] => rfl
    | false :: _ => rfl
    | true :: _ => rfl

/-- Move a leading flag of the main register to register `K+1`. -/
def flagCmd (K : ℕ) : Cmd :=
  .pop 0 ;; .pop 0 ;; .ite 0 .skip (.pop 0) (.pop 0 ;; .push (K+1) true)

theorem run_flagCmd {O : Option Oracle} {K : ℕ} (b : Bool) (y : σ) (w : Bits) :
    Run O (flagCmd K) (st K (enc (b, y)) [] [] []) w 6
      (st K (enc y) (if b then [true] else []) [] []) w := by
  have e : enc (b, y) = true :: false :: b :: enc y := rfl
  have h1 : Run O (.pop 0) (st K (enc (b, y)) [] [] []) w 1
      (st K (false :: b :: enc y) [] [] []) w := Run.pop.cast (by simp [e])
  have h2 : Run O (.pop 0) (st K (false :: b :: enc y) [] [] []) w 1
      (st K (b :: enc y) [] [] []) w := Run.pop.cast (by simp)
  refine .seq h1 (.seq h2 (m := 4) ?_)
  cases b with
  | false => exact (Run.iteF (st_0 ..) (Run.pop.cast (by simp))).le (by omega)
  | true => exact (Run.iteT (st_0 ..) ((Run.seq .pop .push).cast (by simp))).le (by omega)

/-- Repeat a body until its flag is false. State `st' i k` is reached after `k` rounds,
and there are `n i` rounds. -/
theorem loop {s : I → ℕ → σ} {n : I → ℕ}
    (h0 : Calc orc sz u (fun i => (decide (0 < n i), s i 0)))
    (hs : Calc (I := {p : I × ℕ // p.2 < n p.1}) (fun p => orc p.1.1) (fun p => sz p.1.1)
      (fun p => s p.1.1 p.1.2) (fun p => (decide (p.1.2 + 1 < n p.1.1), s p.1.1 (p.1.2 + 1))))
    (hn : PB sz n) : Calc orc sz u (fun i => s i (n i)) := by
  obtain ⟨h1, a, A, h2⟩ := h0
  obtain ⟨_, c, B, h3⟩ := hs
  let K := a.bd + c.bd
  refine mk h1 (a ;; flagCmd K ;; .loop (K+1) .skip (c ;; flagCmd K))
    ((PB.budget A).add ((PB.const 6).add ((((PB.budget B).add (.const 8)).mul hn).add (.const 1))))
    fun i w => ?_
  rw [init_eq_st K (enc (s i (n i)))]
  refine .seq (h2 i w) (.seq (by rw [init_eq_st K]; exact run_flagCmd _ _ _) ?_)
  have key : ∀ m k, k + m = n i → Run (orc i) (.loop (K+1) .skip (c ;; flagCmd K))
      (st K (enc (s i k)) (if decide (k < n i) then [true] else []) [] []) w
      ((B.atSize (sz i) + 8) * m + 1) (st K (enc (s i (n i))) [] [] []) w := by
    intro m
    induction m with
    | zero =>
      intro k hk
      have : k = n i := by omega
      subst this
      simpa using Run.loopE (O := orc i) (r := K+1) (f := .skip) (t := c ;; flagCmd K)
        (s := st K (enc (s i (n i))) [] [] []) (w := w) (by simp)
    | succ m ih =>
      intro k hk
      have hlt : k < n i := by omega
      rw [show (if decide (k < n i) then [true] else []) = [true] by simp [hlt]]
      refine (Run.loopT (l := []) (by simp) (Run.seq (Run.cast ?_ rfl) (run_flagCmd _ _ _))
        (ih (k+1) (by omega))).le (n := (B.atSize (sz i) + 6) +
          ((B.atSize (sz i) + 8) * m + 1) + 2) ?_
      · rw [st_u1]
        exact ((h3 ⟨(i, k), hlt⟩ w).frame (K := K) (by omega) _ _ _)
      · ring_nf; omega
  exact key (n i) 0 (by omega)

/-- Run a body once for every symbol of a counter word `c i` of length `n i`. -/
theorem iterate {s : I → ℕ → σ} {n : I → ℕ} {c : I → Word} (hc : Calc orc sz u c)
    (hn : ∀ i, (c i).len = n i) (h0 : Calc orc sz u (fun i => s i 0))
    (hs : Calc (I := {p : I × ℕ // p.2 < n p.1}) (fun p => orc p.1.1) (fun p => sz p.1.1)
      (fun p => s p.1.1 p.1.2) (fun p => s p.1.1 (p.1.2 + 1))) :
    Calc orc sz u (fun i => s i (n i)) := by
  have hn' : PB sz n := hc.size_out.mono fun i => (hn i).ge
  let cut : I → ℕ → Word := fun i k => (c i).drop k
  have hcut : ∀ i k, (cut i k).isNil = !decide (k < n i) := by
    intro i k
    rw [Word.isNil_iff, Word.len_drop, hn i, ← decide_not]
    exact decide_eq_decide.2 (by omega)
  have flag : ∀ {J : Type _}  {orc' : J → Option Oracle} {sz' : J → ℕ} {u' : J → Word × σ}
      {f : J → Word}, Calc orc' sz' u' f → Calc orc' sz' u' (fun j => !(f j).isNil) := by
    intro J orc' sz' u' f h
    exact (h.top false true true).congr fun j => by
      match f j with
      | [] => rfl
      | false :: _ => rfl
      | true :: _ => rfl
  have flag' : ∀ {f : I → Word}, Calc orc sz u f → Calc orc sz u (fun j => !(f j).isNil) := by
    intro f h
    exact (h.top false true true).congr fun j => by
      match f j with
      | [] => rfl
      | false :: _ => rfl
      | true :: _ => rfl
  have h1 : Calc orc sz u (fun i => (decide (0 < n i), (cut i 0, s i 0))) := by
    refine ((flag' hc).pair (hc.pair h0)).congr fun i => ?_
    have := hcut i 0
    simp only [cut, Word.drop_zero] at this ⊢
    rw [this]; simp
  suffices h : Calc orc sz u (fun i => (cut i (n i), s i (n i))) from h.snd
  refine loop (s := fun i k => (cut i k, s i k)) h1 ?_ hn'
  have hsz : PB (fun p : {p : I × ℕ // p.2 < n p.1} => sz p.1.1)
      (fun p => size (cut p.1.1 p.1.2, s p.1.1 p.1.2)) := by
    refine (((PB.const 2).mul (hc.size_out.comap fun p : {p : I × ℕ // p.2 < n p.1} => p.1.1)).add
      (hs.size_in.add (.const 1))).mono fun p => ?_
    have : size (cut p.1.1 p.1.2) ≤ size (c p.1.1) := by
      simp [cut]
    rw [size_pair]
    omega
  have hid := Calc.refl (orc := fun p : {p : I × ℕ // p.2 < n p.1} => orc p.1.1) hsz
  have h2 : Calc (fun p : {p : I × ℕ // p.2 < n p.1} => orc p.1.1) (fun p => sz p.1.1)
      (fun p => (cut p.1.1 p.1.2, s p.1.1 p.1.2)) (fun p => cut p.1.1 (p.1.2 + 1)) :=
    hid.fst.tail.congr fun p => Word.tail_drop _ _
  have h3 := hid.snd
  refine ((flag h2).pair (h2.pair (h3.trans hs))).congr fun p => ?_
  rw [hcut]; simp

end Calc
end Forest.BitLib
