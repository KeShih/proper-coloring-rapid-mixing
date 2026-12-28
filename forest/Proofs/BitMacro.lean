import Proofs.BitCmd

/-!
Straight-line and loop building blocks, on states with a main register 0 and
three scratch registers `K+1, K+2, K+3`.
-/

set_option autoImplicit false
namespace Forest.BitLib
open Bit Function

variable {O : Option Oracle}

theorem Run.cast {c : Cmd} {s w n s' w' s''} (h : Run O c s w n s' w') (e : s' = s'') :
    Run O c s w n s'' w' := e ▸ h

theorem Run.le {c : Cmd} {s w n m s' w'} (h : Run O c s w n s' w') (e : n ≤ m) :
    Run O c s w m s' w' := .weaken h e

/-- Main register `x`, scratch registers `a b d`, everything else empty. -/
def st (K : ℕ) (x a b d : Bits) : Regs := fun i =>
  if i = 0 then x else if i = K + 1 then a else if i = K + 2 then b
  else if i = K + 3 then d else []

section
variable (K : ℕ) (x a b d y : Bits)

@[simp] theorem st_0 : st K x a b d 0 = x := by simp [st]
@[simp] theorem st_1 : st K x a b d (K + 1) = a := by simp [st]
@[simp] theorem st_2 : st K x a b d (K + 2) = b := by simp [st]
@[simp] theorem st_3 : st K x a b d (K + 3) = d := by simp [st]

@[simp] theorem st_u0 : update (st K x a b d) 0 y = st K y a b d := by
  funext i; by_cases h : i = 0
  · subst h; simp
  · simp [st, h]
@[simp] theorem st_u1 : update (st K x a b d) (K + 1) y = st K x y b d := by
  funext i; by_cases h : i = K + 1
  · subst h; simp
  · simp [st, h]
@[simp] theorem st_u2 : update (st K x a b d) (K + 2) y = st K x a y d := by
  funext i; by_cases h : i = K + 2
  · subst h; simp
  · simp [st, h]
@[simp] theorem st_u3 : update (st K x a b d) (K + 3) y = st K x a b y := by
  funext i; by_cases h : i = K + 3
  · subst h; simp
  · simp [st, h]

theorem init_eq_st : init x = st K x [] [] [] := by
  funext i; simp [init, st]

end

/-- A command on the main register runs unchanged beside occupied scratch registers. -/
theorem Run.frame {c : Cmd} {x y w n w'} (h : Run O c (init x) w n (init y) w') {K : ℕ}
    (hK : c.bd ≤ K) (a b d : Bits) : Run O c (st K x a b d) w n (st K y a b d) w' := by
  have key : ∀ z, BitLib.merge (K + 1) (init z) (st K x a b d) = st K z a b d := by
    intro z; funext i
    by_cases h0 : i = 0
    · subst h0; simp [BitLib.merge, init]
    · by_cases hi : i < K + 1
      · simp [BitLib.merge, hi, init, h0, st, show i ≠ K + 1 by omega, show i ≠ K + 2 by omega,
          show i ≠ K + 3 by omega]
      · simp [BitLib.merge, hi, st, h0]
  have := h.merge (K := K + 1) (by omega) (by omega) (st K x a b d)
  rwa [key, key] at this

/-- A loop whose body acts on a parameter `x` and leaves the loop register alone. -/
theorem run_loop {σ : Type*} {r : ℕ} {f t : Cmd} (φ : σ → Bits → Regs) (g : σ → Bool → σ)
    (N : ℕ) (w : Bits) (h1 : ∀ x l, φ x l r = l) (h2 : ∀ x l l', update (φ x l) r l' = φ x l')
    (hf : ∀ x l, Run O f (φ x l) w N (φ (g x false) l) w)
    (ht : ∀ x l, Run O t (φ x l) w N (φ (g x true) l) w) :
    ∀ (l : Bits) (x : σ),
      Run O (.loop r f t) (φ x l) w ((N + 2) * l.length + 1) (φ (l.foldl g x) []) w := by
  intro l
  induction l with
  | nil => intro x; exact (Run.loopE (h1 x [])).le (by simp)
  | cons b l ih =>
    intro x
    cases b with
    | false =>
      refine (Run.loopF (h1 x _) (by rw [h2]; exact hf x l) (ih _)).le ?_
      simp only [List.length_cons]; ring_nf; omega
    | true =>
      refine (Run.loopT (h1 x _) (by rw [h2]; exact ht x l) (ih _)).le ?_
      simp only [List.length_cons]; ring_nf; omega

/-- Move register `a` onto `b`, in reverse. -/
def mov (a b : ℕ) : Cmd := .loop a (.push b false) (.push b true)
/-- Move `a` onto both `b` and `c`, in reverse. -/
def mov2 (a b c : ℕ) : Cmd :=
  .loop a (.push b false ;; .push c false) (.push b true ;; .push c true)
/-- Move `a` onto `b` in reverse and count its length on `c`. -/
def movc (a b c : ℕ) : Cmd :=
  .loop a (.push b false ;; .push c true) (.push b true ;; .push c true)
def clr (a : ℕ) : Cmd := .loop a .skip .skip

theorem foldl_cons_eq (l : Bits) : ∀ x : Bits,
    l.foldl (fun x b => b :: x) x = l.reverse ++ x := by
  induction l with
  | nil => intro x; rfl
  | cons b l ih => intro x; simp [ih]

theorem foldl_cons2_eq (l : Bits) : ∀ x : Bits × Bits,
    l.foldl (fun x b => (b :: x.1, b :: x.2)) x = (l.reverse ++ x.1, l.reverse ++ x.2) := by
  induction l with
  | nil => intro x; rfl
  | cons b l ih => intro x; simp [ih]

theorem foldl_consc_eq (l : Bits) : ∀ x : Bits × Bits,
    l.foldl (fun x b => (b :: x.1, true :: x.2)) x =
      (l.reverse ++ x.1, List.replicate l.length true ++ x.2) := by
  induction l with
  | nil => intro x; rfl
  | cons b l ih =>
    intro x
    simp only [List.foldl_cons, ih, List.length_cons, List.reverse_cons, List.append_assoc,
      List.replicate_succ', List.cons_append, List.nil_append]

theorem run_mov {a b : ℕ} (hab : a ≠ b) (s : Regs) (w : Bits) :
    Run O (mov a b) s w (3 * (s a).length + 1)
      (update (update s a []) b ((s a).reverse ++ s b)) w := by
  have h := run_loop (O := O) (r := a) (f := .push b false) (t := .push b true)
    (fun x l => update (update s a l) b x) (fun x b => b :: x) 1 w
    (by intro x l; simp [hab]) (by intro x l l'; rw [update_comm hab.symm]; simp)
    (by intro x l; exact Run.push.cast (by simp))
    (by intro x l; exact Run.push.cast (by simp)) (s a) (s b)
  simp only [update_eq_self] at h
  rw [foldl_cons_eq] at h
  exact h

theorem run_clr (a : ℕ) (s : Regs) (w : Bits) :
    Run O (clr a) s w (2 * (s a).length + 1) (update s a []) w := by
  have h := run_loop (O := O) (r := a) (f := .skip) (t := .skip)
    (fun (_ : Unit) l => update s a l) (fun x _ => x) 0 w
    (by intro x l; simp) (by intro x l l'; simp)
    (by intro x l; exact .skip) (by intro x l; exact .skip) (s a) ()
  simp only [update_eq_self, Nat.zero_add] at h
  exact h

theorem run_mov2 {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (s : Regs) (w : Bits) :
    Run O (mov2 a b c) s w (4 * (s a).length + 1)
      (update (update (update s a []) b ((s a).reverse ++ s b)) c ((s a).reverse ++ s c)) w := by
  have h := run_loop (O := O) (r := a) (f := .push b false ;; .push c false)
    (t := .push b true ;; .push c true)
    (fun (x : Bits × Bits) l => update (update (update s a l) b x.1) c x.2)
    (fun x b => (b :: x.1, b :: x.2)) (1 + 1) w
    (by intro x l; simp [hab, hac])
    (by intro x l l'; rw [update_comm hac.symm, update_comm hab.symm]; simp)
    (by intro x l; refine (Run.seq .push .push).cast ?_
        simp only [update_self, update_of_ne hbc, update_of_ne hbc.symm]
        rw [update_comm hbc.symm]; simp)
    (by intro x l; refine (Run.seq .push .push).cast ?_
        simp only [update_self, update_of_ne hbc, update_of_ne hbc.symm]
        rw [update_comm hbc.symm]; simp) (s a) (s b, s c)
  simp only [update_eq_self] at h
  rw [foldl_cons2_eq] at h
  exact h

theorem run_movc {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (s : Regs) (w : Bits) :
    Run O (movc a b c) s w (4 * (s a).length + 1)
      (update (update (update s a []) b ((s a).reverse ++ s b)) c
        (List.replicate (s a).length true ++ s c)) w := by
  have h := run_loop (O := O) (r := a) (f := .push b false ;; .push c true)
    (t := .push b true ;; .push c true)
    (fun (x : Bits × Bits) l => update (update (update s a l) b x.1) c x.2)
    (fun x b => (b :: x.1, true :: x.2)) (1 + 1) w
    (by intro x l; simp [hab, hac])
    (by intro x l l'; rw [update_comm hac.symm, update_comm hab.symm]; simp)
    (by intro x l; refine (Run.seq .push .push).cast ?_
        simp only [update_self, update_of_ne hbc, update_of_ne hbc.symm]
        rw [update_comm hbc.symm]; simp)
    (by intro x l; refine (Run.seq .push .push).cast ?_
        simp only [update_self, update_of_ne hbc, update_of_ne hbc.symm]
        rw [update_comm hbc.symm]; simp) (s a) (s b, s c)
  simp only [update_eq_self] at h
  rw [foldl_consc_eq] at h
  exact h

/-- Remove the header of `frame x ++ y` and store the reverse of `x` in register 3. -/
def unframe : Cmd :=
  .push 1 true ;;
  .loop 1 .skip (.ite 0 .skip (.pop 0) (.pop 0 ;; .push 2 true ;; .push 1 true)) ;;
  .loop 2 .skip (.ite 0 .skip (.pop 0 ;; .push 3 false) (.pop 0 ;; .push 3 true))

theorem run_unframe (x y w : Bits) :
    Run O unframe (init (frame x ++ y)) w (13 * x.length + 10) (st 0 y [] [] x.reverse) w := by
  have hA : ∀ (n : ℕ) (z m : Bits),
      Run O (.loop 1 .skip (.ite 0 .skip (.pop 0) (.pop 0 ;; .push 2 true ;; .push 1 true)))
        (st 0 (List.replicate n true ++ false :: z) [true] m []) w (7 * n + 8)
        (st 0 z [] (List.replicate n true ++ m) []) w := by
    intro n z
    induction n with
    | zero =>
      intro m
      refine (Run.loopT (l := []) (st_1 ..) (Run.iteF (l := z) ?_ .pop) (.loopE ?_)).le
        (by omega) |>.cast ?_
      · rw [st_u1 0]; simp
      · rw [st_u1 0, st_u0, st_1 0]
      · rw [st_u1 0, st_u0]; simp
    | succ n ih =>
      intro m
      refine (Run.loopT (l := []) (st_1 ..) (Run.iteT
        (l := List.replicate n true ++ false :: z) ?_ (.seq .pop (.seq .push .push)))
        (n := 3 + 2) (m := 7 * n + 8) (s'' := st 0 z [] (List.replicate (n+1) true ++ m) []) ?_).le
        (by omega)
      · rw [st_u1 0]; simp [List.replicate_succ]
      · have := ih (true :: m)
        have e : List.replicate n true ++ true :: m = List.replicate (n + 1) true ++ m := by
          rw [List.replicate_succ']; simp
        rw [st_u1 0, st_u0, st_2 0, st_u2 0, st_1 0, st_u1 0, st_0, List.replicate_succ,
          List.cons_append, List.tail_cons]
        rwa [e] at this
  have hB : ∀ (x d : Bits),
      Run O (.loop 2 .skip (.ite 0 .skip (.pop 0 ;; .push 3 false) (.pop 0 ;; .push 3 true)))
        (st 0 (x ++ y) [] (List.replicate x.length true) d) w (6 * x.length + 1)
        (st 0 y [] [] (x.reverse ++ d)) w := by
    intro x
    induction x with
    | nil => intro d; exact Run.loopE (st_2 ..)
    | cons b x ih =>
      intro d
      have h2 : st 0 (b :: x ++ y) [] (List.replicate (b :: x).length true) d 2 =
          true :: List.replicate x.length true := by
        rw [st_2 0]; simp [List.replicate_succ]
      cases b with
      | false =>
        refine (Run.loopT h2 (Run.iteF (l := x ++ y) ?_ (.seq .pop .push)) (n := 2 + 2)
          (m := 6 * x.length + 1) ?_).le (by simp only [List.length_cons]; omega)
        · rw [st_u2 0]; simp
        · rw [st_u2 0, st_u0, st_3 0, st_u3 0, st_0]
          simpa using ih (false :: d)
      | true =>
        refine (Run.loopT h2 (Run.iteT (l := x ++ y) ?_ (.seq .pop .push)) (n := 2 + 2)
          (m := 6 * x.length + 1) ?_).le (by simp only [List.length_cons]; omega)
        · rw [st_u2 0]; simp
        · rw [st_u2 0, st_u0, st_3 0, st_u3 0, st_0]
          simpa using ih (true :: d)
  have h1 : Run O (.push 1 true) (init (frame x ++ y)) w 1
      (st 0 (List.replicate x.length true ++ false :: (x ++ y)) [true] [] []) w := by
    rw [init_eq_st 0]
    exact Run.push.cast (by rw [st_1 0, st_u1 0]; simp [Bit.frame])
  exact ((Run.seq h1 (.seq (hA _ _ _) (Run.cast (s'' := st 0 y [] [] x.reverse)
    (by simpa using hB x []) rfl))).le (by omega)).cast rfl

end Forest.BitLib
