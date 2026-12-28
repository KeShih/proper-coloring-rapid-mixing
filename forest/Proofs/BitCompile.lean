import Proofs.BitCmd

/-!
Compiler from structured commands to `Program`. A command becomes a flat list of
instructions with absolute addresses. The main result is `Run.program`.
-/

set_option autoImplicit false
namespace Forest.BitLib
open Bit Function

/-- Flat instructions. Jump targets are absolute addresses. -/
inductive Ins where
  | edit (r : ℕ) (e : Edit)
  | br (r : ℕ) (e : Edit) (x y z : ℕ)
  | coin (r : ℕ)
  | ask (r : ℕ)

def pick (o : Option Bool) (x y z : ℕ) : ℕ :=
  match o with
  | none => x
  | some false => y
  | some true => z

section Machine
variable (K : ℕ) (prog : List Ins)

def addr (p : ℕ) : Fin (prog.length + 1) := ⟨min p prog.length, by omega⟩

def mv (r : ℕ) (e : Edit) (p : ℕ) : Move prog.length K :=
  ⟨addr prog p, fun i => if (i : ℕ) = r then e else .keep⟩

def tops (f : Fin (K + 1) → Option Bool) (r : ℕ) : Option Bool :=
  if h : r < K + 1 then f ⟨r, h⟩ else none

def machine : Program where
  states := prog.length
  extraStacks := K
  table pc f :=
    match prog[(pc : ℕ)]? with
    | none => .halt
    | some (.edit r e) => .step (mv K prog r e (pc + 1))
    | some (.br r e x y z) => .step (mv K prog r e (pick (tops K f r) x y z))
    | some (.coin r) => .coin fun b => mv K prog r (.push b) (pc + 1)
    | some (.ask r) => .ask fun b => mv K prog r (.push b) (pc + 1)

def conf (p : ℕ) (s : Regs) : (machine K prog).State :=
  ⟨addr prog p, fun i => s i⟩

variable {K prog}

theorem addr_val {p : ℕ} {i : Ins} (h : prog[p]? = some i) : (addr prog p : ℕ) = p := by
  have := (List.getElem?_eq_some_iff.1 h).1
  simp only [addr]; omega

theorem conf_advance (p q r : ℕ) (e : Edit) (s : Regs) :
    (conf K prog p s).advance (mv K prog r e q) = conf K prog q (update s r (e.apply (s r))) := by
  simp only [conf, Program.State.advance, mv]
  congr 1
  funext i
  by_cases h : (i : ℕ) = r
  · subst h; simp
  · simp [h, Edit.apply]

variable {O : Option Oracle}

theorem exec_edit {p r : ℕ} {e : Edit} (h : prog[p]? = some (.edit r e)) (t : ℕ) (s : Regs)
    (w : Bits) : (machine K prog).exec O (t + 1) (conf K prog p s) w =
      (machine K prog).exec O t (conf K prog (p + 1) (update s r (e.apply (s r)))) w := by
  rw [Program.exec]
  simp only [machine, conf, addr_val h, h]
  exact congrArg (fun z => (machine K prog).exec O t z w) (conf_advance p (p + 1) r e s)

theorem exec_br {p r x y z : ℕ} {e : Edit} (h : prog[p]? = some (.br r e x y z)) (hr : r < K + 1)
    (t : ℕ) (s : Regs) (w : Bits) : (machine K prog).exec O (t + 1) (conf K prog p s) w =
      (machine K prog).exec O t (conf K prog (pick (s r).head? x y z)
        (update s r (e.apply (s r)))) w := by
  rw [Program.exec]
  simp only [machine, conf, addr_val h, h, tops, hr, dif_pos]
  exact congrArg (fun z => (machine K prog).exec O t z w) (conf_advance p _ r e s)

theorem exec_coin {p r : ℕ} (h : prog[p]? = some (.coin r)) (t : ℕ) (s : Regs) (b : Bool)
    (w : Bits) : (machine K prog).exec O (t + 1) (conf K prog p s) (b :: w) =
      (machine K prog).exec O t (conf K prog (p + 1) (update s r (b :: s r))) w := by
  rw [Program.exec]
  simp only [machine, conf, addr_val h, h]
  exact congrArg (fun z => (machine K prog).exec O t z w) (conf_advance p (p + 1) r (.push b) s)

theorem exec_ask {p r : ℕ} {f : Oracle} (h : prog[p]? = some (.ask r)) (t : ℕ) (s : Regs)
    (w : Bits) : (machine K prog).exec (some f) (t + 1) (conf K prog p s) w =
      (machine K prog).exec (some f) t (conf K prog (p + 1) (update s r (f (s 0) :: s r))) w := by
  rw [Program.exec]
  simp only [machine, conf, addr_val h, h]
  exact congrArg (fun z => (machine K prog).exec (some f) t z w)
    (conf_advance p (p + 1) r (.push (f (s 0))) s)

theorem exec_halt {p : ℕ} (h : prog.length ≤ p) (t : ℕ) (s : Regs) (w : Bits) :
    (machine K prog).exec O (t + 1) (conf K prog p s) w = some (s 0) := by
  rw [Program.exec]
  have : prog[((addr prog p : Fin _) : ℕ)]? = none := by
    simp only [addr]; exact List.getElem?_eq_none (by omega)
  simp only [machine, conf, this, Fin.val_zero]

end Machine

theorem exec_mono {P : Program} {O : Option Oracle} {out : Bits} :
    ∀ {t t' : ℕ} {x : P.State} {w : Bits}, t ≤ t' → P.exec O t x w = some out →
      P.exec O t' x w = some out := by
  intro t
  induction t with
  | zero => intro t' x w _ h; simp [Program.exec] at h
  | succ t ih =>
    intro t' x w hle h
    obtain ⟨t', rfl⟩ : ∃ m, t' = m + 1 := ⟨t' - 1, by omega⟩
    have hle : t ≤ t' := by omega
    rw [Program.exec] at h ⊢
    split at h
    · exact h
    · exact ih hle h
    · split at h
      · simp at h
      · exact ih hle h
    · split at h
      · simp at h
      · exact ih hle h

/-- Length of the compiled code. -/
def Cmd.len : Cmd → ℕ
  | .skip => 0
  | .push _ _ => 1
  | .pop _ => 1
  | .seq c d => c.len + d.len
  | .ite _ e f t => e.len + f.len + t.len + 3
  | .loop _ f t => f.len + t.len + 3
  | .coin _ => 1
  | .ask _ => 1

abbrev jmp (p : ℕ) : Ins := .br 0 .keep p p p

/-- Code for a command, to be placed at address `p`. -/
def Cmd.code : ℕ → Cmd → List Ins
  | _, .skip => []
  | _, .push r b => [.edit r (.push b)]
  | _, .pop r => [.edit r .pop]
  | p, .seq c d => c.code p ++ d.code (p + c.len)
  | p, .ite r e f t =>
    .br r .keep (p + 1) (p + 1 + e.len + 1) (p + 1 + e.len + 1 + f.len + 1) ::
      (e.code (p + 1) ++ (jmp (p + 1 + e.len + 1 + f.len + 1 + t.len) ::
        (f.code (p + 1 + e.len + 1) ++ (jmp (p + 1 + e.len + 1 + f.len + 1 + t.len) ::
          t.code (p + 1 + e.len + 1 + f.len + 1)))))
  | p, .loop r f t =>
    .br r .pop (p + 1 + f.len + 1 + t.len + 1) (p + 1) (p + 1 + f.len + 1) ::
      (f.code (p + 1) ++ (jmp p :: (t.code (p + 1 + f.len + 1) ++ [jmp p])))
  | _, .coin r => [.coin r]
  | _, .ask r => [.ask r]

theorem Cmd.length_code (c : Cmd) : ∀ p, (c.code p).length = c.len := by
  induction c with
  | skip | push | pop | coin | ask => intro p; rfl
  | seq c d ih ih' => intro p; simp [code, len, ih, ih']
  | ite r e f t ih ih' ih'' => intro p; simp [code, len, ih, ih', ih'']; omega
  | loop r f t ih ih' => intro p; simp [code, len, ih, ih']; omega

/-- `code` occurs in `prog` at address `p`. -/
def At (prog : List Ins) (p : ℕ) (code : List Ins) : Prop :=
  ∃ pre post, prog = pre ++ code ++ post ∧ pre.length = p

variable {prog : List Ins}

theorem At.left {p : ℕ} {a b : List Ins} (h : At prog p (a ++ b)) : At prog p a := by
  obtain ⟨pre, post, e, hp⟩ := h
  exact ⟨pre, b ++ post, by simp [e], hp⟩

theorem At.right {p : ℕ} {a b : List Ins} (h : At prog p (a ++ b)) :
    At prog (p + a.length) b := by
  obtain ⟨pre, post, e, hp⟩ := h
  exact ⟨pre ++ a, post, by simp [e], by simp [hp]⟩

theorem At.head {p : ℕ} {i : Ins} {l : List Ins} (h : At prog p (i :: l)) :
    prog[p]? = some i := by
  obtain ⟨pre, post, e, hp⟩ := h
  subst hp; simp [e]

theorem At.tail {p : ℕ} {i : Ins} {l : List Ins} (h : At prog p (i :: l)) :
    At prog (p + 1) l := At.right (a := [i]) h

variable {O : Option Oracle} {K : ℕ}

theorem exec_jmp {p q : ℕ} (h : prog[p]? = some (jmp q)) (t : ℕ) (s : Regs) (w : Bits) :
    (machine K prog).exec O (t + 1) (conf K prog p s) w =
      (machine K prog).exec O t (conf K prog q s) w := by
  rw [exec_br h (by omega)]
  have : pick (s 0).head? q q q = q := by
    unfold pick; split <;> rfl
  rw [this]
  simp [Edit.apply]

/-- Correctness of the compiled code, by simulation. -/
theorem Run.exec {c : Cmd} {s w n s' w'} (h : Run O c s w n s' w') :
    ∀ {p : ℕ}, c.bd ≤ K + 1 → At prog p (c.code p) → ∀ {t : ℕ} {out : Bits},
      (machine K prog).exec O t (conf K prog (p + c.len) s') w' = some out →
      (machine K prog).exec O (t + n) (conf K prog p s) w = some out := by
  induction h with
  | skip => intro p _ _ t out h; exact h
  | push => intro p _ hc t out h; rw [exec_edit hc.head]; exact h
  | pop => intro p _ hc t out h; rw [exec_edit hc.head]; exact h
  | @seq c d s w n s' w' m s'' w'' _ _ ih ih' =>
    intro p hK hc t out h
    simp only [Cmd.bd, max_le_iff] at hK
    have h2 := hc.right
    rw [Cmd.length_code] at h2
    simp only [Cmd.len, ← Nat.add_assoc] at h
    have := ih hK.1 hc.left (ih' hK.2 h2 h)
    rwa [show t + (n + m) = t + m + n by omega]
  | @iteE r e f t s w n s' w' hr _ ih =>
    intro p hK hc k out h
    simp only [Cmd.bd, max_le_iff] at hK
    have h1 := hc.tail
    have h2 := h1.right
    rw [Cmd.length_code] at h2
    rw [show k + (n + 2) = k + 1 + n + 1 by omega, exec_br hc.head (by omega), hr]
    simp only [pick, List.head?_nil, Edit.apply]
    rw [← hr, update_eq_self]
    refine ih hK.2.1 h1.left ?_
    rw [exec_jmp h2.head]
    convert h using 2
    simp only [Cmd.len]; congr 1; omega
  | @iteF r e f t s w n s' w' l hr _ ih =>
    intro p hK hc k out h
    simp only [Cmd.bd, max_le_iff] at hK
    have h1 := hc.tail
    have h2 := h1.right
    rw [Cmd.length_code] at h2
    have h3 := h2.tail
    have h4 := h3.right
    rw [Cmd.length_code] at h4
    rw [show k + (n + 2) = k + 1 + n + 1 by omega, exec_br hc.head (by omega), hr]
    simp only [pick, List.head?_cons, Edit.apply]
    rw [← hr, update_eq_self]
    refine ih hK.2.2.1 h3.left ?_
    rw [exec_jmp h4.head]
    convert h using 2
    simp only [Cmd.len]; congr 1; omega
  | @iteT r e f t s w n s' w' l hr _ ih =>
    intro p hK hc k out h
    simp only [Cmd.bd, max_le_iff] at hK
    have h1 := hc.tail
    have h2 := h1.right
    rw [Cmd.length_code] at h2
    have h3 := h2.tail
    have h4 := h3.right
    rw [Cmd.length_code] at h4
    rw [show k + (n + 2) = k + 1 + n + 1 by omega, exec_br hc.head (by omega), hr]
    simp only [pick, List.head?_cons, Edit.apply]
    rw [← hr, update_eq_self]
    refine ih hK.2.2.2 h4.tail (exec_mono (Nat.le_succ k) ?_)
    convert h using 2
    simp only [Cmd.len]; congr 1; omega
  | @loopE r f t s w hr =>
    intro p hK hc k out h
    simp only [Cmd.bd, max_le_iff] at hK
    rw [exec_br hc.head (by omega), hr]
    simp only [pick, List.head?_nil, Edit.apply, List.tail_nil]
    rw [← hr, update_eq_self]
    convert h using 2
    simp only [Cmd.len]; congr 1; omega
  | @loopF r f t s w l n s' w' m s'' w'' hr _ _ ih ih' =>
    intro p hK hc k out h
    have hK' := hK
    simp only [Cmd.bd, max_le_iff] at hK
    have h1 := hc.tail
    have h2 := h1.right
    rw [Cmd.length_code] at h2
    rw [show k + (n + m + 2) = k + m + 1 + n + 1 by omega, exec_br hc.head (by omega), hr]
    simp only [pick, List.head?_cons, Edit.apply, List.tail_cons]
    refine ih hK.2.1 h1.left ?_
    rw [exec_jmp h2.head]
    exact ih' hK' hc h
  | @loopT r f t s w l n s' w' m s'' w'' hr _ _ ih ih' =>
    intro p hK hc k out h
    have hK' := hK
    simp only [Cmd.bd, max_le_iff] at hK
    have h1 := hc.tail
    have h2 := h1.right
    rw [Cmd.length_code] at h2
    have h3 := h2.tail
    have h4 := h3.right
    rw [Cmd.length_code] at h4
    rw [show k + (n + m + 2) = k + m + 1 + n + 1 by omega, exec_br hc.head (by omega), hr]
    simp only [pick, List.head?_cons, Edit.apply, List.tail_cons]
    refine ih hK.2.2 h3.left ?_
    rw [exec_jmp h4.head]
    exact ih' hK' hc h
  | coin => intro p _ hc t out h; rw [exec_coin hc.head]; exact h
  | ask e => subst e; intro p _ hc t out h; rw [exec_ask hc.head]; exact h
  | weaken _ hle ih =>
    intro p hK hc t out h
    exact exec_mono (by omega) (ih hK hc h)

/-- The program of a command. -/
def Cmd.program (c : Cmd) : Program := machine c.bd (c.code 0)

theorem Run.program {c : Cmd} {x w n s' w'} (h : Run O c (init x) w n s' w') {t : ℕ}
    (ht : n + 1 ≤ t) : c.program.run t x w O = some (s' 0) := by
  have h1 : (machine c.bd (c.code 0)).exec O 1 (conf c.bd (c.code 0) (0 + c.len) s') w' =
      some (s' 0) := exec_halt (by rw [Cmd.length_code]; omega) 0 s' w'
  have h2 := h.exec (K := c.bd) (prog := c.code 0) (p := 0) (by omega)
    ⟨[], [], by simp, rfl⟩ h1
  rw [Program.run]
  refine exec_mono (show 1 + n ≤ t by omega) ?_
  have e : (⟨0, fun i => if i = 0 then x else []⟩ : c.program.State) =
      conf c.bd (c.code 0) 0 (init x) := by
    have e1 : (fun i : Fin (c.bd + 1) => if i = 0 then x else []) =
        fun i : Fin (c.bd + 1) => init x (i : ℕ) := by
      funext i
      by_cases hi : i = 0
      · simp [hi]
      · have : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
        simp [hi, init, this]
    have e2 : (0 : Fin ((c.code 0).length + 1)) = addr (c.code 0) 0 := by
      apply Fin.ext; simp [addr]
    exact congrArg₂ (Program.State.mk (P := c.program)) e2 e1
  rw [e]
  exact h2

end Forest.BitLib
