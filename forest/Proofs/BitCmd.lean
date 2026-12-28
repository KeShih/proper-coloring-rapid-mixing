import Targets.Machine

/-!
Structured commands over registers indexed by ℕ. `Run O c s w n s' w'` says that
`c` leads from registers `s` and coins `w` to `s'` and `w'` within `n` steps.
The bound `n` may be weakened, so only upper bounds on running times are kept.
-/

set_option autoImplicit false
namespace Forest.BitLib
open Bit Function

abbrev Regs := ℕ → Bits

inductive Cmd where
  | skip
  | push (r : ℕ) (b : Bool)
  | pop (r : ℕ)
  | seq (c d : Cmd)
  /-- Branch on the top of a register: empty, false, true. Nothing is popped. -/
  | ite (r : ℕ) (e f t : Cmd)
  /-- While the register is nonempty, pop its top and run the branch for that bit. -/
  | loop (r : ℕ) (f t : Cmd)
  /-- Push a fresh coin onto the register. -/
  | coin (r : ℕ)
  /-- Push the oracle answer for the word in register 0 onto the register. -/
  | ask (r : ℕ)

infixr:60 " ;; " => Cmd.seq

inductive Run (O : Option Oracle) : Cmd → Regs → Bits → ℕ → Regs → Bits → Prop
  | skip {s w} : Run O .skip s w 0 s w
  | push {r b s w} : Run O (.push r b) s w 1 (update s r (b :: s r)) w
  | pop {r s w} : Run O (.pop r) s w 1 (update s r (s r).tail) w
  | seq {c d s w n s' w' m s'' w''} : Run O c s w n s' w' → Run O d s' w' m s'' w'' →
      Run O (c ;; d) s w (n + m) s'' w''
  | iteE {r e f t s w n s' w'} : s r = [] → Run O e s w n s' w' →
      Run O (.ite r e f t) s w (n + 2) s' w'
  | iteF {r e f t s w n s' w' l} : s r = false :: l → Run O f s w n s' w' →
      Run O (.ite r e f t) s w (n + 2) s' w'
  | iteT {r e f t s w n s' w' l} : s r = true :: l → Run O t s w n s' w' →
      Run O (.ite r e f t) s w (n + 2) s' w'
  | loopE {r f t s w} : s r = [] → Run O (.loop r f t) s w 1 s w
  | loopF {r f t s w l n s' w' m s'' w''} : s r = false :: l →
      Run O f (update s r l) w n s' w' → Run O (.loop r f t) s' w' m s'' w'' →
      Run O (.loop r f t) s w (n + m + 2) s'' w''
  | loopT {r f t s w l n s' w' m s'' w''} : s r = true :: l →
      Run O t (update s r l) w n s' w' → Run O (.loop r f t) s' w' m s'' w'' →
      Run O (.loop r f t) s w (n + m + 2) s'' w''
  | coin {r b s w} : Run O (.coin r) s (b :: w) 1 (update s r (b :: s r)) w
  | ask {r s w f} : O = some f → Run O (.ask r) s w 1 (update s r (f (s 0) :: s r)) w
  | weaken {c s w n m s' w'} : Run O c s w n s' w' → n ≤ m → Run O c s w m s' w'

variable {O : Option Oracle}

/-- Every register used by the command is below this number. -/
def Cmd.bd : Cmd → ℕ
  | .skip => 0
  | .push r _ => r + 1
  | .pop r => r + 1
  | .seq c d => max c.bd d.bd
  | .ite r e f t => max (r + 1) (max e.bd (max f.bd t.bd))
  | .loop r f t => max (r + 1) (max f.bd t.bd)
  | .coin r => r + 1
  | .ask r => r + 1

/-- Registers below `K` from `s`, the others from `t`. -/
def merge (K : ℕ) (s t : Regs) : Regs := fun i => if i < K then s i else t i

theorem merge_lt {K i : ℕ} {s t : Regs} (h : i < K) : merge K s t i = s i := by simp [merge, h]

theorem merge_update {K r : ℕ} {s t : Regs} {x : Bits} (h : r < K) :
    merge K (update s r x) t = update (merge K s t) r x := by
  funext i
  by_cases hi : i = r
  · subst hi; simp [merge, h]
  · simp [merge, hi]

/-- Frame rule: registers from `K` on are neither read nor written. -/
theorem Run.merge {c : Cmd} {s w n s' w'} (h : Run O c s w n s' w') {K : ℕ}
    (hK : c.bd ≤ K) (h0 : 0 < K) (t : Regs) :
    Run O c (merge K s t) w n (BitLib.merge K s' t) w' := by
  induction h with
  | skip => exact .skip
  | @push r b s w =>
    simp only [Cmd.bd] at hK
    rw [merge_update (by omega), ← merge_lt (s := s) (t := t) (show r < K by omega)]
    exact .push
  | @pop r s w =>
    simp only [Cmd.bd] at hK
    rw [merge_update (by omega), ← merge_lt (s := s) (t := t) (show r < K by omega)]
    exact .pop
  | seq _ _ ih ih' =>
    simp only [Cmd.bd, max_le_iff] at hK
    exact .seq (ih hK.1) (ih' hK.2)
  | iteE e _ ih =>
    simp only [Cmd.bd, max_le_iff] at hK
    exact .iteE (by rw [merge_lt (by omega), e]) (ih hK.2.1)
  | iteF e _ ih =>
    simp only [Cmd.bd, max_le_iff] at hK
    exact .iteF (by rw [merge_lt (by omega), e]) (ih hK.2.2.1)
  | iteT e _ ih =>
    simp only [Cmd.bd, max_le_iff] at hK
    exact .iteT (by rw [merge_lt (by omega), e]) (ih hK.2.2.2)
  | loopE e =>
    simp only [Cmd.bd, max_le_iff] at hK
    exact .loopE (by rw [merge_lt (by omega), e])
  | loopF e _ _ ih ih' =>
    have hK' := hK
    simp only [Cmd.bd, max_le_iff] at hK
    refine .loopF (by rw [merge_lt (by omega), e]) ?_ (ih' hK')
    rw [← merge_update (by omega)]
    exact ih hK.2.1
  | loopT e _ _ ih ih' =>
    have hK' := hK
    simp only [Cmd.bd, max_le_iff] at hK
    refine .loopT (by rw [merge_lt (by omega), e]) ?_ (ih' hK')
    rw [← merge_update (by omega)]
    exact ih hK.2.2
  | @coin r b s w =>
    simp only [Cmd.bd] at hK
    rw [merge_update (by omega), ← merge_lt (s := s) (t := t) (show r < K by omega)]
    exact .coin
  | @ask r s w f e =>
    simp only [Cmd.bd] at hK
    rw [merge_update (by omega), ← merge_lt (s := s) (t := t) (show r < K by omega),
      ← merge_lt (s := s) (t := t) h0]
    exact .ask e
  | weaken _ hle ih => exact .weaken (ih hK) hle

/-- A step lengthens a register by at most one symbol. -/
theorem Run.length_le {c : Cmd} {s w n s' w'} (h : Run O c s w n s' w') :
    ∀ M : ℕ, (∀ i, (s i).length ≤ M) → ∀ i, (s' i).length ≤ M + n := by
  have key : ∀ (s : Regs) (r : ℕ) (x : Bits) (M : ℕ), (∀ i, (s i).length ≤ M) →
      x.length ≤ M → ∀ i, (update s r x i).length ≤ M := by
    intro s r x M hs hx i
    by_cases hi : i = r
    · subst hi; simpa using hx
    · simpa [hi] using hs i
  induction h with
  | skip => intro M hM i; exact hM i
  | @push r b s w =>
    intro M hM
    exact key _ _ _ _ (fun i => (hM i).trans (by omega)) (by simpa using hM r)
  | @pop r s w =>
    intro M hM
    exact key _ _ _ _ (fun i => (hM i).trans (by omega)) (by simpa using (hM r).trans (by omega))
  | seq _ _ ih ih' => intro M hM i; have := ih' _ (ih M hM) i; omega
  | iteE _ _ ih => intro M hM i; have := ih M hM i; omega
  | iteF _ _ ih => intro M hM i; have := ih M hM i; omega
  | iteT _ _ ih => intro M hM i; have := ih M hM i; omega
  | loopE => intro M hM i; have := hM i; omega
  | @loopF r f t s w l n s' w' m s'' w'' e _ _ ih ih' =>
    intro M hM i
    have h1 := hM r
    rw [e] at h1
    have := ih' _ (ih M (key _ _ _ _ hM (by simp at h1; omega))) i
    omega
  | @loopT r f t s w l n s' w' m s'' w'' e _ _ ih ih' =>
    intro M hM i
    have h1 := hM r
    rw [e] at h1
    have := ih' _ (ih M (key _ _ _ _ hM (by simp at h1; omega))) i
    omega
  | @coin r b s w =>
    intro M hM
    exact key _ _ _ _ (fun i => (hM i).trans (by omega)) (by simpa using hM r)
  | @ask r s w f _ =>
    intro M hM
    exact key _ _ _ _ (fun i => (hM i).trans (by omega)) (by simpa using hM r)
  | weaken _ hle ih => intro M hM i; have := ih M hM i; omega

/-- The input convention of `Program.run`: a word in register 0, the rest empty. -/
def init (x : Bits) : Regs := fun i => if i = 0 then x else []

@[simp] theorem init_zero (x : Bits) : init x 0 = x := rfl

theorem Run.init_length {c : Cmd} {x w n y w'} (h : Run O c (init x) w n (init y) w') :
    y.length ≤ x.length + n := by
  have := h.length_le x.length (by intro i; by_cases hi : i = 0 <;> simp [init, hi]) 0
  simpa using this

end Forest.BitLib
