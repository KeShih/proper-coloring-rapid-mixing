import Targets.Finite

/-!
A uniform bit model for the algorithmic claims. The transition table is finite.
A step examines finite control and stack tops only, then performs at most one
elementary edit per stack. The fair-bit tape is separate from the input.
An oracle instruction is unavailable outside hardness reductions.
-/

set_option autoImplicit false

namespace Forest.Bit

abbrev Bits := List Bool

/-- Self-delimiting blocks. Lengths are unary lengths of bit strings, not values. -/
def frame (s : Bits) : Bits := List.replicate s.length true ++ false :: s

def nat (n : ℕ) : Bits := frame n.bits

def rat (x : ℚ) : Bits := decide (x.num < 0) :: (nat x.num.natAbs ++ nat x.den)

def seq (xs : List Bits) : Bits := nat xs.length ++ xs.flatMap frame

def vec {n : ℕ} (f : Fin n → Bits) : Bits := seq (List.ofFn f)

def config {n : ℕ} {d : Fin n → ℕ} (x : Config d) : Bits :=
  vec fun i => nat (x i).val

def colors {n q : ℕ} (x : Coloring n q) : Bits :=
  vec fun i => nat (x i).val

noncomputable section
open scoped Classical

def graph {n : ℕ} (G : Graph n) : Bits :=
  nat n ++ vec (fun i => vec fun j => [decide (G.Adj i j)])

end

inductive Edit where
  | keep
  | pop
  | push (b : Bool)

def Edit.apply : Edit → Bits → Bits
  | .keep, s => s
  | .pop, s => s.tail
  | .push b, s => b :: s

structure Move (s k : ℕ) where
  next : Fin (s + 1)
  edits : Fin (k + 1) → Edit

inductive Instruction (s k : ℕ) where
  | halt
  | step (m : Move s k)
  | coin (branch : Bool → Move s k)
  | ask (branch : Bool → Move s k)

structure Program where
  states : ℕ
  extraStacks : ℕ
  table : Fin (states + 1) → (Fin (extraStacks + 1) → Option Bool) →
    Instruction states extraStacks

abbrev Oracle := Bits → Bool

namespace Program

structure State (P : Program) where
  pc : Fin (P.states + 1)
  stack : Fin (P.extraStacks + 1) → Bits

variable {P : Program}

def State.advance (x : P.State) (m : Move P.states P.extraStacks) : P.State :=
  ⟨m.next, fun i => (m.edits i).apply (x.stack i)⟩

/-- Stack 0 is used for input, output and oracle queries. A halt costs one step.
Missing coins, unlicensed queries and fuel exhaustion all return none. -/
def exec (P : Program) (oracle : Option Oracle) : ℕ → P.State → Bits → Option Bits
  | 0, _, _ => none
  | fuel + 1, x, coins =>
    match P.table x.pc (fun i => (x.stack i).head?) with
    | .halt => some (x.stack 0)
    | .step m => exec P oracle fuel (x.advance m) coins
    | .coin branch =>
      match coins with
      | [] => none
      | b :: tail => exec P oracle fuel (x.advance (branch b)) tail
    | .ask branch =>
      match oracle with
      | none => none
      | some f => exec P oracle fuel (x.advance (branch (f (x.stack 0)))) coins

def run (P : Program) (fuel : ℕ) (input : Bits) (coins : Bits := [])
    (oracle : Option Oracle := none) : Option Bits :=
  P.exec oracle fuel ⟨0, fun i => if i = 0 then input else []⟩ coins

end Program

/-- One fixed polynomial upper bound, used uniformly for a whole promised family. -/
structure Budget where
  coeff : ℕ
  power : ℕ

def Budget.atSize (p : Budget) (s : ℕ) : ℕ := (p.coeff + 1) * (s + 2)^p.power

abbrev Tape (b : ℕ) := Fin b → Bool

noncomputable section
open scoped Classical

def chance {b : ℕ} (event : Tape b → Prop) : ℝ :=
  ((Finset.univ.filter event).card : ℝ) / (2 : ℝ)^b

/-- 3-CNF with binary variable names. The sign records the satisfying truth value. -/
abbrev Lit := ℕ × Bool
abbrev Clause := Lit × Lit × Lit
abbrev Formula := List Clause

def satisfiable (φ : Formula) : Prop :=
  ∃ v : ℕ → Bool, ∀ c ∈ φ,
    v c.1.1 = c.1.2 ∨ v c.2.1.1 = c.2.1.2 ∨ v c.2.2.1 = c.2.2.2

def literal (x : Lit) : Bits := x.2 :: nat x.1

def formula (φ : Formula) : Bits :=
  seq (φ.map fun c => literal c.1 ++ literal c.2.1 ++ literal c.2.2)

end
end Forest.Bit
