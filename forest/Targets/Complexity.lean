import Targets.Machine

/-!
Complexity of a promised counting problem. Every instance is given by its
explicit binary word. Parameters fixed by a theorem may occur outside a
program existential. A program is never chosen after seeing the instance.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest
open Bit

structure Problem (I : Type) where
  input : I → Bits
  vertices : I → ℕ
  Z : I → ℚ

structure Law (I : Type) where
  Ω : I → Type
  finite : ∀ i, Fintype (Ω i)
  code : (i : I) → Ω i → Bits
  weight : (i : I) → Ω i → ℚ

attribute [instance] Law.finite

variable {I : Type}

def Law.total (L : Law I) (i : I) : ℚ := ∑ x, L.weight i x

def Law.problem (L : Law I) (input : I → Bits) (vertices : I → ℕ) : Problem I :=
  ⟨input, vertices, L.total⟩

def unitError (x : ℚ) : Prop := 0 < x ∧ x < 1

def precision (δ : ℚ) : ℕ := ⌈Real.log (1 / (δ : ℝ))⌉₊

def relative (answer : Option Bits) (z ε : ℚ) : Prop :=
  ∃ y : ℚ, answer = some (Bit.rat y) ∧ |y - z| ≤ ε * z

def logApprox (y z : ℚ) (a : ℝ) : Prop :=
  Real.exp (-a) * (z : ℝ) ≤ (y : ℝ) ∧ (y : ℝ) ≤ Real.exp a * (z : ℝ)

def exactCount (P : Problem I) (ok : I → Prop) : Prop :=
  ∃ (M : Program) (B : Budget), ∀ i, ok i →
    M.run (B.atSize (P.input i).length) (P.input i) = some (Bit.rat (P.Z i))

def zeroTest (P : Problem I) (ok : I → Prop) : Prop :=
  ∃ (M : Program) (B : Budget), ∀ i, ok i →
    M.run (B.atSize (P.input i).length) (P.input i) = some [decide (P.Z i = 0)]

def detInput (w : Bits) (ε : ℚ) : Bits := Bit.frame w ++ Bit.rat ε

def randInput (w : Bits) (ε δ : ℚ) : Bits := detInput w ε ++ Bit.rat δ

def fptas (P : Problem I) (ok : I → Prop) : Prop :=
  ∃ (M : Program) (B : Budget), ∀ i, ok i → ∀ ε : ℚ, unitError ε →
    let w := detInput (P.input i) ε
    relative (M.run (B.atSize (w.length + ⌈1 / ε⌉₊)) w) (P.Z i) ε

/-- Extra multiplicative time exp(O(H)), with the constant outside all inputs. -/
def fieldTime (P : Problem I) (ok : I → Prop) (H : I → ℝ) : Prop :=
  ∃ (M : Program) (B : Budget) (C : ℝ), 0 < C ∧ ∀ i, ok i →
    ∀ ε : ℚ, unitError ε →
      let w := detInput (P.input i) ε
      let t := B.atSize (w.length + ⌈1 / ε⌉₊) * ⌈Real.exp (C * H i)⌉₊
      relative (M.run t w) (P.Z i) ε

def polyLogApprox (P : Problem I) (ok : I → Prop) (a : I → ℝ) : Prop :=
  ∃ (M : Program) (B : Budget), ∀ i, ok i → ∃ y : ℚ,
    M.run (B.atSize (P.input i).length) (P.input i) = some (Bit.rat y) ∧
    logApprox y (P.Z i) (a i)

/-- Fixed worst-case fuel, all tapes halt with a nonnegative rational.
When exactZeros is true, *every* tape tests zero correctly. -/
def estimate (M : Program) (w : Bits) (z ε δ : ℚ) (fuel b : ℕ)
    (exactZeros : Bool) : Prop :=
  let out := fun t : Tape b => M.run fuel w (List.ofFn t)
  (∀ t, ∃ y : ℚ, out t = some (Bit.rat y) ∧ 0 ≤ y ∧
    (exactZeros = true → (y = 0 ↔ z = 0))) ∧
  1 - (δ : ℝ) ≤ chance (fun t => relative (out t) z ε)

/-- Extra coin limits can depend on the instance and both requested errors. -/
def randomizedCount (P : Problem I) (ok : I → Prop) (exactZeros : Bool)
    (coinLimit : I → ℚ → ℚ → ℕ → Prop) : Prop :=
  ∃ (M : Program) (B : Budget), ∀ i, ok i →
    ∀ ε δ : ℚ, unitError ε → unitError δ →
      let w := randInput (P.input i) ε δ
      let t := B.atSize (w.length + ⌈1 / ε⌉₊ + precision δ)
      ∃ b ≤ t, coinLimit i ε δ b ∧ estimate M w (P.Z i) ε δ t b exactZeros

def fpras (P : Problem I) (ok : I → Prop) : Prop :=
  randomizedCount P ok false (fun _ _ _ _ => True)

/-- Total variation is tested on every event of the encoded output space.
Every tape returns an actual positive-weight configuration. -/
def sampler (L : Law I) (input : I → Bits) (ok : I → Prop) : Prop :=
  ∃ (M : Program) (B : Budget), ∀ i, ok i → 0 < L.total i →
    Function.Injective (L.code i) ∧ ∀ ξ : ℚ, unitError ξ →
      let w := detInput (input i) ξ
      let t := B.atSize (w.length + precision ξ)
      ∃ b ≤ t,
        let out := fun s : Tape b => M.run t w (List.ofFn s)
        (∀ s, ∃ x : L.Ω i, 0 < L.weight i x ∧ out s = some (L.code i x)) ∧
        ∀ E : Bits → Prop,
          |chance (fun s => ∃ y, out s = some y ∧ E y) -
            (∑ x : L.Ω i, if E (L.code i x) then (L.weight i x : ℝ) else 0) /
              (L.total i : ℝ)| ≤ (ξ : ℝ)

def countAndSample (L : Law I) (input : I → Bits) (n : I → ℕ) (ok : I → Prop) : Prop :=
  zeroTest (L.problem input n) ok ∧ fpras (L.problem input n) ok ∧ sampler L input ok

/-!
Gap oracle for multiplicative approximation. A legal answer for threshold u
must be true above u exp(a), false below u exp(-a), and may be either inside
the gap or outside the promise. Comparing ANY exp(±a) estimate with u
provides such a bit. Quantification is over all such extensions. Existence
is explicit, so an inconsistent input encoding cannot discharge hardness.
-/
def gapQuery (w : Bits) (u : ℚ) : Bits := Bit.frame w ++ Bit.rat u

def legalGap (P : Problem I) (ok : I → Prop) (a : I → ℝ) (O : Oracle) : Prop :=
  ∀ i, ok i → ∀ u : ℚ, 0 < u →
    let answer := O (gapQuery (P.input i) u)
    ((u : ℝ) * Real.exp (a i) < (P.Z i : ℝ) → answer = true) ∧
    ((P.Z i : ℝ) < (u : ℝ) * Real.exp (-(a i)) → answer = false)

inductive Reduction where
  | deterministic
  | randomized

/-- A polynomial-time oracle reduction from 3-SAT. Randomized reductions use
bounded two-sided error. A deterministic reduction receives the empty tape. -/
def hard (kind : Reduction) (P : Problem I) (ok : I → Prop) (a : I → ℝ) : Prop :=
  (∃ O : Oracle, legalGap P ok a O) ∧
  ∃ (M : Program) (B : Budget), ∀ φ : Formula,
    let w := formula φ
    let t := B.atSize w.length
    let yes := decide (satisfiable φ)
    ∀ O : Oracle, legalGap P ok a O →
      match kind with
      | .deterministic => M.run t w [] (some O) = some [yes]
      | .randomized =>
        let out := fun s : Tape t => M.run t w (List.ofFn s) (some O)
        (∀ s, ∃ b : Bool, out s = some [b]) ∧
        (2 : ℝ) / 3 ≤ chance (fun s => out s = some [yes])

def expHard (kind : Reduction) (P : Problem I) (ok : I → Prop) : Prop :=
  ∃ c : ℝ, 0 < c ∧ hard kind P ok (fun i => c * P.vertices i)

end Forest
