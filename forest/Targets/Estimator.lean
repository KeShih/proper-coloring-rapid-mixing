import Targets.Preparation

/-! Tape-level semantics of the estimator in §§9–11. Choices left to the
implementation in the manuscript are fixed here: increasing input order,
smaller endpoint owns an edge, and false is the holding coin. We use the
first sampler in Lemma 9.2, with variable-length flags and a per-batch cap.
No efficiency assertion is inferred from a noncomputable specification. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Estimator
open Bit

abbrev Draw (α : Type) := StateT Bits Option α

def toss : Draw Bool
  | [] => none
  | b :: bs => some (b, bs)

def bits : ℕ → Draw ℕ
  | 0 => pure 0
  | k + 1 => do
    let b ← toss
    let j ← bits k
    return b.toNat * 2^k + j

/-- Read a binary fraction until its dyadic interval is on one side of p.
The recursion always consumes a bit on a continuation step. -/
def flagAux : Bits → ℚ → Option (Bool × Bits)
  | [], p => if p ≤ 0 then some (false, []) else if 1 ≤ p then some (true, []) else none
  | b :: bs, p =>
    if p ≤ 0 then some (false, b :: bs)
    else if 1 ≤ p then some (true, b :: bs)
    else flagAux bs (2*p - (b.toNat : ℚ))

def flag (p : ℚ) : Draw Bool := fun w => flagAux w p

def select {α : Type} (xs : List α) (p : α → Draw Bool) : Draw (Finset α) := do
  let ys ← xs.filterM p
  return ys.toFinset

def exchange (a b x : ℕ) : ℕ :=
  if x = a then b else if x = b then a else x

namespace Setup
variable (s : Setup)

def eligible (x : Fin s.g.n → ℕ) (a b : ℕ) : Finset (Fin s.g.n) :=
  s.remainder.filter fun i => x i = a ∨ x i = b

def flipSet (x : Fin s.g.n → ℕ) (a b : ℕ)
    (enabled orient : Finset (Fin s.g.n)) (E : EdgeSet s.g.n) : Finset (Fin s.g.n) :=
  let good := fun C : Finset (Fin s.g.n) =>
    (onSet E C).card + 1 = C.card ∧
    (∀ i ∈ C, let z := exchange a b (x i)
              z ∈ s.g.L i ∨ (z = s.blank i ∧ i ∈ enabled)) ∧
    (∃ i ∈ C, i ∈ orient ∧ ∀ j ∈ C, i ≤ j)
  ((components (s.eligible x a b) E).filter good).biUnion id

/-- Only the edges displaying the two distinct selected labels need flags.
An active tree is flipped iff its least vertex has orientation bit true. -/
def refresh (γ : Fin s.g.n → Fin s.g.n → ℚ) (x : Fin s.g.n → ℕ)
    (a b : ℕ) : Draw (Fin s.g.n → ℕ) := do
  if a = b then return x
  let Y := s.eligible x a b
  let A := Y.sort (· ≤ ·)
  let E := (onSet s.g.activeEdges Y).filter fun e => x e.1 ≠ x e.2
  let enabled ← select A (fun i => if x i = s.blank i then pure true else flag s.blankWeight)
  let imposed ← select (E.sort (fun i j => Prod.Lex (· < ·) (· ≤ ·) i j))
    (fun e => flag (1 - γ e.1 e.2))
  let orient ← select A (fun _ => toss)
  let flip := s.flipSet x a b enabled orient imposed
  return fun i => if i ∈ flip then exchange a b (x i) else x i

def step (γ : Fin s.g.n → Fin s.g.n → ℚ)
    (x : Fin s.g.n → ℕ) : Draw (Fin s.g.n → ℕ) := do
  let move ← toss
  if !move then return x
  let a ← bits s.r
  let b ← bits s.r
  match s.labels[a]?, s.labels[b]? with
  | some c, some d => s.refresh γ x c d
  | _, _ => pure x

def sample (v : Fin s.g.n) (j : ℕ) : Draw (Fin s.g.n → ℕ) :=
  (List.range s.stepsPerSample).foldlM
    (fun x _ => s.step (s.schedule v j) x) s.blank

def meanRatio (v : Fin s.g.n) (j : ℕ) : Draw ℚ := do
  let ys ← (List.range s.J).mapM fun _ => do
    let x ← s.sample v j
    return s.siteSum v (j+1) x / s.siteSum v j x
  return ys.sum / s.J

def oneBatch : Draw ℚ := do
  let z₀ := ∏ i ∈ s.remainder, ((s.g.L i).card + s.blankWeight : ℚ)
  let bySite ← (s.remainder.sort (· ≤ ·)).mapM fun v => do
    let byStage ← (List.range s.k).mapM (s.meanRatio v)
    return byStage.prod
  return z₀ * bySite.prod

def batchValue (w : Bits) : ℚ :=
  match s.oneBatch.run (w.take s.cap) with
  | none => 1
  | some (z, _) => z

def median (w : Bits) : ℚ :=
  let values := (List.range (2*s.halfBatches+1)).map fun i => s.batchValue (w.drop (i*s.cap))
  ((values.mergeSort (fun a b => decide (a ≤ b)))[s.halfBatches]?).getD 1

def output (w : Bits) : ℚ :=
  if s.zeroCase then 0 else
    s.correction * (if s.h * s.g.Q = 0 then s.blankWeight^s.h else s.median w)

end Setup
end Forest.Estimator

namespace Forest
open Bit Estimator

/-- Proposition 11.4, pp. 34–35. A single finite machine must realize the
specific estimator on EACH full tape in polynomial time. The final conjunct
also requests its relative-error and positivity guarantees from Prop. 11.3. -/
def Estimator114 : Prop :=
  zeroTest CountInput.problem CountInput.valid ∧
  ∃ (M : Program) (B : Budget) (C : ℝ), 0 < C ∧
    ∀ g : CountInput, g.valid → ∀ η δ : ℚ, unitError η → unitError δ →
      let s : Setup := ⟨g, η, δ⟩
      let w := randInput g.word η δ
      let t := B.atSize (w.length + ⌈1 / η⌉₊ + precision δ)
      s.tapeLength ≤ t ∧ CountInput.sharpLimit C g η δ s.tapeLength ∧
      (∀ u : Tape s.tapeLength,
        M.run t w (List.ofFn u) = some (Bit.rat (s.output (List.ofFn u)))) ∧
      estimate M w g.Z η δ t s.tapeLength true

theorem Estimator114.toSharp (h : Estimator114) : SharpCount := by
  obtain ⟨hz, M, B, C, hc, h⟩ := h
  refine ⟨hz, C, hc, M, B, ?_⟩
  intro g hg η δ hη hδ
  obtain ⟨ht, hl, _, hs⟩ := h g hg η δ hη hδ
  exact ⟨(⟨g, η, δ⟩ : Setup).tapeLength, ht, hl, hs⟩

end Forest
