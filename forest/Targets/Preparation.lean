import Targets.Counting

/-! Pure specification of the preprocessing and numerical choices of §11.
Set comprehension specifies the result, not an algorithm for computing it.
For example P_C is defined by counting partial assignments. Its efficient
implementation must be justified using the product formula of §11. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Estimator

variable {n : ℕ}
abbrev EdgeSet (n : ℕ) := Finset (Fin n × Fin n)

def onSet (E : EdgeSet n) (S : Finset (Fin n)) : EdgeSet n :=
  E.filter fun e => e.1 ∈ S ∧ e.2 ∈ S

def adjacent (E : EdgeSet n) (i j : Fin n) : Prop := (i,j) ∈ E ∨ (j,i) ∈ E

def components (S : Finset (Fin n)) (E : EdgeSet n) : Finset (Finset (Fin n)) :=
  S.image fun i => S.filter fun j =>
    Relation.ReflTransGen (adjacent (onSet E S)) i j

def cLog (x : ℚ) : ℕ := ⌈Real.log (x : ℝ) / Real.log 2⌉₊

structure Setup where
  g : CountInput
  η : ℚ
  δ : ℚ

namespace Setup
variable (s : Setup)

def θ : ℚ := s.η / (64 * ((s.g.n : ℚ) + 1) * (s.g.activeEdges.card + 1 : ℚ))

def blankWeight : ℚ := s.η * s.θ / (64 * ((s.g.n : ℚ) + 1)^2)

def hardEdges : EdgeSet s.g.n :=
  s.g.activeEdges.filter fun e => s.g.β e.1 e.2 < s.θ

/-- The off-domain value 0 is a dummy. Constraints are checked only inside S. -/
def proper (S : Finset (Fin s.g.n)) : Finset (Fin s.g.n → ℕ) :=
  (Fintype.piFinset (fun i => if i ∈ S then s.g.L i else ({0} : Finset ℕ))).filter
    fun x => ∀ e ∈ onSet s.hardEdges S, x e.1 ≠ x e.2

def failed : Finset (Finset (Fin s.g.n)) :=
  (components Finset.univ s.hardEdges).filter fun C => ¬ (s.proper C).Nonempty

def remainder : Finset (Fin s.g.n) := Finset.univ \ s.failed.biUnion id

def partialCount (C : Finset (Fin s.g.n)) : ℕ :=
  if h : C.Nonempty then (s.proper (C.erase (C.min' h))).card else 1

def sumFactors (C : Finset (Fin s.g.n)) : ℚ :=
  ∑ e ∈ onSet s.hardEdges C, s.g.β e.1 e.2

def zeroCase : Prop := ∃ C ∈ s.failed, s.sumFactors C = 0

def correction : ℚ :=
  ∏ C ∈ s.failed, ((s.partialCount C : ℚ) * s.sumFactors C)

def tight (i : Fin s.g.n) : Prop :=
  (s.g.L i).card = (Finset.univ.filter (adjacent s.hardEdges i)).card

def target (i j : Fin s.g.n) : ℚ :=
  if ¬ adjacent s.hardEdges i j ∧ (s.tight i ∨ s.tight j) then 1 else s.g.β i j

def h : ℕ := s.remainder.card

def accuracy : ℚ := s.η / 8

def k : ℕ := cLog (1 + s.g.Q / s.blankWeight)

def L : ℕ := s.h * s.k

def J : ℕ := ⌈32 * s.h / s.accuracy^2⌉₊

def ψ : ℚ := 1 / (24 * s.L * s.J : ℚ)

def r : ℕ := cLog ((s.g.Q : ℚ) + s.h)

def halfBatches : ℕ := 4 * cLog (1 / s.δ)

def stepsPerSample : ℕ :=
  ⌈(2 * (4 : ℚ)^s.r / s.blankWeight) *
    ((s.h : ℚ) * cLog (((s.g.Q : ℚ) + 1) / s.blankWeight) + 2 * cLog (2 / s.ψ))⌉₊

def cap : ℕ := 12 * s.L * s.J * s.stepsPerSample * (9 + 2 * s.r)

def tapeLength : ℕ :=
  if s.zeroCase ∨ s.h * s.g.Q = 0 then 0 else (2 * s.halfBatches + 1) * s.cap

/-- The ordering of the public names is fixed once, before forming R.
Private labels are distinct and larger than every public name. -/
def names : Finset ℕ := Finset.univ.biUnion s.g.L

def blank (i : Fin s.g.n) : ℕ := s.names.sup id + 1 + i.val

def labels : List ℕ :=
  s.names.sort (· ≤ ·) ++ (s.remainder.sort (· ≤ ·)).map s.blank

def u (j : ℕ) : ℚ := ((2 : ℚ)^(s.k - j) - 1) / ((2 : ℚ)^s.k - 1)

/-- Assign each edge to its smaller endpoint. Earlier vertices have already
reached the modified target, later ones still have edge factor one. -/
def schedule (v : Fin s.g.n) (j : ℕ) (a b : Fin s.g.n) : ℚ :=
  let owner := min a b
  if owner < v then s.target a b
  else if owner = v then s.target a b + (1 - s.target a b) * s.u j
  else 1

def siteSum (v : Fin s.g.n) (j : ℕ) (x : Fin s.g.n → ℕ) : ℚ :=
  s.blankWeight + ∑ c ∈ s.g.L v,
    ∏ w ∈ (nbr s.g.graph v ∩ s.remainder),
      if x w = c then s.schedule v j v w else 1

end Setup
end Forest.Estimator
