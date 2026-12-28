import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Powerset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.Digits.Defs

/-!
Finite objects used in the statements. Vertices and colors start at zero.
We use all finite simple graphs, including disconnected graphs with isolated vertices.
The matrix of the non-backtracking walk is extended by zero on nonedges.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace Forest

abbrev Graph (n : ℕ) := SimpleGraph (Fin n)
abbrev Coloring (n q : ℕ) := Fin n → Fin q
abbrev Config {n : ℕ} (d : Fin n → ℕ) := (i : Fin n) → Fin (d i)

variable {n q : ℕ}

def edges (G : Graph n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun e => e.1 < e.2 ∧ G.Adj e.1 e.2

def nbr (G : Graph n) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (G.Adj i)

def degMax (G : Graph n) : ℕ := Finset.univ.sup fun i => (nbr G i).card

def bipartite (G : Graph n) : Prop :=
  ∃ b : Fin n → Bool, ∀ i j, G.Adj i j → b i ≠ b j

/-- All complex eigenvalues, including nonreal ones. No nonzero vector exists
on an empty index set, so the zero-dimensional radius is zero. -/
def radiusLE {ι : Type} [Fintype ι] (M : ι → ι → ℝ) (D : ℝ) : Prop :=
  0 ≤ D ∧ ∀ (z : ℂ) (v : ι → ℂ), v ≠ 0 →
    (∀ i, (∑ j, (M i j : ℂ) * v j) = z * v i) → ‖z‖ ≤ D

def nonbacktracking (G : Graph n) (e f : Fin n × Fin n) : ℝ :=
  if G.Adj e.1 e.2 ∧ G.Adj f.1 f.2 ∧ e.2 = f.1 ∧ e.1 ≠ f.2 then 1 else 0

def spectral (G : Graph n) (D : ℝ) : Prop := radiusLE (nonbacktracking G) D

def mono (G : Graph n) (x : Coloring n q) : ℕ :=
  ((edges G).filter fun e => x e.1 = x e.2).card

def theta (β : ℚ) : ℝ := (1 - (β : ℝ)) / (1 + (β : ℝ))

/-- The n in all exponential error bounds counts original vertices. -/
structure Network where
  n : ℕ
  graph : Graph n

end Forest
