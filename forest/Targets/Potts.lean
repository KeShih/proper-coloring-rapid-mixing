import Targets.Complexity

/-! Appendix D–H, I and K.7. All entries below are proposition definitions. -/
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace Forest

def graphWord (g : Network) : Bit.Bits := Bit.graph g.graph

def bounded (D : ℝ) (g : Network) : Prop := spectral g.graph D

/-- Fixed q and β are outside the input. 0^0 = 1 for proper assignments. -/
def potts (q : ℕ) (β : ℚ) : Problem Network where
  input := graphWord
  vertices := Network.n
  Z g := ∑ x : Coloring g.n q, β ^ mono g.graph x

def critical (q : ℕ) : ℝ := Real.sqrt (2 * (q : ℝ) * Real.log q)

def H_easy (ε : ℝ) (q : ℕ) (β : ℚ) (D : ℝ) : Prop :=
  (1 - (β : ℝ)) * D ≤ (1 - ε) * critical q →
  fptas (potts q β) (bounded D)

def H_hard (ε : ℝ) (q : ℕ) (β : ℚ) (D : ℝ) : Prop :=
  (1 + ε) * critical q ≤ (1 - (β : ℝ)) * D →
  expHard .deterministic (potts q β) (fun g => bounded D g ∧ bipartite g.graph)

/-- H, p. 67. The palette cutoff depends on ε alone. -/
def H : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ q₀ : ℕ, 2 ≤ q₀ ∧
    ∀ q : ℕ, q₀ ≤ q → ∀ β : ℚ, 0 ≤ β → β < 1 → ∀ D : ℝ, 0 ≤ D →
      H_easy ε q β D ∧ H_hard ε q β D

/-- Fixed matrix and field. The argument of the counting task is only the graph. -/
def fixedPair {q : ℕ} (A : Fin q → Fin q → ℚ) (h : Fin q → ℚ) : Problem Network where
  input := graphWord
  vertices := Network.n
  Z g := ∑ x : Coloring g.n q,
    (∏ i, h (x i)) * ∏ e ∈ edges g.graph, A (x e.1) (x e.2)

def pottsTable {q : ℕ} (β : ℚ) (a b : Fin q) : ℚ := if a = b then β else 1

structure Fields (q : ℕ) extends Network where
  h : Fin n → Fin q → ℚ

variable {q : ℕ}

def fieldWord (g : Fields q) : Bit.Bits :=
  Bit.frame (graphWord g.toNetwork) ++ Bit.vec fun i => Bit.vec fun a => Bit.rat (g.h i a)

def fieldLaw (q : ℕ) (β : ℚ) : Law (Fields q) where
  Ω g := Coloring g.n q
  finite _ := inferInstance
  code _ := Bit.colors
  weight g x := (∏ i, g.h i (x i)) * β ^ mono g.graph x

def fieldProblem (q : ℕ) (β : ℚ) : Problem (Fields q) :=
  (fieldLaw q β).problem fieldWord (fun g => g.n)

def nonnegFields (g : Fields q) : Prop := ∀ i a, 0 ≤ g.h i a

def fieldClass (q : ℕ) (D : ℝ) (g : Fields q) : Prop :=
  nonnegFields g ∧ bounded D g.toNetwork

def pairBias (q : ℕ) (η : ℚ) (a : Fin q) : ℚ := if a.val < 2 then 1 else η

def Hfield_easy (q : ℕ) (β : ℚ) (D : ℝ) : Prop :=
  theta β * D ≤ 1 →
    countAndSample (fieldLaw q β) fieldWord (fun g => g.n) (fieldClass q D) ∧
    (theta β * D < 1 → fptas (fieldProblem q β) (fieldClass q D)) ∧
    (β = 0 → exactCount (fieldProblem q β) (fieldClass q D))

def Hfield_hard (q : ℕ) (β : ℚ) (D : ℝ) : Prop :=
  1 < theta β * D → ∀ η : ℚ, 0 < η → η ≠ 1 →
    expHard .randomized (fixedPair (pottsTable β) (pairBias q η)) (bounded D)

/-- H′, p. 77. The exceptional (2,0) case has NO spectral promise.
The hard side requires every fixed nontrivial field, with c allowed to depend on it. -/
def Hprime : Prop :=
  exactCount (fieldProblem 2 0) nonnegFields ∧
  ∀ q : ℕ, 2 ≤ q → ∀ β : ℚ, 0 ≤ β → β < 1 → ¬ (q = 2 ∧ β = 0) →
    ∀ D : ℝ, 0 ≤ D → Hfield_easy q β D ∧ Hfield_hard q β D

abbrev ThreeMatrix := Fin 3 → Fin 3 → ℚ

def constantLeaf (A : ThreeMatrix) (h : Fin 3 → ℚ) : Prop :=
  ∃ c : ℚ, ∀ a, (∑ b, A a b * h b) = c

def threeData (A : ThreeMatrix) (h : Fin 3 → ℚ) : Prop :=
  (∀ a b, A a b = A b a) ∧ (∀ a, A a a = 0) ∧
  (∀ a b, a ≠ b → 0 < A a b) ∧ (∀ a, 0 < h a)

def P_easy (A : ThreeMatrix) (h : Fin 3 → ℚ) : Prop :=
  constantLeaf A h → ∃ δ : ℝ, 0 < δ ∧ fptas (fixedPair A h) (bounded (1 + δ))

def P_hard (A : ThreeMatrix) (h : Fin 3 → ℚ) : Prop :=
  ¬ constantLeaf A h → ∀ D : ℝ, 1 < D →
    expHard .randomized (fixedPair A h) (bounded D)

/-- P, p. 115. Both tests use the same A and h. -/
def P : Prop :=
  ∀ (A : ThreeMatrix) (h : Fin 3 → ℚ), threeData A h → P_easy A h ∧ P_hard A h

end Forest
