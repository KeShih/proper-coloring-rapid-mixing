import Targets.Balanced

/-! Counting on a bit machine, with binary color names and exact zero tests. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest

structure CountInput extends Network where
  L : Fin n → Finset ℕ
  β : Fin n → Fin n → ℚ

namespace CountInput
variable (g : CountInput)

def word : Bit.Bits :=
  Bit.frame (graphWord g.toNetwork) ++
  Bit.vec (fun i => Bit.seq (((g.L i).sort (· ≤ ·)).map Bit.nat)) ++
  edgeWords g.graph (fun i j => Bit.rat (g.β i j))

def activeEdges := edges g.graph

def Q := (Finset.univ.biUnion g.L).card

def N := g.n + g.activeEdges.card + g.Q + 2

def edgeWeight (x : Fin g.n → ℕ) : ℚ :=
  ∏ e ∈ g.activeEdges, if x e.1 = x e.2 then g.β e.1 e.2 else 1

def Z : ℚ := ∑ x ∈ Fintype.piFinset g.L, g.edgeWeight x

def problem : Problem CountInput := ⟨word, fun s => s.n, Z⟩

def factors : Prop :=
  ∀ i j, g.graph.Adj i j → g.β i j = g.β j i ∧ 0 ≤ g.β i j ∧ g.β i j ≤ 1

def effective (i : Fin g.n) : ℚ := ∑ j ∈ nbr g.graph i, (1 - g.β i j)

def valid : Prop := g.factors ∧ ∀ i, g.effective i ≤ ((g.L i).card : ℚ)

def sharpLimit (C : ℝ) (s : CountInput) (η δ : ℚ) (b : ℕ) : Prop :=
  (b : ℝ) ≤ C * (s.N : ℝ)^9 * ((η : ℝ)⁻¹)^4 *
    (Real.log ((s.N : ℝ) / (η : ℝ)))^3 * (1 + Real.log (1 / (δ : ℝ)))

end CountInput

/-- Result-level coin bound. The specific estimator is specified separately
in Targets.Estimator. Exact zero detection holds on every tape. -/
def SharpCount : Prop :=
  zeroTest CountInput.problem CountInput.valid ∧
  ∃ C : ℝ, 0 < C ∧ randomizedCount CountInput.problem CountInput.valid true
    (CountInput.sharpLimit C)

structure PaletteInput extends Network where
  q : ℕ

def ordinary : Problem PaletteInput where
  input g := Bit.frame (graphWord g.toNetwork) ++ Bit.nat g.q
  vertices g := g.n
  Z g := (potts g.q 0).Z g.toNetwork

def BinaryCount : Prop :=
  let ok := fun g : PaletteInput => degMax g.graph ≤ g.q
  zeroTest ordinary ok ∧ randomizedCount ordinary ok true (fun _ _ _ _ => True)

structure ActivityInput extends CountInput where
  field : Fin n → ℕ → ℚ

namespace ActivityInput
variable (g : ActivityInput)

def word : Bit.Bits :=
  Bit.frame g.toCountInput.word ++
  Bit.vec (fun i => Bit.seq (((g.L i).sort (· ≤ ·)).map fun a => Bit.rat (g.field i a)))

def Z : ℚ :=
  ∑ x ∈ Fintype.piFinset g.L, g.edgeWeight x * ∏ i, g.field i (x i)

def problem : Problem ActivityInput := ⟨word, fun s => s.n, Z⟩

def exceptions : Finset (Fin g.n) :=
  Finset.univ.filter fun i => (∑ a ∈ g.L i, g.field i a) < g.effective i

def valid (c : ℝ) (s : ActivityInput) : Prop :=
  s.factors ∧ (∀ i, ∀ a ∈ s.L i, 0 ≤ s.field i a ∧ s.field i a ≤ 1) ∧
  (∏ i ∈ s.exceptions, ((s.L i).card : ℝ)) ≤ (s.word.length : ℝ)^c

end ActivityInput

/-- Optional bit-complexity extension of Corollaries 1.1–1.2. -/
def ExceptionCount : Prop :=
  ∀ c : ℝ, 0 < c → zeroTest ActivityInput.problem (ActivityInput.valid c) ∧
    randomizedCount ActivityInput.problem (ActivityInput.valid c) true (fun _ _ _ _ => True)

end Forest
