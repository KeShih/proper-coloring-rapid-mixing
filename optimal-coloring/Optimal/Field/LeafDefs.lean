import Optimal.Field.Defs

/-! The Potts model extended by a fixed vertex for each site and palette color. -/

open Finset

noncomputable section
namespace Optimal.Field

abbrev LV (V : Type) (q : ℕ) := V ⊕ V × Fin q

variable {V : Type} (G : SimpleGraph V) (A : V → Finset ℕ)
  (h : V → ℕ → ℝ) (q : ℕ)

def leafAdj : LV V q → LV V q → Prop
  | .inl i, .inl j => G.Adj i j
  | .inl i, .inr z => i = z.1 ∧ z.2.val ∈ A i
  | .inr z, .inl i => i = z.1 ∧ z.2.val ∈ A i
  | .inr _, .inr _ => False

def leafGraph : SimpleGraph (LV V q) where
  Adj := leafAdj G A q
  symm := ⟨by
    intro i j hij
    cases i <;> cases j
    · exact SimpleGraph.Adj.symm (G := G) hij
    all_goals exact hij⟩
  loopless := ⟨by
    intro i hi
    cases i
    · exact G.irrefl hi
    · exact hi⟩

instance [DecidableEq V] [DecidableRel G.Adj] : DecidableRel (leafGraph G A q).Adj := by
  intro u v
  change Decidable (leafAdj G A q u v)
  cases u <;> cases v <;> simp only [leafAdj] <;> infer_instance

def leafList : LV V q → Finset ℕ
  | .inl i => A i
  | .inr z => {z.2.val}

def leafFactor : LV V q → LV V q → ℝ
  | .inl _, .inr z => h z.1 z.2.val
  | .inr z, .inl _ => h z.1 z.2.val
  | _, _ => 0

def leafBeta : Sym2 (LV V q) → ℝ :=
  Sym2.lift ⟨leafFactor h q, by intro i j; cases i <;> cases j <;> rfl⟩

@[simp] theorem leafGraph_ll (i j : V) :
    (leafGraph G A q).Adj (.inl i) (.inl j) ↔ G.Adj i j := Iff.rfl

@[simp] theorem leafGraph_lr (i : V) (z : V × Fin q) :
    (leafGraph G A q).Adj (.inl i) (.inr z) ↔ i = z.1 ∧ z.2.val ∈ A i := Iff.rfl

@[simp] theorem leafGraph_rl (z : V × Fin q) (i : V) :
    (leafGraph G A q).Adj (.inr z) (.inl i) ↔ i = z.1 ∧ z.2.val ∈ A i := Iff.rfl

@[simp] theorem leafGraph_rr (z z' : V × Fin q) :
    ¬ (leafGraph G A q).Adj (.inr z) (.inr z') := fun h => h

@[simp] theorem leafBeta_ll (i j : V) :
    leafBeta h q s(.inl i, .inl j) = 0 := rfl

@[simp] theorem leafBeta_lr (i : V) (z : V × Fin q) :
    leafBeta h q s(.inl i, .inr z) = h z.1 z.2.val := rfl

@[simp] theorem leafBeta_rl (z : V × Fin q) (i : V) :
    leafBeta h q s(.inr z, .inl i) = h z.1 z.2.val := rfl

end Optimal.Field
