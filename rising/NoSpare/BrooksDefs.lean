import NoSpare.Basic

/-! # Bounded records for the constructive Brooks repair -/

open ColoringFiveQuarters
namespace NoSpare.Brooks

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- An optional exchange on a public bichromatic component. -/
def Swap (G : SimpleGraph V) (q : ℕ) (x y : V → ℕ) : Prop :=
  y = x ∨ ∃ i c, x i < q ∧ c < q ∧ y = kempeFlip G x i c

/-- An optional change of a single public color. -/
def One (q : ℕ) (x y : V → ℕ) : Prop :=
  y = x ∨ ∃ i c, x i < q ∧ c < q ∧ y = Function.update x i c

/-- One local change and one exchange suffice to free a color. -/
def Short (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (v : V) (x : V → ℕ) : Prop :=
  ∃ y z, One q x y ∧ Swap G q y z ∧ z ∈ Ω G (ordFull q) ∧
    blanks q z = blanks q x ∧ ∃ a < q, ∀ i, G.Adj v i → z i ≠ a

/-- Properties forced by the absence of a short repair. -/
structure Rigid (G : SimpleGraph V) (q : ℕ) (v : V) (x : V → ℕ) : Prop where
  publicColor : ∀ i, G.Adj v i → x i < q
  inj : ∀ i j, G.Adj v i → G.Adj v j → x i = x j → i = j
  allColors : ∀ a < q, ∃ i, G.Adj v i ∧ x i = a
  saturated : ∀ s, G.Adj v s → ∀ c < q, c ≠ x s → ∃ u, G.Adj s u ∧ x u = c
  leaf : ∀ s, G.Adj v s → ∀ i j, G.Adj s i → G.Adj s j → x i = x j → i = j
  joined : ∀ s t, G.Adj v s → G.Adj v t → (kempeGraph G x (x s) (x t)).Reachable s t
  avoid : ∀ s t w, G.Adj v s → G.Adj v t → s ≠ t → w ≠ s → w ≠ t →
    x w < q → ∀ c < q, c ≠ x s → c ≠ x t → (∀ u, G.Adj w u → x u ≠ c) →
    ∃ H : SimpleGraph V, H ≤ kempeGraph G x (x s) (x t) ∧ (∀ u, ¬ H.Adj w u) ∧ H.Reachable s t

/-- One designated blank, optional initial exchange, optional change, optional final exchange. -/
abbrev Code (V : Type*) (q : ℕ) :=
  V × Option (V × Fin q) × Option (V × Fin q) × Option (V × Fin q)

noncomputable def undoSwap (G : SimpleGraph V) (q : ℕ) (y : V → ℕ) : Option (V × Fin q) → V → ℕ
  | none => y
  | some (i, a) => kempeFlip G y i a.val

noncomputable def undoChange (q : ℕ) (y : V → ℕ) : Option (V × Fin q) → V → ℕ
  | none => y
  | some (i, a) => Function.update y i a.val

/-- Reverse the fill, the last swap, the recoloring and the first swap. -/
noncomputable def decode (G : SimpleGraph V) (q : ℕ) (y : V → ℕ) (r : Code V q) : V → ℕ :=
  undoSwap G q (undoChange q (undoSwap G q (Function.update y r.1 (blank q r.1)) r.2.2.2)
    r.2.2.1) r.2.1

omit [Fintype V] [DecidableEq V] in
theorem code_card (W : Type*) [Fintype W] (q : ℕ) :
    Fintype.card (Code W q) = Fintype.card W * (1 + Fintype.card W * q)^3 := by
  simp only [Code, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
  ring

end NoSpare.Brooks
