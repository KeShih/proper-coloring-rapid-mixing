import Targets.Complexity

/-! Theorem L. A factor is an occurrence, so repeated scopes are allowed.
The explicit row list is checked for complete, duplicate-free coverage.
An arity-r table is NEVER expanded to all configurations of the graph. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest

structure Factor {n : ℕ} (d : Fin n → ℕ) where
  arity : ℕ
  site : Fin arity → Fin n
  forced : Bool
  rows : List ((j : Fin arity) → Fin (d (site j)))
  entry : ((j : Fin arity) → Fin (d (site j))) → ℚ

namespace Factor
variable {n : ℕ} {d : Fin n → ℕ} (F : Factor d)

abbrev Row := (j : Fin F.arity) → Fin (d (F.site j))

def word : Bit.Bits :=
  Bit.nat F.arity ++ Bit.vec (fun j => Bit.nat (F.site j).val) ++ [F.forced] ++
    Bit.seq (F.rows.map (fun x => Bit.config (d := d ∘ F.site) x ++ Bit.rat (F.entry x)))

def present (i : Fin n) : Prop := ∃ j, F.site j = i

def valid : Prop :=
  2 ≤ F.arity ∧ Function.Injective F.site ∧
  F.rows.Nodup ∧ (∀ x : F.Row, x ∈ F.rows) ∧
  (∀ x : F.Row, 0 ≤ F.entry x) ∧
  (F.forced = false → ∀ x : F.Row, 0 < F.entry x)

/-- Swap only the selected row argument, leaving all other coordinates fixed. -/
def ratio (j : Fin F.arity) (x y : F.Row) : ℝ :=
  (F.entry x : ℝ) * (F.entry y : ℝ) /
    ((F.entry (Function.update x j (y j)) : ℝ) *
      (F.entry (Function.update y j (x j)) : ℝ))

def gamma : ℝ :=
  sSup (insert (1 : ℝ) {r | ∃ j x y, r = F.ratio j x y})

def strength : ℝ :=
  if F.forced then 1 else Real.tanh (Real.log F.gamma / 4)

def admissible (k : ℕ) (Θ : ℝ) : Prop :=
  F.valid ∧ (F.forced = true ∨ (F.arity ≤ k ∧ F.strength ≤ Θ))

end Factor

structure FactorInput where
  n : ℕ
  d : Fin n → ℕ
  activity : (i : Fin n) → Fin (d i) → ℚ
  count : ℕ
  factor : Fin count → Factor d

namespace FactorInput
variable (g : FactorInput)

def word : Bit.Bits :=
  Bit.nat g.n ++ Bit.vec (fun i => Bit.nat (g.d i) ++
    Bit.vec (fun a => Bit.rat (g.activity i a))) ++
  Bit.vec fun f => (g.factor f).word

def law : Law FactorInput where
  Ω s := Config s.d
  finite _ := inferInstance
  code _ := Bit.config
  weight s x := (∏ i, s.activity i (x i)) *
    ∏ f, (s.factor f).entry (fun j => x ((s.factor f).site j))

def problem := law.problem word FactorInput.n

/-- Non-incidences have zero rows and columns. The multiplier belongs to
the NEW factor, which must differ from the preceding occurrence. -/
def N (u v : Fin g.count × Fin g.n) : ℝ :=
  let F := g.factor u.1
  let G := g.factor v.1
  if F.present u.2 ∧ u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ G.present u.2 ∧ G.present v.2
    then G.strength else 0

def promised (k : ℕ) (Θ D : ℝ) (s : FactorInput) : Prop :=
  (∀ i a, 0 ≤ s.activity i a) ∧
  (∀ f, (s.factor f).admissible k Θ) ∧ radiusLE s.N D

/-- Uniform two-color activity, one symmetric binary matrix on all edges.
The arity and alphabet equalities justify the casts to Fin 2. -/
def binary (A : Fin 2 → Fin 2 → ℚ) (s : FactorInput) : Prop :=
  ∃ hd : ∀ i, s.d i = 2, (∀ i a, s.activity i a = 1) ∧
    ∀ f, ∃ he : (s.factor f).arity = 2, ∀ x : (s.factor f).Row,
      let u := Fin.cast he.symm 0
      let v := Fin.cast he.symm 1
      (s.factor f).entry x =
        A (Fin.cast (hd _) (x u)) (Fin.cast (hd _) (x v))

end FactorInput

def L_easy (k : ℕ) (Θ : ℝ) : Prop :=
  countAndSample FactorInput.law FactorInput.word FactorInput.n
    (FactorInput.promised k Θ 1)

def L_hard (k : ℕ) (Θ : ℝ) : Prop :=
  ∀ D : ℝ, 1 < D → ∃ A : Fin 2 → Fin 2 → ℚ,
    (∀ i j, A i j = A j i ∧ 0 ≤ A i j) ∧
    expHard .randomized FactorInput.problem (fun g =>
      FactorInput.promised k Θ D g ∧ FactorInput.binary A g)

/-- L, p. 79. The weak spectral inequality includes equality.
The bound k applies only to factors not designated as unit strength. -/
def L : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ Θ : ℝ, 0 < Θ → Θ < 1 → L_easy k Θ ∧ L_hard k Θ

end Forest
