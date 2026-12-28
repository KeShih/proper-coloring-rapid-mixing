import Targets.Mixing

/-! Proposition 7.2 and the weighted extension underpinning K. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest

variable {n q : ℕ}

structure ListModel (n q : ℕ) where
  G : Graph n
  palette : Fin n → Finset (Fin q)
  h : Fin n → Fin q → ℝ
  β : Fin n → Fin n → ℝ

namespace ListModel
variable (A : ListModel n q)

/-- Zero off the list. Only the edge factor of each unordered edge is read. -/
def weight : Weight n q :=
  fun x => (∏ i, if x i ∈ A.palette i then A.h i (x i) else 0) *
    ∏ e ∈ edges A.G, if x e.1 = x e.2 then A.β e.1 e.2 else 1

def data : Prop :=
  (∀ i, (A.palette i).Nonempty ∧ ∀ a ∈ A.palette i, 0 < A.h i a ∧ A.h i a ≤ 1) ∧
  ∀ i j, A.G.Adj i j → A.β i j = A.β j i ∧ 0 ≤ A.β i j ∧ A.β i j ≤ 1

def active (i : Fin n) : Prop := 1 < (A.palette i).card

def activity (i : Fin n) : ℝ := ∑ a ∈ A.palette i, A.h i a

def effective (i : Fin n) : ℝ := ∑ j ∈ nbr A.G i, (1 - A.β i j)

def spare (i : Fin n) : ℝ := A.activity i - A.effective i

def unionSize (S : Finset (Fin n)) : ℕ := (S.biUnion A.palette).card

def price (S : Finset (Fin n)) : ℝ :=
  if S.card = 1 then ∑ i ∈ S, A.activity i
  else ((A.unionSize S : ℝ) * (min S.card (A.unionSize S - 1) : ℕ))

def valid : Prop :=
  A.data ∧ 0 < mass A.weight ∧ ∀ i, A.active i → 0 ≤ A.spare i

end ListModel

structure Readings (n q : ℕ) where
  m : ℕ
  S : Fin m → Finset (Fin n)
  t : Fin m → ℝ
  u : Fin m → Weight n q

namespace Readings
variable (U : Readings n q)

def admissible (A : ListModel n q) : Prop :=
  (∀ j, (U.S j).Nonempty ∧ (∀ i ∈ U.S j, A.active i) ∧ 0 < U.t j ∧
    ∀ x y, (∀ i ∈ U.S j, x i = y i) → U.u j x = U.u j y) ∧
  ∀ i, A.active i → (∑ j, if i ∈ U.S j then U.t j else 0) ≤ A.spare i

/-- The coordinates are observation indices, not sites. Repetitions are legal. -/
abbrev Values (J : Finset (Fin U.m)) := ↥J → ℝ

/-- Each coordinate is in its own marginal range. The realizing configurations
need not agree, as required for the Cartesian product of the ranges. -/
def inRange (A : ListModel n q) (J : Finset (Fin U.m)) (v : U.Values J) : Prop :=
  ∀ j : ↥J, ∃ x, 0 < A.weight x ∧ U.u j.val x = v j

def separateLip (A : ListModel n q) (J : Finset (Fin U.m)) (Φ : U.Values J → ℝ) : Prop :=
  ∀ v w, U.inRange A J v → U.inRange A J w →
    ∀ j : ↥J, (∀ k, k ≠ j → v k = w k) → |Φ v - Φ w| ≤ |v j - w j|

def replace (J : Finset (Fin U.m)) (Φ : U.Values J → ℝ) : Weight n q :=
  fun x => Φ (fun j => U.u j.val x) + ∑ j ∈ (Finset.univ \ J), U.u j x

def cost (A : ListModel n q) : ℝ :=
  ∑ j, (A.price (U.S j) / U.t j) * var A.weight (U.u j)

end Readings

def NonlinearGeneral : Prop :=
  ∀ n q : ℕ, ∀ A : ListModel n q, A.valid →
    ∀ U : Readings n q, U.admissible A →
      ∀ J : Finset (Fin U.m), (∀ j ∈ J, (U.S j).card = 1) →
        ∀ Φ : U.Values J → ℝ, U.separateLip A J Φ →
          var A.weight (U.replace J Φ) ≤ U.cost A

def NonlinearProduct : Prop :=
  ∀ n q : ℕ, ∀ A : ListModel n q, A.valid →
    ∀ S : Finset (Fin n), (∀ i ∈ S, A.active i ∧ 0 < A.spare i) →
      ∀ g : Fin n → Fin q → ℝ, (∀ i ∈ S, ∀ a ∈ A.palette i, 0 ≤ g i a ∧ g i a ≤ 1) →
        var A.weight (fun x => ∏ i ∈ S, g i (x i)) ≤
          ∑ i ∈ S, (A.activity i / A.spare i) * var A.weight (fun x => g i (x i))

/-- Proposition 7.2, p. 24. Both the general and displayed product conclusions. -/
def Nonlinear : Prop := NonlinearGeneral ∧ NonlinearProduct

def robustDegree (A : ListModel n q) (B : Perturb n q) (i : Fin n) : ℝ :=
  A.effective i + ∑ j, if i ∈ B.scope j then
    ((B.scope j).card : ℝ) * A.unionSize (B.scope j) * B.α j else 0

/-- Proposition C.1. Additional intermediate target for K. -/
def WeightedPerturbations : Prop :=
  ∀ ζ η : ℝ, 0 < ζ → 0 < η → η < 1 → ∃ C : ℝ, 0 < C ∧
    ∀ n q : ℕ, 1 ≤ n → ∀ (A : ListModel n q) (B : Perturb n q), A.data → B.valid →
      let d := robustDegree A B
      let S := sInf (Set.range (fun i => A.activity i - d i))
      let D := sSup (Set.range d)
      0 < S → ζ * D ≤ S →
      (∀ e ∈ edges A.G, 1 - A.β e.1 e.2 ≤ (1 - η) * max 1 S) →
        0 < mass (B.tilt A.weight) ∧ pinnedBounds (B.tilt A.weight) C

end Forest
