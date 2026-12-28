import Targets.Finite

/-! Finite laws use nonnegative unnormalized weights. All worst starts are
taken in their support, including at zero temperature. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest

abbrev Weight (n q : ℕ) := Coloring n q → ℝ
abbrev Transition (n q : ℕ) := Coloring n q → Coloring n q → ℝ

variable {n q : ℕ}

def mass (W : Weight n q) : ℝ := ∑ x, W x

def prob (W : Weight n q) (x : Coloring n q) : ℝ := W x / mass W

def expect (W : Weight n q) (f : Weight n q) : ℝ := ∑ x, prob W x * f x

def var (W f : Weight n q) : ℝ := expect W (fun x => (f x - expect W f)^2)

def pottsWeight (G : Graph n) (q : ℕ) (β : ℝ) : Weight n q :=
  fun x => β ^ mono G x

def agreeOff (s : Finset (Fin n)) (x y : Coloring n q) : Prop :=
  ∀ i, i ∉ s → x i = y i

/-- One conditional redraw of a block. Rows outside the support do not
affect any of the conclusions. -/
def redraw (W : Weight n q) (s : Finset (Fin n)) : Transition n q :=
  fun x y => if agreeOff s x y then
    W y / (∑ z, if agreeOff s x z then W z else 0) else 0

def single (W : Weight n q) (S : Finset (Fin n)) : Transition n q :=
  fun x y => (∑ i ∈ S, redraw W {i} x y) / (S.card : ℝ)

/-- A frozen assignment is read only outside S. Feasibility is positive mass. -/
def pin (W : Weight n q) (S : Finset (Fin n)) (a : Coloring n q) : Weight n q :=
  fun x => if agreeOff S x a then W x else 0

def pairStep (G : Graph n) (q : ℕ) (β η : ℝ) : Transition n q :=
  let W := pottsWeight G q β
  fun x y => (∑ i : Fin n,
    let A := nbr G i
    if A.Nonempty then
      (1 - η) * redraw W {i} x y + η * (∑ j ∈ A, redraw W {i,j} x y) / (A.card : ℝ)
    else redraw W {i} x y) / (n : ℝ)

def proposalStep (G : Graph n) (q : ℕ) : Transition n q :=
  fun x y => (∑ i : Fin n, ∑ a : Fin q,
    let z := Function.update x i a
    let next := if mono G z = 0 then z else x
    if next = y then (1 : ℝ) else 0) / ((n : ℝ) * q)

def steps (K : Transition n q) : ℕ → Transition n q
  | 0 => fun x y => if x = y then 1 else 0
  | t + 1 => fun x y => ∑ z, steps K t x z * K z y

def near (W : Weight n q) (K : Transition n q) (δ : ℝ) (t : ℕ) : Prop :=
  ∀ x, 0 < W x → (∑ y, |steps K t x y - prob W y|) / 2 ≤ δ

def firstTime (W : Weight n q) (K : Transition n q) (δ : ℝ) (t : ℕ) : Prop :=
  IsLeast {s | near W K δ s} t

def mixesBy (W : Weight n q) (K : Transition n q) (δ R : ℝ) : Prop :=
  ∃ t : ℕ, firstTime W K δ t ∧ (t : ℝ) ≤ R

/-- Also meaningful when the chain never mixes. -/
def needsTime (W : Weight n q) (K : Transition n q) (δ R : ℝ) : Prop :=
  ∀ t : ℕ, near W K δ t → R ≤ (t : ℝ)

def reducible (W : Weight n q) (K : Transition n q) : Prop :=
  ∃ x y, 0 < W x ∧ 0 < W y ∧ ∀ t : ℕ, steps K t x y = 0

def xlog (t : ℝ) : ℝ := t * Real.log t

def entropy (W f : Weight n q) : ℝ :=
  expect W (fun x => xlog (f x)) - xlog (expect W f)

/-- Average entropy on the conditional fiber at i. -/
def siteEntropy (W f : Weight n q) (i : Fin n) : ℝ :=
  expect W fun x => entropy (redraw W {i} x) f

def tensorizes (W : Weight n q) (S : Finset (Fin n)) (C : ℝ) : Prop :=
  ∀ f : Weight n q, (∀ x, 0 ≤ f x) →
    entropy W f ≤ C * ∑ i ∈ S, siteEntropy W f i

def nlog (n : ℕ) (δ : ℝ) : ℝ := (n : ℝ) * Real.log (n / δ)

def surplus (ε : ℝ) (Δ q : ℕ) (β : ℝ) : Prop :=
  2 ≤ q ∧ 0 ≤ β ∧ β ≤ 1 ∧ (1 + ε) * (1 - β) * Δ ≤ (q : ℝ)

def allowed (ε : ℝ) (Δ q : ℕ) (β : ℝ) : Prop :=
  surplus ε Δ q β ∧ ¬ (q = Δ + 1 ∧ ε * Δ ≤ 1)

/-- Thermodynamic definition of tensorization plus mixing under every feasible
pinning. The count in the bound is the number of coordinates left free. -/
def pinnedBounds (W : Weight n q) (C : ℝ) : Prop :=
  ∀ (S : Finset (Fin n)) (a : Coloring n q), S.Nonempty → 0 < mass (pin W S a) →
    let p := pin W S a
    tensorizes p S C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1/2 →
      mixesBy p (single p S) δ (C * nlog S.card δ)

end Forest
