import Targets.Chains

/-! Section 15 and Appendix A and C. Constants precede every graph parameter. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest

/-- U(n,Δ) does not involve q, β, η or the target error. A final incomplete
block consists of isolated vertices, never a smaller clique. -/
def cliqueUnion (n Δ : ℕ) : Graph n where
  Adj i j := i ≠ j ∧ i.val / (Δ+1) = j.val / (Δ+1) ∧ i.val / (Δ+1) < n / (Δ+1)
  symm := by
    constructor
    intro i j h
    exact ⟨Ne.symm h.1, h.2.1.symm, h.2.1 ▸ h.2.2⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def rate (Δ q : ℕ) (β η : ℝ) : ℝ := if q = Δ + 1 then β + η else 1

def J_zero : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ n Δ q : ℕ, Δ < n → ∀ β η : ℝ,
    surplus ε Δ q β → 0 ≤ η → η ≤ 1 → rate Δ q β η = 0 →
    let U := cliqueUnion n Δ
    reducible (pottsWeight U q β) (pairStep U q β η)

def J_upper (n Δ q : ℕ) (β η δ C : ℝ) : Prop :=
  ∀ G : Graph n, degMax G ≤ Δ →
    0 < mass (pottsWeight G q β) ∧
    mixesBy (pottsWeight G q β) (pairStep G q β η) δ (C * nlog n δ / rate Δ q β η)

def J_lower (n Δ q : ℕ) (β η δ c : ℝ) : Prop :=
  let U := cliqueUnion n Δ
  degMax U ≤ Δ ∧
  ∃ t : ℕ, firstTime (pottsWeight U q β) (pairStep U q β η) δ t ∧
    c * nlog n δ / rate Δ q β η ≤ (t : ℝ)

def J_positive : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (c C : ℝ) (n₀ : ℕ), 0 < c ∧ 0 < C ∧
    ∀ n Δ q : ℕ, n₀ ≤ n → Δ < n → ∀ β η δ : ℝ,
      surplus ε Δ q β → 0 ≤ η → η ≤ 1 → 0 < rate Δ q β η →
      0 < δ → δ ≤ 1/4 → J_upper n Δ q β η δ C ∧ J_lower n Δ q β η δ c

/-- J, p. 60. Upper bound on every graph and a matching lower bound on
an explicit member of the same class express the maximum without a supremum. -/
def J : Prop := J_zero ∧ J_positive

/-- A finite collection, possibly containing the same support multiple times.
Locality is an equality on configurations agreeing on the named support. -/
structure Perturb (n q : ℕ) where
  m : ℕ
  scope : Fin m → Finset (Fin n)
  α : Fin m → ℝ
  R : Fin m → Weight n q

variable {n q : ℕ}

namespace Perturb
variable (B : Perturb n q)

def valid : Prop :=
  ∀ j, 2 ≤ (B.scope j).card ∧ 0 ≤ B.α j ∧ B.α j < 1 ∧
    (∀ x, 1 - B.α j ≤ B.R j x ∧ B.R j x ≤ 1) ∧
    ∀ x y, (∀ i ∈ B.scope j, x i = y i) → B.R j x = B.R j y

def load (i : Fin n) : ℝ :=
  ∑ j, if i ∈ B.scope j then ((B.scope j).card : ℝ) * B.α j else 0

def tilt (W : Weight n q) : Weight n q := fun x => W x * ∏ j, B.R j x

end Perturb

/-- K, p. 63. The degree and slack use the original graph. The size used
by pinnedBounds is the number of coordinates that remain free. -/
def K : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ n q : ℕ, 1 ≤ n → ∀ (G : Graph n) (β : ℝ), allowed ε (degMax G) q β →
      ∀ B : Perturb n q, B.valid → (∀ i, B.load i ≤ ε / (4 * (1 + ε))) →
        let W := B.tilt (pottsWeight G q β)
        0 < mass W ∧ pinnedBounds W C

abbrev BlockLaw (n : ℕ) := Finset (Fin n) → ℝ

def legalBlocks (G : Graph n) (b : BlockLaw n) : Prop :=
  (∀ s, 0 ≤ b s) ∧ (∑ s, b s) = 1 ∧
  (∀ s, 0 < b s → (∃ i, s = {i}) ∨ (∃ i j, G.Adj i j ∧ s = {i,j})) ∧
  ∀ i : Fin n, (∑ s, if i ∈ s then b s else 0) ≤ 2 / (n : ℝ)

def blockStep (W : Weight n q) (b : BlockLaw n) : Transition n q :=
  fun x y => ∑ s, b s * redraw W s x y

/-- §15, pp. 45–46. No exclusion of the exceptional pairs on this lower
side. No irreducibility hypothesis. The quantifier covers all starting tests
of the worst-start mixing time, not just a specially constructed graph. -/
def GraphwiseLower : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (c : ℝ) (n₀ : ℕ), 0 < c ∧
    ∀ n q : ℕ, n₀ ≤ n → 1 ≤ n → ∀ (G : Graph n) (δ : ℝ), 0 < δ → δ ≤ 1/4 →
      let R := c * nlog n δ
      ((degMax G + 2 ≤ q ∧ (1 + ε) * degMax G ≤ (q : ℝ)) →
        needsTime (pottsWeight G q 0) (proposalStep G q) δ R) ∧
      (∀ β : ℝ, surplus ε (degMax G) q β →
        let W := pottsWeight G q β
        needsTime W (single W Finset.univ) δ R ∧
        ∀ b : BlockLaw n, legalBlocks G b → needsTime W (blockStep W b) δ R)

/-- §14. An absolute multiplicative constant inside the exponent. -/
def EntropyRate : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ ε : ℝ, 0 < ε →
    let κ := ε / (1 + ε)
    let C := Real.exp (A * (κ⁻¹)^2 * Real.log (2 / κ))
    ∀ n q : ℕ, ∀ G : Graph n, degMax G + 2 ≤ q →
      (1 + ε) * degMax G ≤ (q : ℝ) →
      tensorizes (pottsWeight G q 0) Finset.univ C

end Forest
