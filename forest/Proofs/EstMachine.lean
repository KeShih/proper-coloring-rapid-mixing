import Proofs.EstBudget
import Proofs.EstZeroTest

/-!
# Est: the last mile from a program to `Forest.Estimator114`

Everything in Proposition 11.4 that does **not** concern the implementation is
collected here.  `estimator114_of_program` takes

* the exact zero test (`Forest.zeroTest`, target (2) of the proposition),
* one fixed program `M` and budget `B` that report `Setup.output` on every
  tape, for every fuel beyond `B.atSize` of the input size,
* the relative-error guarantee of Proposition 11.3 for `Setup.output`,

and produces `Forest.Estimator114`.  The two remaining conjuncts of the target —
`tapeLength ≤ t` and the sharp bit bound — are discharged from
`Proofs/EstBudget.lean` and `Proofs/EstSteps.lean`, the `exactZeros` clause of
`Forest.estimate` from `Proofs/EstZeroTest.lean`, and the probability clause
from the hypothesis.  `merge` combines the tape budget with the budget of the
program, so the two can be developed independently.

Note that the probability hypothesis is needed only in the easy direction:
`Forest.relative` follows from the numeric bound without knowing that `Bit.rat`
is injective, because `chance` is monotone.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Est
open Forest Forest.Estimator

/-! ### Monotonicity of the counting measure -/

/-- A larger event has a larger chance.  (Named apart from any later general
development of `chance`.) -/
theorem chance_mono_of_imp {b : ℕ} {P Q : Bit.Tape b → Prop}
    (h : ∀ u, P u → Q u) : Bit.chance P ≤ Bit.chance Q := by
  have hcard : (Finset.univ.filter P).card ≤ (Finset.univ.filter Q).card := by
    refine Finset.card_le_card ?_
    intro u hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h u (Finset.mem_filter.mp hu).2⟩
  have hcast : ((Finset.univ.filter P).card : ℝ) ≤ ((Finset.univ.filter Q).card : ℝ) := by
    exact_mod_cast hcard
  have h2 : (0 : ℝ) < 2 ^ b := by positivity
  have := mul_le_mul_of_nonneg_right hcast (le_of_lt (inv_pos.mpr h2))
  simpa [Bit.chance, div_eq_mul_inv] using this

/-! ### Merging two budgets -/

/-- A budget dominating both `B` and `B'`. -/
def merge (B B' : Bit.Budget) : Bit.Budget :=
  ⟨(B.coeff + 1) * (B'.coeff + 1) - 1, max B.power B'.power⟩

theorem left_le_merge (B B' : Bit.Budget) (k : ℕ) :
    B.atSize k ≤ (merge B B').atSize k := by
  refine atSize_mono ?_ (le_max_left _ _) k
  have hb : B.coeff + 1 ≤ (B.coeff + 1) * (B'.coeff + 1) := by simp
  show B.coeff ≤ (B.coeff + 1) * (B'.coeff + 1) - 1
  set P := (B.coeff + 1) * (B'.coeff + 1) with hP
  omega

theorem right_le_merge (B B' : Bit.Budget) (k : ℕ) :
    B'.atSize k ≤ (merge B B').atSize k := by
  refine atSize_mono ?_ (le_max_right _ _) k
  have hb : B'.coeff + 1 ≤ (B.coeff + 1) * (B'.coeff + 1) := by simp
  show B'.coeff ≤ (B.coeff + 1) * (B'.coeff + 1) - 1
  set P := (B.coeff + 1) * (B'.coeff + 1) with hP
  omega

/-! ### The last mile -/

/-- **From an implementation to Proposition 11.4.**  The implementation is only
asked to report `Setup.output` on every tape within the budget `B`; the tape
length, the sharp bit bound and the exact zero test are supplied here. -/
theorem estimator114_of_program
    (hzero : zeroTest CountInput.problem CountInput.valid)
    (M : Bit.Program) (B : Bit.Budget)
    (hrun : ∀ g : CountInput, g.valid → ∀ η δ : ℚ, unitError η → unitError δ →
      ∀ fuel : ℕ,
        B.atSize ((randInput g.word η δ).length + ⌈1 / η⌉₊ + precision δ) ≤ fuel →
        ∀ u : Bit.Tape (Estimator.Setup.tapeLength ⟨g, η, δ⟩),
          M.run fuel (randInput g.word η δ) (List.ofFn u)
            = some (Bit.rat ((⟨g, η, δ⟩ : Estimator.Setup).output (List.ofFn u))))
    (hgood : ∀ g : CountInput, g.valid → ∀ η δ : ℚ, unitError η → unitError δ →
      1 - (δ : ℝ) ≤ Bit.chance (fun u : Bit.Tape (Estimator.Setup.tapeLength ⟨g, η, δ⟩) =>
        |((⟨g, η, δ⟩ : Estimator.Setup).output (List.ofFn u) : ℚ) - g.Z| ≤ η * g.Z)) :
    Estimator114 := by
  refine ⟨hzero, M, merge B tapeBudget, tapeConst, tapeConst_pos, ?_⟩
  intro g hg η δ hη hδ
  obtain ⟨hη0, hη1⟩ := hη
  obtain ⟨hδ0, hδ1⟩ := hδ
  have hrun3 := hrun g hg η δ ⟨hη0, hη1⟩ ⟨hδ0, hδ1⟩ _ (left_le_merge B tapeBudget _)
  refine ⟨?_, ?_, hrun3, ?_, ?_⟩
  · exact le_trans (tapeLength_le_budget ⟨g, η, δ⟩ hη0 hη1 hδ0 hδ1)
      (right_le_merge B tapeBudget _)
  · exact tapeLength_sharpLimit ⟨g, η, δ⟩ hη0 hη1 hδ0 hδ1
  · intro u
    refine ⟨_, hrun3 u, ?_, ?_⟩
    · exact (output_nonneg_and_zero_iff ⟨g, η, δ⟩ hg hη0 hη1 _).1
    · intro _
      exact (output_nonneg_and_zero_iff ⟨g, η, δ⟩ hg hη0 hη1 _).2
  · refine le_trans (hgood g hg η δ ⟨hη0, hη1⟩ ⟨hδ0, hδ1⟩) (chance_mono_of_imp ?_)
    intro u hu
    exact ⟨_, hrun3 u, hu⟩

end Forest.Est
