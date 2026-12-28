import Targets.Mixing
import Proofs.Frozen
import Proofs.Lower
import Proofs.JPositive

/-! Theorem J, p. 60. The constants depend on ε only. The change of representation is in Proofs.Transport. -/
set_option autoImplicit false
noncomputable section
namespace Forest.Solutions

theorem j_zero : Forest.J_zero := by
  unfold Forest.J_zero
  intro ε hε n Δ q hn β η hq hη hη1 hr
  unfold rate at hr
  split_ifs at hr with hqΔ
  · subst hqΔ
    obtain ⟨h2, hβ, -, -⟩ := hq
    obtain rfl : β = 0 := by linarith
    obtain rfl : η = 0 := by linarith
    exact Frozen.reducible_cliqueUnion (by omega) hn
  · exact absurd hr one_ne_zero

theorem j_positive : Forest.J_positive := Forest.JPos.of_lower lower

theorem j : Forest.J := ⟨j_zero, j_positive⟩

end Forest.Solutions
