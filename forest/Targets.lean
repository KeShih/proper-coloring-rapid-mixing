import Targets.Family
import Targets.Factors
import Targets.Observations
import Targets.Estimator

/-! The complete statement surface. These are contracts, not proof certificates. -/
set_option autoImplicit false

namespace Forest

/-- The nine named conclusions, with the shared witnesses for M, N, O. -/
structure Appendix : Prop where
  h : H
  hprime : Hprime
  j : J
  k : K
  l : L
  mno : MNO
  p : P

/-- Independent main-text results discussed in the audit. -/
structure MainText : Prop where
  nonlinear : Nonlinear
  runningTime : Estimator114
  entropyRate : EntropyRate
  lower : GraphwiseLower

/-- A projection theorem only. It cannot be used without a proof of Appendix. -/
theorem Appendix.named (a : Appendix) : H ∧ Hprime ∧ J ∧ K ∧ L ∧ M ∧ N ∧ O ∧ P :=
  ⟨a.h, a.hprime, a.j, a.k, a.l, a.mno.toM, a.mno.toN, a.mno.toO, a.p⟩

end Forest
