import Endpoint.ActualExploreDefs
import Endpoint.External.RouteExploreDefs

/-! # Admissible route inputs outside the common exceptional set -/

namespace Endpoint.ActualExplore.Setup

open Finset ColoringFiveQuarters External External.Discovery

variable {W : Type*} [Fintype W] [LinearOrder W]
    {G : SimpleGraph W} [DecidableRel G.Adj] {q : ℕ} (P : Setup G q)

/-- The only condition on singleton palettes is the independent lower
bound on their available colors. The exploration charges none of it. -/
theorem good_of_not_bad (K : Constants) {L a b : ℕ} (ha : a < q) (hb : b < q)
    (hab : a ≠ b) {J : Finset W} (hJ : J ⊆ P.F.S \ P.F.low P.ζ) (hk : J.card ≤ K.k0)
    {j : W} (hj : j ∈ (P.explorer a b hab J hJ).core) {X : W → ℕ}
    (hX : X ∈ Ω G (unifList q)) (hm : X j = a ∨ X j = b) (hbad : X ∉ P.bad K L)
    (hf : ∀ s ∈ P.F.S, 2 * (K.af * q) ≤ ((avail G (unifList q) X s).card : ℝ)) :
    RouteExplore.Good (P.explorer a b hab J hJ) K j L X := by
  have h := P.no_violation K ha hb hab hJ hk hj hX hm hbad
  exact ⟨hX, hm, le_of_not_gt fun e => h (.inl e), le_of_not_gt fun e => h (.inr (.inl e)),
    le_of_not_gt fun e => h (.inr (.inr e)), hf⟩

end Endpoint.ActualExplore.Setup
