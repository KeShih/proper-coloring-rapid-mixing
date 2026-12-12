import Endpoint.ActualExploreDefs
import Endpoint.ActualExploreChoice

/-! # A single reference choice of exploration constants -/

namespace Endpoint.ActualExplore.Setup

open Finset External.Discovery

variable {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} [DecidableRel G.Adj] {q : ℕ} (P : Setup G q)

/-- The reference pair merely records the geometric inequalities.
Its colors need not be in the palette. -/
noncomputable def base := P.explorer 0 1 (by decide) ∅ (empty_subset _)

theorem choice {K : Constants} (h : Choice P.base K) {a b : ℕ} (hab : a ≠ b)
    {J : Finset W} (hJ : J ⊆ P.F.S \ P.F.low P.ζ) (hk : J.card ≤ K.k0) :
    Choice (P.explorer a b hab J hJ) K :=
  choice_transfer h rfl rfl rfl rfl rfl hk

theorem C2_nonneg {K : Constants} (h : Choice P.base K) : 0 ≤ K.C2 P.F.η := by
  have hc := h.CH
  have hr : 0 ≤ K.Root P.F.η := le_max_of_le_right (zero_le_one.trans h.R_ge_one)
  unfold Constants.C2 Constants.δ
  positivity

end Endpoint.ActualExplore.Setup
