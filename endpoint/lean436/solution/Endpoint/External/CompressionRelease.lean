import Endpoint.External.CompressionRare
import Endpoint.SupportReleaseExact

/-! # Lemma `lem:release` with required avoidance (exact supports)

The release lemma for exact supports, with the deleted site required to avoid
both colours, is `Endpoint.Support.exact_release` of the library (any
constant `C ≥ 9784`; three switches: direct, through an auxiliary row, and
through a nonneighbour, on the part of the family where `eq:rare` fails).
Here it is restated as `ExactRelease` with `K₀ = 9784`, and the constant is
named `releaseC`. `CompressionRare` gives an independent proof of the first
estimate of `eq:rare` on exact supports.
-/

open Finset ColoringFiveQuarters Endpoint.Release

namespace Endpoint.External.Compression

universe u

/-- Lemma `lem:release` for exact supports on every dense island. -/
theorem exact_release : ∃ K₀ : ℝ, 0 < K₀ ∧
    ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (P : Finset ℕ) (L : V → Finset ℕ) (d : ℕ) (a b : ℕ),
      Dense G P L d → a ≠ b → ExactRelease G L a b K₀ := by
  refine ⟨9784, by norm_num, ?_⟩
  intro V _ _ G _ P L d a b hd hab A B v hv hsize
  have h := Endpoint.Support.exact_release hd hab (le_refl (9784 : ℝ)) hsize hv
  unfold Endpoint.Support.price at h
  rw [Endpoint.Support.nonneighbors_eq] at h
  exact h

/-- The release constant. -/
noncomputable def releaseC : ℝ := Classical.choose exact_release.{u}

theorem releaseC_pos : 0 < releaseC.{u} := (Classical.choose_spec exact_release.{u}).1

theorem releaseC_spec {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {P : Finset ℕ} {L : V → Finset ℕ} {d : ℕ} (hd : Dense G P L d)
    {a b : ℕ} (hab : a ≠ b) : ExactRelease G L a b releaseC.{u} :=
  (Classical.choose_spec exact_release.{u}).2 G P L d a b hd hab

end Endpoint.External.Compression
