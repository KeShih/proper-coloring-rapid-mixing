import Potts.Forest.Energy
import Potts.Toggle.Local

/-! # The retained-current edge toggle (FLAGS.md §2)

For a missing edge `e = uv` of the hard graph, write `H⁻ = hard S` and
`H⁺ = hard (insert e S)`. With `C^± = J_u^± + J_v^±`,
`2 Σ_{x ∈ Ω⁺} (L⁻ f x - L⁺ f x)² + C⁺ ≤ C⁻`.
Both new endpoint charges `C⁺` are retained. The cases are: one component
(cycle or equal parity), two frozen, one active and one frozen, two active
(merged) components, as in FLAGS.md §2.
-/

open Finset ColoringFiveQuarters

namespace Potts

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

set_option linter.unusedVariables false in
/-- The retained-current toggle. The genericity hypothesis `hg` is not needed by
the proof (ties only enlarge the old currents); it is kept in the frozen
statement. -/
theorem toggle (S : Finset (Sym2 V)) {u v : V} (huv : u ≠ v) (he : s(u, v) ∉ S)
    (L : V → Finset ℕ) {w : V → ℝ} (hw : ∀ i, 0 < w i) (hg : Endpoint.Palette.Generic w)
    (f : (V → ℕ) → ℝ) :
    2 * ∑ x ∈ Ω (hard (insert s(u, v) S)) L,
        (gen (hard S) L w f x - gen (hard (insert s(u, v) S)) L w f x) ^ 2 +
      (J (hard (insert s(u, v) S)) L w f u + J (hard (insert s(u, v) S)) L w f v) ≤
    J (hard S) L w f u + J (hard S) L w f v :=
  Toggle.toggle_general (Toggle.oneEdge_hard S huv) (Toggle.not_adj_hard S he) hw f

end

end Potts
