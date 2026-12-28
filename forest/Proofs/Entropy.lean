import Targets.Mixing
import Proofs.EntTensor
import Proofs.EntMove

/-! Section 14. The entropy constant is uniform in the graph and the palette.

The rate is `exp (5330 κ⁻² log (2/κ))` with `κ = ε/(1+ε)`. The singleton
projection of §12 has rates at least `κ²/32` at every pinning. For
`q - Δ ≥ (2048/κ²)²` the costs `(1 + √(d_j/(q-Δ)))^(2048/κ²)` satisfy the
deletion rule (EntPow). For smaller `q - Δ` the palette is bounded in terms of
`κ`, and the costs `A₀(1 + N_j)` of §13 apply with `k = ⌈64/κ²⌉` (EntSeq). The
archived space `V → ℕ` is translated to `Fin n → Fin q` in EntMove. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Solutions

theorem entropyRate : Forest.EntropyRate := by
  unfold Forest.EntropyRate
  refine ⟨5330, by norm_num, ?_⟩
  intro ε hε κ C n q G hq hεq
  have h1 : 0 < 1 + ε := by linarith
  have hk : 0 < κ := div_pos hε h1
  have hk1 : κ < 1 := (div_lt_one h1).mpr (by linarith)
  have hd : (G.maxDegree : ℝ) ≤ degMax G := Nat.cast_le.mpr Ent.maxDegree_eq
  have hκq : κ * q ≤ (q : ℝ) - G.maxDegree := by
    have h2 : κ * q = q - q / (1 + ε) := by
      show ε / (1 + ε) * q = q - q / (1 + ε)
      field_simp
      ring
    have h3 : (degMax G : ℝ) ≤ q / (1 + ε) := by
      rw [le_div_iff₀ h1]
      linarith
    linarith
  exact Ent.tensorizes_of_at (Ent.tensorization_explicit hk hk1 (Fin n) G q
    ((Nat.add_le_add_right Ent.maxDegree_eq 2).trans hq) hκq)

end Forest.Solutions
