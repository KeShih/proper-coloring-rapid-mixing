import Potts.Mixing.HeatBath

/-! # Critical single-site heat-bath mixing for antiferromagnetic Potts

Fix `q ≥ 1`, a common factor `0 < B ≤ 1` (positive temperature), and a
finite simple graph with `(1 - B) deg v ≤ q` at every site (equality
allowed). The Potts law `μ(x) ∝ B^{#monochromatic edges}` on `[q]^V` is the
List Potts law with lists `range q` and factors `B`, whose local condition
is exactly `(1 - B) deg v ≤ q`. The uniform-site heat bath mixes from every
start: `TV(P^t(x₀, ·), μ) ≤ ε` for
`t ≥ ⌈n D ((m log(1/B) + n log q) / 2 + log(1/ε))⌉`,
`D = exp((4(q-1)/B) (1 + log₊ (m (1 - B) / (4 (q - 1))))) ≤ e^K (m+1)^K`,
`K = 4 (q - 1) / B`.
-/

open Finset ColoringFiveQuarters

namespace Potts

open Loc

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Homogeneous corollary: critical antiferromagnetic Potts at positive temperature. -/
theorem critical_potts_mixing [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {q : ℕ} (hq : 0 < q) {B : ℝ} (hB0 : 0 < B) (hB1 : B ≤ 1)
    (hdeg : ∀ v, (1 - B) * (G.degree v : ℝ) ≤ q)
    {ε : ℝ} (hε : 0 < ε) {x₀ : V → ℕ} (hx₀ : x₀ ∈ cube q) {t : ℕ}
    (ht : mixTime (Fintype.card V) G.edgeFinset.card q B ε
      (critD q B G.edgeFinset.card) ≤ t) :
    tvDist (cube q) (heatPow (fun _ => range q) (pw G (fun _ => B) (fun _ => range q)) t x₀)
      (normLaw (cube q) (pw G (fun _ => B) (fun _ => range q))) ≤ ε := by
  have hspare : ∀ v, ∑ e ∈ G.incidenceFinset v, (1 - B) ≤ ((range q).card : ℝ) := by
    intro v
    rw [sum_const, SimpleGraph.card_incidenceFinset_eq_degree, card_range, nsmul_eq_mul,
      mul_comm]
    exact hdeg v
  exact list_potts_mixing G (L := fun _ => range q) (B := fun _ => B) (q := q)
    (fun _ => subset_rfl) (fun _ => nonempty_range_iff.2 hq.ne') hB0
    (fun _ _ => ⟨le_rfl, hB1⟩) hspare hε hx₀ ht

end Potts
