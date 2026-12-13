import Potts.Hardness.Reduction

/-!
# Layer (iii): the complexity-theoretic reading

Root module of the complexity layer. No complexity class is formalised here, and no
complexity statement is assumed as an axiom. The module states the two promise problems
formally and restates the layer-(i) theorem as a gap-preserving map between them.

## The external premise (P1), documented only

**(P1) Bounded-degree MaxCut gap hardness.** There are a degree bound `d₀` (three
suffices) and constants `0 < a < b ≤ 1` such that the promise problem
`MaxCutGap d₀ a b` — given a finite simple graph `D` of maximum degree at most `d₀`
without isolated vertices and with `m > 0` edges, decide whether `MaxCut(D) ≥ b m`
(`MaxCutYes`) or `MaxCut(D) ≤ a m` (`MaxCutNo`) — is NP-hard. Source: Theorem 5.1 of
the bounded-degree multicut paper cited in `../audit/CUT.md` and audit correction 5
(https://www.cis.upenn.edu/~sanjeev/papers/journal_dir_multicut.pdf#page=24); see also
Alimonti–Kann, and Galanis–Štefankovič–Vigoda, arXiv:1305.2902. (P1) is used by no
formal statement of this development.

## The complexity reading of the formal theorem

`gapMaxCut_to_pottsThreshold` gives, for fixed `q, Δ, B` and assuming (P2), a map
`D ↦ (H(D), U^N V^m)` with `H(D)` simple, triangle-free and `Δ`-regular, such that every
`exp(η n)`-approximation of `Z_{H(D)}` exceeds the threshold on `MaxCutYes` instances and
does not exceed it on `MaxCutNo` instances. Two facts outside the formal statement
complete the classical argument:

* *Runtime (informal).* `D ↦ H(D)` copies fixed finite pieces (the gadget graph `G_*`,
  `z'`, `k`, `w₁, w₂, w₃`) along `D`; its output has `N g ≤ C m` vertices
  (formal), and the threshold `U^N V^m` has `O(m)` bits for fixed rationals `U, V`
  (formal: `U, V : ℚ`). Computing both is polynomial time.
* *(P1)* as above.

Together: approximating `Z_H` within `exp(η |V(H)|)` on simple triangle-free `Δ`-regular
graphs is NP-hard, for each fixed `q, Δ ≥ 3` and real `0 ≤ B < 1` with `q < (1 - B) Δ`.
(P2) on this range is `Potts.Hardness.Ports.portEstimateClaim` (layer (ii), root
`Potts/Hardness/Ports/Main.lean`); the (P2)-free statement is
`gapMaxCut_to_pottsThreshold_below` in `Potts/Hardness/Unconditional.lean`. The formal
reduction map numbers the incidences at each logical vertex by a choice (`incEquiv`); an
algorithm fixes one numbering, e.g. from the order on `W`.
-/

open Finset
open scoped Classical

namespace Potts.Hardness

noncomputable section

variable {W : Type*} [Fintype W]

/-- The input promise of `MaxCutGap d₀ a b`: maximum degree at most `d₀`, no isolated
vertices, at least one edge. -/
def MaxCutInput (d₀ : ℕ) (D : SimpleGraph W) : Prop :=
  (∀ w, D.degree w ≤ d₀) ∧ (∀ w, 0 < D.degree w) ∧ 0 < #D.edgeFinset

/-- YES instances of `MaxCutGap d₀ a b`: `MaxCut(D) ≥ b m`. -/
def MaxCutYes (d₀ : ℕ) (b : ℝ) (D : SimpleGraph W) : Prop :=
  MaxCutInput d₀ D ∧ b * #D.edgeFinset ≤ maxCut D

/-- NO instances of `MaxCutGap d₀ a b`: `MaxCut(D) ≤ a m`. -/
def MaxCutNo (d₀ : ℕ) (a : ℝ) (D : SimpleGraph W) : Prop :=
  MaxCutInput d₀ D ∧ (maxCut D : ℝ) ≤ a * #D.edgeFinset

/-- `Zhat` approximates the Potts partition function of `H` within `exp(η |V(H)|)`. -/
def IsApprox (q : ℕ) (B η : ℝ) {V : Type*} [Fintype V] (H : SimpleGraph V) (Zhat : ℝ) :
    Prop :=
  Real.exp (-(η * Fintype.card V)) * pottsZ q B H ≤ Zhat ∧
    Zhat ≤ Real.exp (η * Fintype.card V) * pottsZ q B H

/-- The reduction of layer (i) as a gap-preserving map from `MaxCutGap d₀ a b` to the
threshold-approximation problem for the Potts partition function on simple
triangle-free `Δ`-regular graphs. -/
theorem gapMaxCut_to_pottsThreshold {q Δ : ℕ} {B : ℝ} (hP2 : PortEstimate q Δ B)
    (hq : 2 ≤ q) (hB0 : 0 ≤ B) (hB1 : B < 1) (d₀ : ℕ) {a b : ℝ} (hab : a < b) :
    ∃ (R : ReductionData q Δ B) (C : ℕ) (η : ℝ) (U V : ℚ), 0 < η ∧ 0 < U ∧ 0 < V ∧
      ∀ {W : Type} [Fintype W] [LinearOrder W] (D : SimpleGraph W), MaxCutInput d₀ D →
        (R.graph D).CliqueFree 3 ∧ (R.graph D).IsRegularOfDegree Δ ∧
        Fintype.card (LVert D R.z' × Fin R.F.g) ≤ C * #D.edgeFinset ∧
        (MaxCutYes d₀ b D → ∀ Zhat, IsApprox q B η (R.graph D) Zhat →
          (U : ℝ) ^ R.N D * (V : ℝ) ^ #D.edgeFinset < Zhat) ∧
        (MaxCutNo d₀ a D → ∀ Zhat, IsApprox q B η (R.graph D) Zhat →
          ¬ (U : ℝ) ^ R.N D * (V : ℝ) ^ #D.edgeFinset < Zhat) := by
  obtain ⟨R, C, η, U, V, hη, hU, hV, hred⟩ := maxCut_gap_reduction hP2 hq hB0 hB1 d₀ hab
  refine ⟨R, C, η, U, V, hη, hU, hV, fun {W} _ _ D hD => ?_⟩
  obtain ⟨hcf, hreg, hcard, hsize, hdec⟩ := hred D hD.1 hD.2.1 hD.2.2
  have happrox : ∀ Zhat, IsApprox q B η (R.graph D) Zhat →
      Real.exp (-(η * (R.N D * R.F.g))) * pottsZ q B (R.graph D) ≤ Zhat ∧
        Zhat ≤ Real.exp (η * (R.N D * R.F.g)) * pottsZ q B (R.graph D) := by
    intro Zhat h
    have hc : ((Fintype.card (LVert D R.z' × Fin R.F.g) : ℕ) : ℝ) = R.N D * R.F.g := by
      rw [hcard]; push_cast; ring
    unfold IsApprox at h
    rw [hc] at h
    exact h
  refine ⟨hcf, hreg, hcard ▸ hsize, fun hyes Zhat hZ => ?_, fun hno Zhat hZ => ?_⟩
  · exact (hdec Zhat (happrox Zhat hZ).1 (happrox Zhat hZ).2).1 hyes.2
  · exact not_lt.2 ((hdec Zhat (happrox Zhat hZ).1 (happrox Zhat hZ).2).2 hno.2)

end

end Potts.Hardness
