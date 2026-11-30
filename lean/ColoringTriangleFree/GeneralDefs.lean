import ColoringTriangleFree.Comparison
import ColoringFiveQuarters.Consequences

/-!
# Sections 5-6 (general graphs): definitions and statement of the pressure bound

* `psiFun`: `ψ(y) = (1 + y) ln(1 + y)/y` for `y > 0`, `ψ(0) = 1`.
* `Admissible F L Δ v b C`: `b` is an admissible threshold at `v` with constant `C`
  (Definition "Admissible threshold" of the paper):
  `E[1{a_v < 1 + bΔ} g²] ≤ C (D(g)/Δ + ‖g‖²/Δ²)` for all `g`.
* `pressureY`, `pressureM`, `pressureOut`: the quantities `y_i`, `M` and the output threshold
  `(M/Δ) exp(-(1/M) ∑_{i ∈ X} ψ(y_i)) - δ` of Theorem P.
* `PressureBound`: the statement of **Theorem P (pressure bound)** as a proposition.
-/

open scoped BigOperators
open Finset
open ColoringFiveQuarters

namespace ColoringTriangleFree

/-- `ψ(y) = (1 + y) ln(1 + y)/y` for `y > 0` and `ψ(0) = 1`. -/
noncomputable def psiFun (y : ℝ) : ℝ :=
  if y = 0 then 1 else (1 + y) * Real.log (1 + y) / y

section Admissible

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

/-- **Admissible threshold.**  `b` is an admissible threshold at the vertex `v` with constant `C`
if every function `g` of the colourings satisfies
`E[1{a_v < 1 + bΔ} g²] ≤ C (D(g)/Δ + ‖g‖²/Δ²)`. -/
def Admissible (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C) (Δ : ℕ)
    (v : V) (b C₀ : ℝ) : Prop :=
  ∀ g : (V → C) → ℝ,
    finE (Ω F L) (fun σ =>
      if (availCard F L σ v : ℝ) < 1 + b * (Δ : ℝ) then (g σ) ^ 2 else 0) ≤
    C₀ * (finInner (Ω F L) g (Lop F L g) / (Δ : ℝ) + finNormSq (Ω F L) g / (Δ : ℝ) ^ 2)

/-- Condition (AV) of Theorem C for caps `Λ` is the admissibility of the thresholds
`1/(Δ Λ_v)` with constant `K`. -/
lemma AVHyp_iff_admissible (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (Λ : V → ℝ) (Δ : ℕ) (hΔ : 0 < Δ) (K : ℝ) :
    AVHyp F L Λ Δ K ↔ ∀ v, Admissible F L Δ v (1 / ((Δ : ℝ) * Λ v)) K := by
  have hΔr : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hΔ
  have hthr : ∀ v, 1 + 1 / ((Δ : ℝ) * Λ v) * (Δ : ℝ) = 1 + 1 / Λ v := by
    intro v
    by_cases hΛ : Λ v = 0
    · simp [hΛ]
    · field_simp
  have hrhs : ∀ g : (V → C) → ℝ,
      K * (finInner (Ω F L) g (Lop F L g) / (Δ : ℝ) + finNormSq (Ω F L) g / (Δ : ℝ) ^ 2) =
      (K / (Δ : ℝ)) * (finInner (Ω F L) g (Lop F L g) + finNormSq (Ω F L) g / (Δ : ℝ)) := by
    intro g; field_simp
  constructor
  · intro h v g
    have := h v g
    simp only [hthr v, hrhs g]
    exact this
  · intro h v g
    have := h v g
    simp only [hthr v, hrhs g] at this
    exact this

/-- `y_i = ∑_{j ∈ X ∩ N(i)} ℓ_{ij}/(Δ b_j)` (Theorem P). -/
noncomputable def pressureY (F : SimpleGraph V) [DecidableRel F.Adj] (Δ : ℕ) (X : Finset V)
    (b : V → ℝ) (ℓ : V → V → ℝ) (i : V) : ℝ :=
  ∑ j ∈ X ∩ F.neighborFinset i, ℓ i j / ((Δ : ℝ) * b j)

/-- `M = q - deg(v) + |X|` (Theorem P). -/
noncomputable def pressureM (F : SimpleGraph V) [DecidableRel F.Adj] (q : ℕ) (v : V)
    (X : Finset V) : ℝ :=
  (q : ℝ) - (F.degree v : ℝ) + (X.card : ℝ)

/-- The output threshold `(M/Δ) exp(-(1/M) ∑_{i ∈ X} ψ(y_i)) - δ` of Theorem P. -/
noncomputable def pressureOut (F : SimpleGraph V) [DecidableRel F.Adj] (Δ q : ℕ) (v : V)
    (X : Finset V) (b : V → ℝ) (ℓ : V → V → ℝ) (δ : ℝ) : ℝ :=
  pressureM F q v X / (Δ : ℝ) *
      Real.exp (-(1 / pressureM F q v X) * ∑ i ∈ X, psiFun (pressureY F Δ X b ℓ i)) - δ

end Admissible

/-- **Theorem P (pressure bound), statement.**
Let `s ∈ (0, 1)`, `b_min > 0`, `C₀ ≥ 0`, `K ≥ 1`, `δ > 0`.  There exist `Δ₁` and `C₁`, depending
only on `(s, b_min, C₀, K, δ)`, such that for every `Δ ≥ Δ₁`, every finite simple graph `F` of
maximum degree at most `Δ`, every `q ≥ (1 + s)Δ`, every vertex `v` and every `X ⊆ N_F(v)`:
if every `j ∈ X` has an admissible threshold `b_j ≥ b_min` with constant `C₀` (for the uniform
measure on proper `q`-colourings of `F`), and `ℓ` are positive weights on the ordered pairs of
adjacent vertices of `X` with `K⁻¹ ≤ ℓ_{ij} ≤ K` and `ℓ_{ij} ℓ_{ji} = 1`, then
`(M/Δ) exp(-(1/M) ∑_{i ∈ X} ψ(y_i)) - δ` is an admissible threshold at `v` with constant `C₁`,
where `M = q - deg_F(v) + |X|` and `y_i = ∑_{j ∈ X ∩ N_F(i)} ℓ_{ij}/(Δ b_j)`. -/
def PressureBound.{u} : Prop :=
  ∀ (s bmin C₀ K δ : ℝ), 0 < s → s < 1 → 0 < bmin → 0 ≤ C₀ → 1 ≤ K → 0 < δ →
    ∃ (Δ₁ : ℕ) (C₁ : ℝ), ∀ (V : Type u) [Fintype V] [DecidableEq V]
      (F : SimpleGraph V) [DecidableRel F.Adj] (Δ q : ℕ),
      Δ₁ ≤ Δ → (∀ v, F.degree v ≤ Δ) → (1 + s) * (Δ : ℝ) ≤ (q : ℝ) →
      ∀ (v : V) (X : Finset V), X ⊆ F.neighborFinset v →
      ∀ (b : V → ℝ) (ℓ : V → V → ℝ),
        (∀ j ∈ X, bmin ≤ b j ∧ Admissible F (unifList q) Δ j (b j) C₀) →
        (∀ i ∈ X, ∀ j ∈ X, F.Adj i j → K⁻¹ ≤ ℓ i j ∧ ℓ i j ≤ K ∧ ℓ i j * ℓ j i = 1) →
        Admissible F (unifList q) Δ v (pressureOut F Δ q v X b ℓ δ) C₁

end ColoringTriangleFree
