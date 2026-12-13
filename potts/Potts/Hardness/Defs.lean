import Mathlib

/-!
# Approximation hardness for the antiferromagnetic Potts model: definitions

Shared definitions of the hardness development (`Potts/Hardness`). Sources:
`../audit/CUT.md`, `../audit/PORTS.md`, and the notes `01-potts-hardness.md`,
`02-zero-temperature-ports.md`.

* `K B a b = if a = b then B else 1` is the Potts interaction (`K = J - (1 - B) I`).
* `pottsZ q B H = Σ_{x : V → Fin q} B ^ (number of monochromatic edges)`; since
  `0 ^ 0 = 1`, at `B = 0` it counts proper colourings.
* `termW B H L R τ` is the partition sum of `H` with prescribed ordered terminal spins.
* `PhaseData q` is the finite phase data of the port estimate (premise P2), and
  `PortFamily` packages one intact graph `G_*` with ordered port tuples whose deficient
  copies satisfy the port estimate for all port counts `m ≤ M` with tolerance `ε`.
* `PortEstimate q Δ B` is the premise (P2) itself (PORTS.md, "The precise conclusion").
* `cutSize`, `maxCut` define MaxCut on a finite simple graph.

Everything uses classical decidability (`open scoped Classical`), so no decidability
instances appear in statements.
-/

open Finset
open scoped Classical

namespace Potts.Hardness

noncomputable section

/-! ### The Potts interaction and partition functions -/

/-- The Potts interaction `K a b = B` if `a = b` and `1` otherwise. -/
def K (B : ℝ) {q : ℕ} (a b : Fin q) : ℝ := if a = b then B else 1

theorem K_comm (B : ℝ) {q : ℕ} (a b : Fin q) : K B a b = K B b a := by
  unfold K
  by_cases h : a = b
  · simp [h]
  · simp [h, Ne.symm h]

theorem K_nonneg {B : ℝ} (hB : 0 ≤ B) {q : ℕ} (a b : Fin q) : 0 ≤ K B a b := by
  unfold K; split_ifs <;> linarith

theorem K_le_one {B : ℝ} (hB : B ≤ 1) {q : ℕ} (a b : Fin q) : K B a b ≤ 1 := by
  unfold K; split_ifs <;> linarith

variable {V : Type*} [Fintype V]

/-- The interaction on an unordered edge under the spin assignment `x`. -/
def edgeK (B : ℝ) {q : ℕ} (x : V → Fin q) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun a b => K B (x a) (x b), fun a b => K_comm B (x a) (x b)⟩

omit [Fintype V] in
@[simp] theorem edgeK_mk (B : ℝ) {q : ℕ} (x : V → Fin q) (a b : V) :
    edgeK B x s(a, b) = K B (x a) (x b) := rfl

/-- Whether an unordered edge is monochromatic under `x`. -/
def monoB {α : Type*} [DecidableEq α] (x : V → α) : Sym2 V → Bool :=
  Sym2.lift ⟨fun a b => decide (x a = x b), fun a b => by simp [eq_comm]⟩

/-- Number of monochromatic edges of `H` under `x`. -/
def monoCount (H : SimpleGraph V) {q : ℕ} (x : V → Fin q) : ℕ :=
  #{e ∈ H.edgeFinset | monoB x e = true}

/-- The antiferromagnetic Potts partition function
`Z_H = Σ_{x : V → Fin q} B ^ (number of monochromatic edges)`, with `0 ^ 0 = 1`. -/
def pottsZ (q : ℕ) (B : ℝ) (H : SimpleGraph V) : ℝ :=
  ∑ x : V → Fin q, B ^ monoCount H x

/-- Product form of the weight of one assignment. -/
def weight (B : ℝ) (H : SimpleGraph V) {q : ℕ} (x : V → Fin q) : ℝ :=
  ∏ e ∈ H.edgeFinset, edgeK B x e

/-- Deficient partition sum with prescribed ordered terminal spins:
`W_H(τ) = Σ_{x : x (L u) = (τ u).1, x (R u) = (τ u).2} weight x`. -/
def termW (B : ℝ) (H : SimpleGraph V) {q m : ℕ} (L R : Fin m → V)
    (τ : Fin m → Fin q × Fin q) : ℝ :=
  ∑ x : V → Fin q, if ∀ u, x (L u) = (τ u).1 ∧ x (R u) = (τ u).2 then weight B H x else 0

/-- Quadratic form `aᵀ A a`. -/
def qf {n : ℕ} (A : Fin n → Fin n → ℝ) (a : Fin n → ℝ) : ℝ :=
  ∑ s, ∑ t, a s * a t * A s t

/-- Bilinear form `uᵀ K v`. -/
def kform (B : ℝ) {q : ℕ} (u v : Fin q → ℝ) : ℝ :=
  ∑ a, ∑ b, u a * K B a b * v b

/-! ### Premise (P2): phases and port gadgets -/

/-- The finite phase data of the port estimate (PORTS.md, "The precise conclusion";
01 §2, (2)). Phases are `Fin n`; `lam` is the limiting phase law (positive, summing to
one); `x s, y s` are the strictly positive left/right cavity probability vectors; distinct
phases have distinct left cavity vectors and no phase is uniform; `act` is the action
of colour permutations on phases (`x (act π s) ∘ π = x s`, likewise for `y`).
The invariance of `lam` under `act` also holds in the source but is not needed. -/
structure PhaseData (q : ℕ) where
  n : ℕ
  lam : Fin n → ℝ
  lam_pos : ∀ s, 0 < lam s
  lam_sum : ∑ s, lam s = 1
  x : Fin n → Fin q → ℝ
  y : Fin n → Fin q → ℝ
  x_pos : ∀ s a, 0 < x s a
  y_pos : ∀ s a, 0 < y s a
  x_sum : ∀ s, ∑ a, x s a = 1
  y_sum : ∀ s, ∑ a, y s a = 1
  x_injective : Function.Injective x
  x_nonuniform : ∀ s, ∃ a b, x s a ≠ x s b
  act : Equiv.Perm (Fin q) → Fin n → Fin n
  x_act : ∀ π s a, x (act π s) (π a) = x s a
  y_act : ∀ π s a, y (act π s) (π a) = y s a

namespace PhaseData

variable {q : ℕ} (P : PhaseData q) (B : ℝ)

/-- The cavity normaliser `c_s = x_sᵀ K y_s`. -/
def c (s : Fin P.n) : ℝ := kform B (P.x s) (P.y s)

/-- The phase-`s` term of the ideal port tensor,
`λ_s c_s^{-m} ∏_u x_s(τ_{u,L}) y_s(τ_{u,R})`. -/
def Tterm (m : ℕ) (s : Fin P.n) (τ : Fin m → Fin q × Fin q) : ℝ :=
  P.lam s * (P.c B s)⁻¹ ^ m * ∏ u, P.x s (τ u).1 * P.y s (τ u).2

/-- The ideal port tensor `T_m(τ) = Σ_s λ_s c_s^{-m} ∏_u x_s(τ_{u,L}) y_s(τ_{u,R})`. -/
def T (m : ℕ) (τ : Fin m → Fin q × Fin q) : ℝ :=
  ∑ s, P.Tterm B m s τ

/-- The logical score (01, (6)):
`A(s,t) = log(x_sᵀ K x_t) + log(y_sᵀ K y_t) - log c_s - log c_t`. -/
def A (s t : Fin P.n) : ℝ :=
  Real.log (kform B (P.x s) (P.x t)) + Real.log (kform B (P.y s) (P.y t)) -
    Real.log (P.c B s) - Real.log (P.c B t)

end PhaseData

/-- The ordered marks of a port tuple: `(u, false) ↦ L u`, `(u, true) ↦ R u`. -/
def mark {W : Type*} {m : ℕ} (L R : Fin m → W) (p : Fin m × Bool) : W :=
  if p.2 then R p.1 else L p.1

/-- The deficient copy `H_m`: delete the marked edges `L u R u` from `G`. -/
def cut {W : Type*} (G : SimpleGraph W) {m : ℕ} (L R : Fin m → W) : SimpleGraph W :=
  G.deleteEdges (Set.range fun u => s(L u, R u))

/-- One intact simple bipartite `Δ`-regular graph `G_*` on `Fin g`, with an ordered tuple
of `m` edges for every `m ≤ M` (PORTS.md, "The precise conclusion"): the `2m` marked
vertices are distinct and pairwise at distance at least three in the deficient copy. -/
structure Gadgets (Δ M : ℕ) where
  g : ℕ
  G : SimpleGraph (Fin g)
  bipartite : G.Colorable 2
  regular : G.IsRegularOfDegree Δ
  L : (m : ℕ) → Fin m → Fin g
  R : (m : ℕ) → Fin m → Fin g
  adj : ∀ m ≤ M, ∀ u, G.Adj (L m u) (R m u)
  mark_injective : ∀ m ≤ M, Function.Injective (mark (L m) (R m))
  far : ∀ m ≤ M, ∀ p p' : Fin m × Bool, p ≠ p' →
    ¬ (cut G (L m) (R m)).Adj (mark (L m) (R m) p) (mark (L m) (R m) p') ∧
    ∀ w, ¬ ((cut G (L m) (R m)).Adj (mark (L m) (R m) p) w ∧
      (cut G (L m) (R m)).Adj w (mark (L m) (R m) p'))

/-- The deficient copy `H_m` of a gadget family. -/
def Gadgets.gadget {Δ M : ℕ} (Γ : Gadgets Δ M) (m : ℕ) : SimpleGraph (Fin Γ.g) :=
  cut Γ.G (Γ.L m) (Γ.R m)

/-- A gadget family satisfying the port estimate with tolerance `ε` for all `m ≤ M`:
`e^{-ε} T_m(τ) ≤ W_{H_m}(τ) / Z_{G_*} ≤ e^{ε} T_m(τ)` for every terminal array `τ`. -/
structure PortFamily (q Δ : ℕ) (B : ℝ) (P : PhaseData q) (M : ℕ) (ε : ℝ)
    extends Gadgets Δ M where
  estimate : ∀ m ≤ M, ∀ τ : Fin m → Fin q × Fin q,
    Real.exp (-ε) * P.T B m τ ≤ termW B (cut G (L m) (R m)) (L m) (R m) τ / pottsZ q B G ∧
    termW B (cut G (L m) (R m)) (L m) (R m) τ / pottsZ q B G ≤ Real.exp ε * P.T B m τ

/-- **Premise (P2)**, the port estimate (PORTS.md, "The precise conclusion"; 01 (5) for
`B > 0`, 02 (6) for `B = 0`): one finite phase law is fixed first, and then for every
finite list of port counts (here: all `m ≤ M`) and every tolerance `ε > 0` there is a
common intact graph with port tuples satisfying the estimate. -/
def PortEstimate (q Δ : ℕ) (B : ℝ) : Prop :=
  ∃ P : PhaseData q, ∀ (M : ℕ) (ε : ℝ), 0 < ε → Nonempty (PortFamily q Δ B P M ε)

/-- Premise (P2) over the whole parameter range claimed in PORTS.md:
`q, Δ ≥ 3`, `0 ≤ B < 1`, `q < (1 - B) Δ`. -/
def PortEstimateClaim : Prop :=
  ∀ (q Δ : ℕ) (B : ℝ), 3 ≤ q → 3 ≤ Δ → 0 ≤ B → B < 1 → (q : ℝ) < (1 - B) * Δ →
    PortEstimate q Δ B

/-! ### MaxCut -/

/-- Number of edges of `D` cut by the two-colouring `S`. -/
def cutSize {W : Type*} [Fintype W] (D : SimpleGraph W) (S : W → Bool) : ℕ :=
  #{e ∈ D.edgeFinset | monoB S e = false}

/-- The maximum cut of `D`. -/
def maxCut {W : Type*} [Fintype W] (D : SimpleGraph W) : ℕ :=
  univ.sup (cutSize D)

end

end Potts.Hardness
