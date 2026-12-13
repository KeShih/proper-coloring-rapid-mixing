import Potts.Hardness.Ports.Diagonal

/-!
# Layer (ii), §§2–5: definitions for the configuration-model statements

**Asymptotic** (Stirling, concentration, change of measure, existence). PORTS.md §§2–5;
01 §§3–4; 02 §§1–4; audit README correction 4.

Model. `Cfg n Δ` is the bipartite configuration model with `n` vertices per side and `Δ`
labeled stubs per vertex (left stub `(v,k)` is matched to right stub `σ (v,k)`); the
uniform law on `Cfg n Δ` has `(nΔ)!` atoms. A spin pair `(x, y)` (left and right spins)
has weight `∏_stubs K(x_v, y_w)`, and `cfgZ` is the partition function of the multigraph.
The regular tilted law weights `σ` by `cfgZ σ ^ 2`.

Marked tuples follow the joint formulation of PORTS §4 (audit correction 4): a tuple
`e : Fin m → stubs` of `m` independent uniform left stubs marks the edges
`(e u).1 — (σ (e u)).1`; `DistinctEnds` is the event `D_m` that the left endpoints are
distinct and so are the right endpoints. Conditioned on `D_m`, the joint law of
(regular graph, marks) is the deficient model completed in order (02 line 61), and the
deficient graph `H` is `σ` with the marked edges removed (`defW`, `defZ`).

Phases are labeled by the least-index nearest dominant table (`IsPhaseOf`), a fixed
function of the empirical table (PORTS §4, "Make every tie rule a fixed function").

Statements (proved in the `Asym*` files and `Combinatorics.lean`; each docstring names the
mathematical content):
* `firstMoment_simple`, `secondMoment_le` — (4) of 01 (first and second moment);
* `twoReplica_concentration` — 01 line 85 (concentration on the products `Q_s ⊗ Q_t`);
* `deficient_terminal_ratios` — 02 (3) (terminal ratios, absolute errors);
* `regular_port_estimate` — 02 (4)–(5) under the regular tilt with an unconditioned tuple;
* `card_not_distinctEnds_le` — the joint-conditioning bound `sup_G Pr(D_m^c | G) ≤ 2 C(m,2)/n`
  (proved in `Ports/Combinatorics.lean`);
* `simple_tilt_lower` — 02 §4 / PORTS §5 (positive simplicity probability under the tilt);
* `card_not_far_le` — tuples are distinct and far apart with probability `1 - O(1/n)`;
* `quenched_phase_concentration` — Gibbs mass near the phase tables (ties negligible);
* `exists_stage` — the selection of PORTS §5 (glue): one stage for every `r`.
-/

open Finset Filter Topology
open scoped Classical

namespace Potts.Hardness.Ports

noncomputable section

/-- The bipartite configuration model: left stub `(v, k)` is matched to right stub
`σ (v, k)`. -/
abbrev Cfg (n Δ : ℕ) := Equiv.Perm (Fin n × Fin Δ)

variable {n Δ q d m : ℕ} {B : ℝ}

/-- Weight of the spin pair `(x, y)` on the multigraph `σ`. -/
def cfgWeight (B : ℝ) (σ : Cfg n Δ) (x y : Fin n → Fin q) : ℝ :=
  ∏ s, K B (x s.1) (y (σ s).1)

/-- The partition function of the multigraph `σ`. -/
def cfgZ (q : ℕ) (B : ℝ) (σ : Cfg n Δ) : ℝ :=
  ∑ x : Fin n → Fin q, ∑ y : Fin n → Fin q, cfgWeight B σ x y

/-- No two stubs of one left vertex are matched into the same right vertex. -/
def IsSimpleCfg (σ : Cfg n Δ) : Prop :=
  ∀ v k k', k ≠ k' → (σ (v, k)).1 ≠ (σ (v, k')).1

/-- The underlying simple graph on `Fin n ⊕ Fin n` (equal to the multigraph when simple). -/
def cfgGraph (σ : Cfg n Δ) : SimpleGraph (Fin n ⊕ Fin n) :=
  SimpleGraph.fromRel fun a b => ∃ s : Fin n × Fin Δ, a = .inl s.1 ∧ b = .inr (σ s).1

/-- The normalized empirical edge table of an assignment with colours in `χ`. -/
def edgeTable {χ : Type*} [Fintype χ] (σ : Cfg n Δ) (x y : Fin n → χ) : χ → χ → ℝ :=
  fun a b => (#{s | x s.1 = a ∧ y (σ s).1 = b} : ℝ) / ((n : ℝ) * Δ)

/-- Mass of the regular `Z²`-tilt on configurations satisfying `P`. -/
def tilt2 (q : ℕ) (B : ℝ) (P : Cfg n Δ → Prop) : ℝ :=
  ∑ σ, if P σ then cfgZ q B σ ^ 2 else 0

/-- The maximal single-replica type exponent `M = Δ log c`. -/
def Mexp (q d : ℕ) (B : ℝ) : ℝ := ((d : ℝ) + 1) * Real.log (normT (Kt q B) d)

/-- The dominant single-replica tables `Q_s`. -/
def phaseTables (q d : ℕ) (B : ℝ) : Set (Fin q → Fin q → ℝ) :=
  {Q | ∃ α β, IsMaxPair (Kt q B) d α β ∧ Q = table (Kt q B) d (normT (Kt q B) d) α β}

/-- The dominant two-replica tables `Q_s ⊗ Q_t`. -/
def prodTables (q d : ℕ) (B : ℝ) : Set (Fin q × Fin q → Fin q × Fin q → ℝ) :=
  {Q | ∃ Q₁ ∈ phaseTables q d B, ∃ Q₂ ∈ phaseTables q d B,
    Q = fun i j => Q₁ i.1 j.1 * Q₂ i.2 j.2}

/-- Joint spins of two replicas. -/
def pairSpin (x₁ x₂ : Fin n → Fin q) : Fin n → Fin q × Fin q := fun v => (x₁ v, x₂ v)


/-- Left endpoint of the `u`-th marked edge. -/
def portL (e : Fin m → Fin n × Fin Δ) (u : Fin m) : Fin n := (e u).1

/-- Right endpoint of the `u`-th marked edge. -/
def portR (σ : Cfg n Δ) (e : Fin m → Fin n × Fin Δ) (u : Fin m) : Fin n := (σ (e u)).1

/-- The event `D_m`: distinct left endpoints and distinct right endpoints. -/
def DistinctEnds (σ : Cfg n Δ) (e : Fin m → Fin n × Fin Δ) : Prop :=
  Function.Injective (portL e) ∧ Function.Injective (portR σ e)

/-- Weight of `(x, y)` on the deficient multigraph `H` (marked edges removed). -/
def defWeight (B : ℝ) (σ : Cfg n Δ) (e : Fin m → Fin n × Fin Δ) (x y : Fin n → Fin q) : ℝ :=
  ∏ s ∈ univ.filter (fun s => s ∉ Set.range e), K B (x s.1) (y (σ s).1)

/-- Prescribed ordered terminal spins. -/
def TermOK (σ : Cfg n Δ) (e : Fin m → Fin n × Fin Δ) (τ : Fin m → Fin q × Fin q)
    (x y : Fin n → Fin q) : Prop :=
  ∀ u, x (portL e u) = (τ u).1 ∧ y (portR σ e u) = (τ u).2

/-- The deficient partition sum `W_H(τ)` with ordered terminal spins `τ`. -/
def defW (B : ℝ) (σ : Cfg n Δ) (e : Fin m → Fin n × Fin Δ) (τ : Fin m → Fin q × Fin q) : ℝ :=
  ∑ x : Fin n → Fin q, ∑ y : Fin n → Fin q, if TermOK σ e τ x y then defWeight B σ e x y else 0

/-- The deficient partition function `Z_H`. -/
def defZ (q : ℕ) (B : ℝ) (σ : Cfg n Δ) (e : Fin m → Fin n × Fin Δ) : ℝ :=
  ∑ x : Fin n → Fin q, ∑ y : Fin n → Fin q, defWeight B σ e x y

/-- `s` is the least index among the nearest dominant tables to `Q` (fixed tie rule). -/
def FinitePhases.IsPhaseOf {q : ℕ} (F : FinitePhases q) (B : ℝ) (Q : Fin q → Fin q → ℝ)
    (s : Fin F.N) : Prop :=
  (∀ s', dist Q (F.Qtab B s) ≤ dist Q (F.Qtab B s')) ∧
    ∀ s' < s, dist Q (F.Qtab B s) < dist Q (F.Qtab B s')

/-- Unnormalized joint mass `Z_H a_H(s, τ)` of phase `s` and terminal array `τ` on `H`. -/
def defMass {q : ℕ} (F : FinitePhases q) (B : ℝ) (σ : Cfg n Δ) (e : Fin m → Fin n × Fin Δ)
    (s : Fin F.N) (τ : Fin m → Fin q × Fin q) : ℝ :=
  ∑ x : Fin n → Fin q, ∑ y : Fin n → Fin q,
    if TermOK σ e τ x y ∧ F.IsPhaseOf B (edgeTable σ x y) s then defWeight B σ e x y else 0

/-- `r_s(τ) = ∏_u x_s(τ_{u,L}) y_s(τ_{u,R})`. -/
def FinitePhases.rTerm {q : ℕ} (F : FinitePhases q) (s : Fin F.N)
    (τ : Fin m → Fin q × Fin q) : ℝ :=
  ∏ u, F.x s (τ u).1 * F.y s (τ u).2

/-- The intact Gibbs phase probabilities `p_G(s)`. -/
def gibbsPhase {q : ℕ} (F : FinitePhases q) (B : ℝ) (σ : Cfg n Δ) (s : Fin F.N) : ℝ :=
  (∑ x : Fin n → Fin q, ∑ y : Fin n → Fin q,
    if F.IsPhaseOf B (edgeTable σ x y) s then cfgWeight B σ x y else 0) / cfgZ q B σ

/-- A marked tuple satisfying `D_m` and the port estimate (5) of 02 with tolerance `ε`. -/
def PortGood {q : ℕ} (F : FinitePhases q) (B : ℝ) (ε : ℝ) (σ : Cfg n Δ)
    (e : Fin m → Fin n × Fin Δ) : Prop :=
  DistinctEnds σ e ∧ ∀ τ : Fin m → Fin q × Fin q,
    |defW B σ e τ / cfgZ q B σ - F.Tp B (gibbsPhase F B σ) m τ| ≤ ε

/-- The deficient copy of the configuration graph. -/
def cutCfg (σ : Cfg n Δ) (e : Fin m → Fin n × Fin Δ) : SimpleGraph (Fin n ⊕ Fin n) :=
  cut (cfgGraph σ) (fun u => .inl (portL e u)) (fun u => .inr (portR σ e u))

/-- Marked vertices pairwise non-adjacent and without common neighbours in the deficient
copy, as in `Gadgets.far`. -/
def FarPorts (σ : Cfg n Δ) (e : Fin m → Fin n × Fin Δ) : Prop :=
  ∀ p p' : Fin m × Bool, p ≠ p' →
    ¬ (cutCfg σ e).Adj (mark (fun u => .inl (portL e u)) (fun u => .inr (portR σ e u)) p)
      (mark (fun u => .inl (portL e u)) (fun u => .inr (portR σ e u)) p') ∧
    ∀ w, ¬ ((cutCfg σ e).Adj (mark (fun u => .inl (portL e u))
        (fun u => .inr (portR σ e u)) p) w ∧
      (cutCfg σ e).Adj w (mark (fun u => .inl (portL e u)) (fun u => .inr (portR σ e u)) p'))

/-- Intact Gibbs mass at table distance at least `ε` from the dominant tables. -/
def gibbsFar (q d : ℕ) (B : ℝ) (σ : Cfg n Δ) (ε : ℝ) : ℝ :=
  (∑ x : Fin n → Fin q, ∑ y : Fin n → Fin q,
    if ε ≤ Metric.infDist (edgeTable σ x y) (phaseTables q d B) then cfgWeight B σ x y
    else 0) / cfgZ q B σ

end

end Potts.Hardness.Ports
