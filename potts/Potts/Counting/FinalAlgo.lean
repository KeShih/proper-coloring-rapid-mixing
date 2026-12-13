import Potts.Counting.Factor
import Potts.Counting.FinalEstimator
import Potts.Counting.FinalTape
import Potts.Counting.FinalPeel
import Potts.Counting.FinalFiber
import Potts.Counting.FinalZero

/-! # The final algorithm: parameters, sub-estimates, tape layout

Input: `G` on a finite type `V`, lists `A ⊆ range p`, rational factors `β`,
rational `0 < ε, δ < 1`. Write `n = |V|`, `m = |E(G)|`.

**Parameters (all rational, computed from the input).**
* `η = ε / (256 (m + n + 1))` (`etaQ`): tiny edges are `β e < η`.
* `τ = ε / (4 (n + 1))` (`tauQ`): log tolerance of each of the at most `n + 1`
  multiplicative factors (remainder and tight components).
* `ε' = τ / 8` (`accQ`): relative accuracy of every blank-model estimate.
* `λ_R = τ / (8 (K_R + 1))` with `K_R = n_R (n_R + 1) / η²` on the remainder
  (`lamR`), and `λ_c = τ / (8 K_c)` with `K_c = 100 (n_c + 1)^6` on a tight
  component `c` (`lamC`).
* `δ' = δ / |Sub|` (`failQ`): failure probability of every sub-estimate.

**Sub-estimates** (`Sub`): `none` is the remainder; `some ⟨c, none⟩` is the
whole tight component `c`; `some ⟨c, some j⟩` is the `j`-th peeled instance of
`c`. Each reads its own block of the tape (`subLen`, `splitTape`).

**Output** (`finalAlg`): `0` if the rotor test on the zero graph fails;
otherwise `Ẑ_R · Π_c Ẑ_c`, where `Ẑ_c` is the whole-component estimate if the
rotor test on `c` succeeds, and `Σ_j w_j Ẑ_{c,j}` (peeling weights `w_j`)
otherwise.

Every branch is on an input-determined decidable predicate: the rotor test on
explicitly constructed graphs and lists, and the tiny/tight decomposition
(`(β e : ℝ) < (η : ℝ) ↔ β e < η` for rationals, list sizes against degrees,
reachability in the tiny graph). No branch consults `Z` or any other real
quantity.
-/

open Finset ColoringFiveQuarters Potts.Counting

set_option linter.unusedSectionVars false

namespace Potts.Final

noncomputable section

/-! ### Rational parameters -/

/-- The tiny threshold `η = ε / (256 (m + n + 1))`. -/
def etaQ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ε : ℚ) : ℚ :=
  ε / (256 * (G.edgeFinset.card + Fintype.card V + 1))

/-- The per-factor log tolerance `τ = ε / (4 (n + 1))`. -/
def tauQ (V : Type*) [Fintype V] (ε : ℚ) : ℚ := ε / (4 * (Fintype.card V + 1))

/-- The relative accuracy `ε' = τ / 8` of every blank-model estimate. -/
def accQ (V : Type*) [Fintype V] (ε : ℚ) : ℚ := tauQ V ε / 8

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (A : V → Finset ℕ) (p : ℕ) (β : Sym2 V → ℚ) (ε δ : ℚ)

/-! ### The decomposition -/

/-- The real tiny threshold. -/
abbrev etaR : ℝ := (etaQ G ε : ℝ)

/-- The all-tight part. -/
abbrev TP : Type _ := TightPart G (betaR β) (etaR G ε) A

/-- The retained graph of the all-tight part. -/
abbrev tG : SimpleGraph (TP G A β ε) := tightGraph G (betaR β) (etaR G ε) A

/-- The tight components. -/
abbrev TComp : Type _ := (tG G A β ε).ConnectedComponent

/-- The remainder. -/
abbrev RP : Type _ := Rem G (betaR β) (etaR G ε) A

/-- Factors of a tight component. -/
abbrev cFactor (c : TComp G A β ε) : Sym2 c → ℝ :=
  compFactor (tightFactor G (betaR β) (etaR G ε) A) c

/-- Lists of a tight component. -/
abbrev cList (c : TComp G A β ε) : c → Finset ℕ :=
  compList (tightList G (betaR β) (etaR G ε) A) c

/-- The index type of the sub-estimates. -/
abbrev Sub : Type _ := Option (Σ c : TComp G A β ε, Option (Fin c.toSimpleGraph.edgeFinset.card))

/-! ### Blank activities and failure probability -/

/-- `λ_R = τ / (8 (K_R + 1))`, `K_R = n_R (n_R + 1) / η²`. -/
def lamR : ℚ :=
  tauQ V ε / (8 * ((Fintype.card (RP G A β ε) : ℚ) * (Fintype.card (RP G A β ε) + 1) /
    etaQ G ε ^ 2 + 1))

/-- `λ_c = τ / (8 K_c)`, `K_c = 100 (n_c + 1)^6`. -/
def lamC (c : TComp G A β ε) : ℚ :=
  tauQ V ε / (8 * (Potts.Rotor.rotorK (Fintype.card c) : ℚ))

/-- `δ' = δ / |Sub|`. -/
def failQ : ℚ := δ / Fintype.card (Sub G A β ε)

/-! ### Tape layout -/

/-- Fair bits of each sub-estimate. -/
def subLen : Sub G A β ε → ℕ
  | none => estLen (RP G A β ε) (remGraph G (betaR β) (etaR G ε) A) p (lamR G A β ε)
      (accQ V ε) (failQ G A β ε δ)
  | some ⟨c, none⟩ => estLen c c.toSimpleGraph p (lamC G A β ε c) (accQ V ε)
      (failQ G A β ε δ)
  | some ⟨c, some j⟩ => estLen c (peelGraph c.toSimpleGraph j) p (lamC G A β ε c)
      (accQ V ε) (failQ G A β ε δ)

/-- **Total tape length** of the final algorithm. -/
def finalLen : ℕ := ∑ s, subLen G A p β ε δ s

/-! ### Sub-estimates -/

/-- The remainder estimate. -/
def remEst (w : Fin (subLen G A p β ε δ none) → Bool) : ℝ :=
  estimate (remGraph G (betaR β) (etaR G ε) A) (remFactor G (betaR β) (etaR G ε) A)
    (remList G (betaR β) (etaR G ε) A) p (lamR G A β ε) (accQ V ε) (failQ G A β ε δ) w

/-- The whole-component estimate. -/
def wholeEst (c : TComp G A β ε) (w : Fin (subLen G A p β ε δ (some ⟨c, none⟩)) → Bool) : ℝ :=
  estimate c.toSimpleGraph (cFactor G A β ε c) (cList G A β ε c) p (lamC G A β ε c) (accQ V ε)
    (failQ G A β ε δ) w

/-- The `j`-th peeled estimate. -/
def peelEst (c : TComp G A β ε) (j : Fin c.toSimpleGraph.edgeFinset.card)
    (w : Fin (subLen G A p β ε δ (some ⟨c, some j⟩)) → Bool) : ℝ :=
  estimate (peelGraph c.toSimpleGraph j) (peelFactor c.toSimpleGraph (cFactor G A β ε c) j)
    (cList G A β ε c) p (lamC G A β ε c) (accQ V ε) (failQ G A β ε δ) w

/-- The estimate of a tight component: the whole-component estimate if the
component is hard colorable (rotor test), else the peeling combination. -/
def compEst (c : TComp G A β ε)
    (ws : (j : Option (Fin c.toSimpleGraph.edgeFinset.card)) →
      Fin (subLen G A p β ε δ (some ⟨c, j⟩)) → Bool) : ℝ :=
  if Potts.Rotor.rotorTest c.toSimpleGraph (cList G A β ε c) = true then
    wholeEst G A p β ε δ c (ws none)
  else
    ∑ j, peelWeight c.toSimpleGraph (cFactor G A β ε c) j * peelEst G A p β ε δ c j (ws (some j))

/-- **The final algorithm**: a function of the input and of a fair-bit tape of
`finalLen` bits. -/
def finalAlg (w : Fin (finalLen G A p β ε δ) → Bool) : ℝ :=
  if Potts.Rotor.rotorTest (zeroGraph G β) A = true then
    remEst G A p β ε δ (splitTape (subLen G A p β ε δ) w none) *
      ∏ c : TComp G A β ε,
        compEst G A p β ε δ c (fun j => splitTape (subLen G A p β ε δ) w (some ⟨c, j⟩))
  else 0

/-! ### Parameter facts -/

variable {G A p β ε δ}

/-- Proof: `push_cast; rfl` against `Counting.etaOf`. (S) -/
theorem etaR_eq_etaOf : etaR G ε = etaOf (ε : ℝ) G.edgeFinset.card (Fintype.card V) := by
  unfold etaR etaQ etaOf
  push_cast
  ring

/-- Proof: `positivity`. (S) -/
theorem etaQ_pos (hε : 0 < ε) : 0 < etaQ G ε := by
  unfold etaQ
  positivity

/-- Proof: `div_pos`; `τ ≤ ε/4 < 1/4`. (S) -/
theorem tauQ_pos_le (hε : 0 < ε) (hε1 : ε < 1) : 0 < tauQ V ε ∧ tauQ V ε ≤ 1 / 4 := by
  unfold tauQ
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  have : (0 : ℚ) ≤ Fintype.card V := Nat.cast_nonneg _
  nlinarith

/-- Proof: `positivity`; `λ_R ≤ τ/8 ≤ 1`. (S) -/
theorem lamR_pos_le (hε : 0 < ε) (hε1 : ε < 1) :
    0 < lamR G A β ε ∧ lamR G A β ε ≤ 1 := by
  obtain ⟨hτ0, hτ1⟩ := tauQ_pos_le (V := V) hε hε1
  have hη := etaQ_pos (G := G) hε
  unfold lamR
  have hK : 0 ≤ (Fintype.card (RP G A β ε) : ℚ) * (Fintype.card (RP G A β ε) + 1) /
      etaQ G ε ^ 2 := by positivity
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- `K_R λ_R ≤ τ / 8` (as reals, with `K_R = repairConst n_R η`).
Proof: `K_R λ_R = (τ/8) K_R / (K_R + 1)` (`push_cast`, `Counting.repairConst`). (S) -/
theorem repairConst_mul_lamR_le (hε : 0 < ε) (hε1 : ε < 1) :
    repairConst (Fintype.card (RP G A β ε)) (etaR G ε) * (lamR G A β ε : ℝ) ≤
      (tauQ V ε : ℝ) / 8 := by
  have hη : (0 : ℝ) < etaR G ε := by exact_mod_cast etaQ_pos (G := G) hε
  have hτ0 : (0 : ℝ) < tauQ V ε := by exact_mod_cast (tauQ_pos_le (V := V) hε hε1).1
  have hcast : (lamR G A β ε : ℝ) = (tauQ V ε : ℝ) /
      (8 * ((Fintype.card (RP G A β ε) : ℝ) * (Fintype.card (RP G A β ε) + 1) /
        (etaR G ε) ^ 2 + 1)) := by
    unfold lamR etaR
    push_cast
    rfl
  rw [hcast]
  unfold repairConst
  generalize hK : (Fintype.card (RP G A β ε) : ℝ) * (Fintype.card (RP G A β ε) + 1) /
    (etaR G ε) ^ 2 = K
  have hK0 : 0 ≤ K := by rw [← hK]; positivity
  have h1 : K * ((tauQ V ε : ℝ) / (8 * (K + 1))) = (tauQ V ε : ℝ) / 8 * (K / (K + 1)) := by
    have : (K + 1) ≠ 0 := by linarith
    field_simp
  have h2 : K / (K + 1) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  rw [h1]
  calc (tauQ V ε : ℝ) / 8 * (K / (K + 1)) ≤ (tauQ V ε : ℝ) / 8 * 1 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (tauQ V ε : ℝ) / 8 := mul_one _

/-- Proof: `rotorK ≥ 100`; `λ_c ≤ τ/800`. (S) -/
theorem lamC_pos_le (hε : 0 < ε) (hε1 : ε < 1) (c : TComp G A β ε) :
    0 < lamC G A β ε c ∧ lamC G A β ε c ≤ 1 := by
  obtain ⟨hτ0, hτ1⟩ := tauQ_pos_le (V := V) hε hε1
  have hK : (100 : ℚ) ≤ (Potts.Rotor.rotorK (Fintype.card c) : ℚ) := by
    unfold Potts.Rotor.rotorK
    push_cast
    have : (1 : ℚ) ≤ ((Fintype.card c : ℚ) + 1) ^ 6 :=
      one_le_pow₀ (by have := (Nat.cast_nonneg (α := ℚ) (Fintype.card c)); linarith)
    linarith
  unfold lamC
  refine ⟨div_pos hτ0 (by linarith), ?_⟩
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- `K_c λ_c = τ / 8`. Proof: `field_simp` (`rotorConst c = rotorK (card c)`). (S) -/
theorem rotorConst_mul_lamC (c : TComp G A β ε) :
    rotorConst c * (lamC G A β ε c : ℝ) = (tauQ V ε : ℝ) / 8 := by
  have hK : (0 : ℝ) < (Potts.Rotor.rotorK (Fintype.card c) : ℝ) := by
    unfold Potts.Rotor.rotorK
    positivity
  unfold rotorConst lamC
  push_cast
  field_simp

/-- Proof: `|Sub| ≥ 1` (`none`), so `0 < δ/|Sub| ≤ δ < 1`. (S) -/
theorem failQ_pos_le (hδ : 0 < δ) (hδ1 : δ < 1) :
    0 < failQ G A β ε δ ∧ failQ G A β ε δ ≤ 1 := by
  have hS : (1 : ℚ) ≤ Fintype.card (Sub G A β ε) := by exact_mod_cast Fintype.card_pos
  unfold failQ
  refine ⟨div_pos hδ (by linarith), ?_⟩
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- `|Sub| · δ' = δ`. Proof: `field_simp` with `|Sub| ≠ 0`. (S) -/
theorem card_Sub_mul_failQ :
    (Fintype.card (Sub G A β ε) : ℝ) * (failQ G A β ε δ : ℝ) = δ := by
  have hS : (0 : ℝ) < Fintype.card (Sub G A β ε) := by exact_mod_cast Fintype.card_pos
  unfold failQ
  push_cast
  field_simp

/-- At most `n` tight components.
Proof: `card_components_le` and `Fintype.card_subtype_le`. (S) -/
theorem card_TComp_le : Fintype.card (TComp G A β ε) ≤ Fintype.card V := by
  exact card_components_le.trans (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)


end

end Potts.Final
