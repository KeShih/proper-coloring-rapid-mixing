import Potts.Counting.FinalParts
import Potts.Counting.FinalBound

/-! # The heterogeneous antiferromagnetic List Potts FPRAS

## Design note

**Statement** (`list_potts_fpras`). Input: a finite simple graph `G` on a
`Fintype V`, explicit lists `A v ⊆ range p`, rational edge factors
`β : Sym2 V → ℚ` with `0 ≤ β e ≤ 1` on edges, the effective-degree condition
`Σ_{e ∋ v} (1 - β e) ≤ |A v|` at every site (equality and hard edges
`β e = 0` allowed), rational `0 < ε, δ < 1`. Target
`Z = Σ_{x ∈ piFinset A} Π_{e mono} β e`. The algorithm `finalAlg` is a
function of the input and of a fair-bit tape of `finalLen` bits.
Conclusions: the rotor test on the zero graph is an exact zero test;
`Z = 0` gives output `0` and `Z > 0` gives a positive output on every tape;
`|Ẑ - Z| ≤ ε Z` with probability `≥ 1 - δ`; and
`finalLen ≤ 2²⁵⁶ N⁸⁰ ε⁻³² (log(1/δ) + 1)` with `N = n + m + p + 2`,
independent of the size of the rationals `β e`.

**Algorithm** (`FinalAlgo`; COUNT.md §§1, 3, 4 with one change in §2).
1. *Zero test* (`FinalZero`): the zero graph (edges with `β e = 0`) has
   degrees at most the list sizes; the rotor test decides its hard list
   colorability, which is equivalent to `Z > 0`. If it fails, output `0`.
2. *Tiny-edge decomposition* (`Counting.Decompose`, `Counting.Factor`) with
   `η = ε/(256(m+n+1))`: `(1 - 2mη) Z_T Z_R ≤ Z ≤ Z_T Z_R`, `2mη ≤ ε/128`.
3. *Remainder* (`Counting.Remainder`): blank model with
   `λ_R = τ/(8(K_R + 1))`, `K_R = n_R(n_R+1)η⁻²`, `τ = ε/(4(n+1))`;
   `Z_R ≤ Z_λ ≤ Z_R/(1 - K_R λ_R)`.
4. *All-tight part* = product over the connected components `c` of the
   retained tight graph (`FinalFiber`); each is a connected degree-list
   instance with factors `< η`.
   * If the rotor test on `c` succeeds (hard colorable): blank model with
     `λ_c = τ/(8 K_c)`, `K_c = 100(n_c+1)⁶`, justified by the averaged rotor
     repair `Z_{k+1} ≤ K_c Z_k` (COUNT.md (4), `FinalSoft`).
   * Otherwise (hard uncolorable): *edge peeling* (`FinalPeel`)
     `Z_c = Σ_j γ(e_j) Π_{i<j}(1 - γ(e_i)) · Z(c - e_j, γ^{(j)})`, where
     `γ^{(j)}` makes `e_0, …, e_{j-1}` hard. Every `c - e_j` is hard colorable
     (`Potts.Rotor.colorable_deleteEdges`), so every term is estimated as in
     the colorable case, and the combination has the same log error.
5. *Estimation* (`FinalEstimator`): each sub-estimate is
   `Potts.potts_estimate_chain` (blank-pin telescope, chain sampler, median
   of batches; fallback value one when an empirical frequency vanishes) with
   relative accuracy `ε' = τ/8` and failure `δ' = δ/|Sub|` on its own block of
   the tape (`FinalTape`). Bias `≤ τ/4` plus estimator `≤ τ/4` gives log error
   `τ` per factor; at most `n + 1` factors give `ε/4`; with the decomposition
   `ε/64`, the total log error is `< ε/2`, hence relative error `≤ ε`. The
   union bound over the sub-estimates costs `|Sub| δ' = δ`.

**Deviation from COUNT.md §2.** The source treats a hard-uncolorable
component by a case split on `b = Σ_e β_e`: one-defect count `b Z_*` if
`b ≤ a/(16A)`, else the blank model with `λ = a min(1/K, b/n)/64` and bound (6).
Bound (6) needs `N_k(G) ≤ K^{k-1} n Z_*` on a hard-uncolorable graph (the
multiple-blank sweep of note 03 §2.4), which is not part of the formal rotor
library (`level_succ_le` assumes colorability). The peeling identity needs
only `colorable_deleteEdges` and the colorable bound (4), has no branch on
`b`, and costs at most `m` extra sub-estimates per component.

**Branching.** Every branch condition is input-determined and decidable by
exact computation: the rotor test on explicitly constructed graphs and lists,
the comparisons `β e < η` (as `Rat.cast_lt`), `|A v| = d_F(v)` and tiny-graph
reachability (the decomposition), `β e = 0` (zero graph). Nothing consults
`Z` or another non-algorithmic real number.

**What is formal and what is not.** Formally proved (`list_potts_fpras`):
the exactness of the zero test (conclusion 1), the output `0` on zero
instances and a positive output on positive instances on every tape (2, 3),
the accuracy `|Ẑ - Z| ≤ ε Z` with probability `≥ 1 - δ` over a uniformly
random tape (4), and the polynomial bound on the number of random bits
`finalLen` (5). The *running time* is not a formal statement: `finalAlg` is a
(noncomputable) Lean function of the input and the tape, and its polynomial
running time is argued informally from the definitions (every branch is one of
the decidable input predicates above, at most `(n + 1)(m + 1)` sub-estimates,
each a chain sampler reading its own polynomial block of the tape, rational
parameters whose bit size is polynomial in the input size). The
branch-reachability check `Checks/audit/M3bFinalReach.lean` (kept in the development
repository, not in the published package) is the regression
check for this argument: it lists the definitions that the bodies of
`finalAlg` and `finalLen` reach and confirms that none of the analytic
quantities (`trueZ`, `partZ`, `weight`, `ZR`, `Zc`, `Zcj`, `supp`,
`samplerLaw`, `potts`, `LogClose`, `tapeProb`) is among them
(`Checks/audit/M3bFinalRelabelAudit.lean` repeats it for `finalAlgNames`).

**Names** (design critique, Issue 1). Bound (5) is polynomial in the name
bound `p`, a number rather than a size: lists with large natural names make it
exponential in the input size. `FinalRelabel.list_potts_fpras_names` removes
this: `finalAlgNames` first relabels the names injectively into `range |U|`,
`U = ⋃_v A v` (rank in `U`), which leaves `Z` invariant, then runs `finalAlg`
with `p = |U|`; the same conclusions hold with no hypothesis on the names and
the bound in `N = n + m + |U| + 2`, `|U| ≤ Σ_v |A v|`.

**Files** (dependency order): `FinalLog`, `FinalTape`, `FinalEstimator`,
`FinalSoft`, `FinalFiber`, `FinalPeel`, `FinalZero`, `FinalAlgo`,
`FinalParts`, `FinalBound`, `Final`, `FinalRelabel` (arbitrary names).
-/

open Finset ColoringFiveQuarters Potts.Counting

set_option linter.unusedSectionVars false

namespace Potts.Final

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A : V → Finset ℕ} {p : ℕ} {β : Sym2 V → ℚ} {ε δ : ℚ}

/-- Proof: `if_neg` in `finalAlg`. (S) -/
theorem finalAlg_of_rotorTest_false (h : Potts.Rotor.rotorTest (zeroGraph G β) A = false)
    (w : Fin (finalLen G A p β ε δ) → Bool) : finalAlg G A p β ε δ w = 0 := by
  simp [finalAlg, h]

/-- **Positivity.**
Proof: `rotorTest_zeroGraph_iff` gives the main branch; `estimate_pos` with
`lamR_pos_le` for the remainder; `Finset.prod_pos` with `compEst_pos` and
`parts_pos`. (S) -/
theorem finalAlg_pos (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hspare : ∀ v, ∑ e ∈ G.incidenceFinset v, (1 - β e) ≤ ((A v).card : ℚ))
    (hε : 0 < ε) (hε1 : ε < 1) (hZ : 0 < trueZ G β A)
    (w : Fin (finalLen G A p β ε δ) → Bool) : 0 < finalAlg G A p β ε δ w := by
  have hT : Potts.Rotor.rotorTest (zeroGraph G β) A = true :=
    (rotorTest_zeroGraph_iff hβ hspare).2 hZ
  obtain ⟨-, hC⟩ := parts_pos hβ hspare hε hZ
  unfold finalAlg
  rw [if_pos hT]
  apply mul_pos
  · unfold remEst
    exact estimate_pos (by exact_mod_cast (lamR_pos_le (G := G) (A := A) (β := β) hε hε1).1) _
  · exact Finset.prod_pos fun c _ => compEst_pos hβ hε hε1 c _ (hC c)

/-- **Assembly on the success events.**
Proof: main branch (`rotorTest_zeroGraph_iff`). `hall none` gives
`LogClose τ Ẑ_R ZR`; `compEst_logClose` with `hall (some ⟨c, j⟩)` and
`parts_pos` gives `LogClose τ Ẑ_c (Zc c)` for every `c`; `LogClose.prod` and
`LogClose.mul` give `LogClose ((|TComp| + 1) τ) Ẑ ((Π Zc) ZR)` (commute the
product), and `(|TComp| + 1) τ ≤ (n + 1) τ = ε/4` (`card_TComp_le`).
`decomposition_bounds` and `logClose_of_one_sub_mul_le` (`θ = ε/128`) give
`LogClose (ε/64) Z ((Π Zc) ZR)`; conclude with `LogClose.symm`,
`LogClose.trans`, `LogClose.mono`. (M) -/
theorem finalAlg_logClose (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hspare : ∀ v, ∑ e ∈ G.incidenceFinset v, (1 - β e) ≤ ((A v).card : ℚ))
    (hε : 0 < ε) (hε1 : ε < 1) (hZ : 0 < trueZ G β A)
    (w : Fin (finalLen G A p β ε δ) → Bool)
    (hall : ∀ s, Good G A p β ε δ s (splitTape (subLen G A p β ε δ) w s)) :
    LogClose ((ε : ℝ) / 4 + ε / 64) (finalAlg G A p β ε δ w) (trueZ G β A) := by
  have hT : Potts.Rotor.rotorTest (zeroGraph G β) A = true :=
    (rotorTest_zeroGraph_iff hβ hspare).2 hZ
  obtain ⟨-, hC⟩ := parts_pos hβ hspare hε hZ
  have hrem := hall none
  have hcomp : ∀ c ∈ (univ : Finset (TComp G A β ε)),
      LogClose (tauQ V ε) (compEst G A p β ε δ c
        (fun j => splitTape (subLen G A p β ε δ) w (some ⟨c, j⟩))) (Zc G A β ε c) :=
    fun c _ => compEst_logClose hβ c _ (fun j => hall (some ⟨c, j⟩)) (hC c)
  have hmul := hrem.mul (LogClose.prod univ hcomp)
  have hdec := decomposition_bounds hβ hspare hε
  have hε0 : (0 : ℝ) < ε := by exact_mod_cast hε
  have hε1' : (ε : ℝ) < 1 := by exact_mod_cast hε1
  have hD : LogClose (2 * ((ε : ℝ) / 128)) (trueZ G β A)
      ((∏ c, Zc G A β ε c) * ZR G A β ε) :=
    logClose_of_one_sub_mul_le hZ hdec.2 hdec.1 (by positivity) (by linarith)
  have hsum : (tauQ V ε : ℝ) + ∑ _c : TComp G A β ε, (tauQ V ε : ℝ) ≤ (ε : ℝ) / 4 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : (Fintype.card (TComp G A β ε) : ℝ) ≤ Fintype.card V := by
      exact_mod_cast card_TComp_le
    have hτ : (tauQ V ε : ℝ) = (ε : ℝ) / (4 * (Fintype.card V + 1)) := by
      simp [tauQ]
    rw [hτ]
    have hn : (0 : ℝ) < Fintype.card V + 1 := by positivity
    have h0 : (0 : ℝ) ≤ (ε : ℝ) / (4 * (Fintype.card V + 1)) := by positivity
    calc (ε : ℝ) / (4 * (Fintype.card V + 1)) +
          (Fintype.card (TComp G A β ε) : ℝ) * ((ε : ℝ) / (4 * (Fintype.card V + 1)))
        = (1 + (Fintype.card (TComp G A β ε) : ℝ)) * ((ε : ℝ) / (4 * (Fintype.card V + 1))) := by
          ring
      _ ≤ (1 + (Fintype.card V : ℝ)) * ((ε : ℝ) / (4 * (Fintype.card V + 1))) := by
          gcongr
      _ = (ε : ℝ) / 4 := by field_simp; ring
  unfold finalAlg
  rw [if_pos hT]
  have h1 := hmul.mono hsum
  rw [mul_comm (ZR G A β ε)] at h1
  have h2 := h1.trans hD.symm
  exact h2.mono (by linarith)

/-- **Success probability on positive instances.**
Proof: `tapeProb_mono` from the event `∀ s, Good s (splitTape subLen w s)`:
on it, `finalAlg_logClose` and `abs_sub_le_of_logClose`
(`2 (ε/4 + ε/64) ≤ ε`, `ε/4 + ε/64 ≤ 1`). Its probability is at least
`1 - Σ_s δ' = 1 - δ` by `tapeProb_splitTape_union`, `good_prob` and
`card_Sub_mul_failQ` (`Finset.sum_const`, `Finset.card_univ`). (S) -/
theorem finalAlg_success (hA : ∀ v, A v ⊆ range p)
    (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hspare : ∀ v, ∑ e ∈ G.incidenceFinset v, (1 - β e) ≤ ((A v).card : ℚ))
    (hε : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ) (hδ1 : δ < 1) (hZ : 0 < trueZ G β A) :
    1 - (δ : ℝ) ≤ tapeProb fun w : Fin (finalLen G A p β ε δ) → Bool =>
      |finalAlg G A p β ε δ w - trueZ G β A| ≤ ε * trueZ G β A := by
  have hε0 : (0 : ℝ) < ε := by exact_mod_cast hε
  have hε1' : (ε : ℝ) < 1 := by exact_mod_cast hε1
  have hsub : ∀ w : Fin (finalLen G A p β ε δ) → Bool,
      (∀ s, Good G A p β ε δ s (splitTape (subLen G A p β ε δ) w s)) →
        |finalAlg G A p β ε δ w - trueZ G β A| ≤ ε * trueZ G β A := by
    intro w hall
    have h2 := abs_sub_le_of_logClose (finalAlg_logClose hβ hspare hε hε1 hZ w hall)
      (by linarith)
    calc _ ≤ 2 * ((ε : ℝ) / 4 + ε / 64) * trueZ G β A := h2
      _ ≤ ε * trueZ G β A := by nlinarith
  have hU := tapeProb_splitTape_union (subLen G A p β ε δ) (Good G A p β ε δ)
    (d := fun _ => (failQ G A β ε δ : ℝ)) (fun s => good_prob hA hβ hspare hε hε1 hδ hδ1 hZ s)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_Sub_mul_failQ] at hU
  exact hU.trans (tapeProb_mono hsub)

/-- **Heterogeneous antiferromagnetic List Potts FPRAS.**

For a finite simple graph `G`, explicit lists `A v ⊆ range p`, rational edge
factors `0 ≤ β e ≤ 1` with `Σ_{e ∋ v} (1 - β e) ≤ |A v|` at every site, and
rational `0 < ε, δ < 1`, the algorithm `finalAlg G A p β ε δ` reads a tape of
`finalLen G A p β ε δ` fair bits and
1. its zero test is exact: the rotor test on the graph of zero-weight edges
   succeeds iff `Z > 0`;
2. `Z = 0` gives output `0` on every tape;
3. `Z > 0` gives a positive output on every tape;
4. `|output - Z| ≤ ε Z` with probability at least `1 - δ`;
5. the tape length is at most `2²⁵⁶ N⁸⁰ ε⁻³² (log(1/δ) + 1)`,
   `N = n + m + p + 2`, with no dependence on the size of the rationals.

(1)–(5) are the formal content; the polynomial running time of `finalAlg` is
argued informally from the definitions (design note, "What is formal"). The
bound (5) is polynomial in the number `p`; for lists with large names see
`list_potts_fpras_names` (`FinalRelabel`), with `|U|` in place of `p`.

Proof: `subst hZdef` (`trueZ` is the displayed sum by `rfl`);
(1) `rotorTest_zeroGraph_iff`; (2) from (1) the test fails, then
`finalAlg_of_rotorTest_false`; (3) `finalAlg_pos`; (4) `trueZ_nonneg` splits
into `Z = 0` (output `0 = Z` on every tape, `tapeProb_of_forall`) and `Z > 0`
(`finalAlg_success`); (5) `finalLen_le` (`sizeN` unfolds). (S) -/
theorem list_potts_fpras {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : V → Finset ℕ) (p : ℕ)
    (hA : ∀ v, A v ⊆ Finset.range p) (β : Sym2 V → ℚ)
    (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hspare : ∀ v, ∑ e ∈ G.incidenceFinset v, (1 - β e) ≤ ((A v).card : ℚ))
    (ε δ : ℚ) (hε : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ) (hδ1 : δ < 1)
    (Z : ℝ) (hZdef : Z = ∑ x ∈ Fintype.piFinset A, ∏ e ∈ mono G x, (β e : ℝ)) :
    (Potts.Rotor.rotorTest (zeroGraph G β) A = true ↔ 0 < Z) ∧
    (Z = 0 → ∀ w : Fin (finalLen G A p β ε δ) → Bool, finalAlg G A p β ε δ w = 0) ∧
    (0 < Z → ∀ w : Fin (finalLen G A p β ε δ) → Bool, 0 < finalAlg G A p β ε δ w) ∧
    1 - (δ : ℝ) ≤ tapeProb (fun w : Fin (finalLen G A p β ε δ) → Bool =>
      |finalAlg G A p β ε δ w - Z| ≤ ε * Z) ∧
    (finalLen G A p β ε δ : ℝ) ≤
      2 ^ 256 * ((Fintype.card V : ℝ) + G.edgeFinset.card + p + 2) ^ 80 *
        (1 / (ε : ℝ)) ^ 32 * (Real.log (1 / (δ : ℝ)) + 1) := by
  have hZt : Z = trueZ G β A := hZdef
  subst hZt
  refine ⟨rotorTest_zeroGraph_iff hβ hspare, fun h0 w => ?_,
    fun hpos w => finalAlg_pos hβ hspare hε hε1 hpos w, ?_, ?_⟩
  · apply finalAlg_of_rotorTest_false
    cases hT : Potts.Rotor.rotorTest (zeroGraph G β) A
    · rfl
    · exact absurd ((rotorTest_zeroGraph_iff hβ hspare).1 hT) (by rw [h0]; exact lt_irrefl 0)
  · rcases (trueZ_nonneg (A := A) hβ).eq_or_lt with h0 | hpos
    · have hT : Potts.Rotor.rotorTest (zeroGraph G β) A = false := by
        cases hT : Potts.Rotor.rotorTest (zeroGraph G β) A
        · rfl
        · exact absurd ((rotorTest_zeroGraph_iff hβ hspare).1 hT) (by rw [← h0]; exact lt_irrefl 0)
      refine le_of_le_of_eq ?_ (tapeProb_of_forall fun w => ?_).symm
      · have : (0 : ℝ) < δ := by exact_mod_cast hδ
        linarith
      · rw [finalAlg_of_rotorTest_false hT, ← h0]
        simp
    · exact finalAlg_success hA hβ hspare hε hε1 hδ hδ1 hpos
  · have h := finalLen_le (G := G) (A := A) (p := p) (β := β) hε hε1 hδ hδ1
    simpa only [sizeN] using h

end

end Potts.Final
