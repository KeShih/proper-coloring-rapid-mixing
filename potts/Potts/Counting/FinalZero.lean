import Potts.Rotor.Bridge
import Potts.Counting.Basic

/-! # Input conventions and the exact zero test (COUNT.md §1, "Exact zeros")

The input factors are rationals `β : Sym2 V → ℚ`; the model uses their real
casts (`betaR`). The target is `trueZ G β A = Σ_{x ∈ piFinset A} Π_{e mono} β e`.

The *zero graph* keeps exactly the edges with `β e = 0` (`zeroGraph`). Its
degrees are at most the effective degrees, hence at most the list sizes
(`zeroGraph_degree_le`), so the rotor test decides its hard list
colorability exactly. An assignment has positive weight iff it is proper on
the zero graph, so `Z > 0 ↔ rotorTest (zeroGraph G β) A = true`
(`rotorTest_zeroGraph_iff`), for arbitrarily small positive rationals.
-/

open Finset ColoringFiveQuarters

set_option linter.unusedSectionVars false

namespace Potts.Final

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (β : Sym2 V → ℚ) (A : V → Finset ℕ)

/-- Real casts of the input factors. -/
def betaR (e : Sym2 V) : ℝ := (β e : ℝ)

/-- **The target**: the antiferromagnetic List Potts partition function. -/
def trueZ : ℝ := ∑ x ∈ Fintype.piFinset A, ∏ e ∈ mono G x, (β e : ℝ)

/-- The spanning graph of the zero-weight edges. -/
def zeroGraph : SimpleGraph V where
  Adj u v := G.Adj u v ∧ β s(u, v) = 0
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

instance instDecidableRelZeroGraph : DecidableRel (zeroGraph G β).Adj := fun u v =>
  decidable_of_iff (G.Adj u v ∧ β s(u, v) = 0) Iff.rfl

variable {G β A}

/-- Proof: `pw` has the indicator `x ∈ piFinset A`, which is one on the sum. (S) -/
theorem trueZ_eq_sum_pw : trueZ G β A = ∑ x ∈ Fintype.piFinset A, pw G (betaR β) A x := by
  unfold trueZ
  refine sum_congr rfl fun x hx => ?_
  simp [pw, hx, betaR]

/-- Proof: `sum_nonneg`, `prod_nonneg` (`Counting.mono_subset`). (S) -/
theorem trueZ_nonneg (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1) : 0 ≤ trueZ G β A := by
  unfold trueZ
  exact sum_nonneg fun x _ => prod_nonneg fun e he => by
    exact_mod_cast (hβ e (Counting.mono_subset x he)).1

/-- The real effective spare is the cast of the rational one.
Proof: `effSpare` unfolds to `|A v| - Σ (1 - β e)`; `push_cast`, `exact_mod_cast`. (S) -/
theorem effSpare_betaR_nonneg
    (hspare : ∀ v, ∑ e ∈ G.incidenceFinset v, (1 - β e) ≤ ((A v).card : ℚ)) (v : V) :
    0 ≤ effSpare G (betaR β) A v := by
  have h := hspare v
  have h' : ((∑ e ∈ G.incidenceFinset v, (1 - β e) : ℚ) : ℝ) ≤ (((A v).card : ℚ) : ℝ) :=
    Rat.cast_le.2 h
  push_cast at h'
  unfold effSpare betaR
  linarith

/-- Proof: `hβ` cast to `ℝ`. (S) -/
theorem betaR_mem_Icc (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1) :
    ∀ e ∈ G.edgeFinset, 0 ≤ betaR β e ∧ betaR β e ≤ 1 := by
  intro e he
  simp only [betaR]
  exact ⟨by exact_mod_cast (hβ e he).1, by exact_mod_cast (hβ e he).2⟩

/-- Zero-edge degrees are at most list sizes.
Proof: each zero edge at `v` contributes `1 - 0 = 1` to `Σ_{e ∋ v} (1 - β e) ≤ |A v|`,
the others `≥ 0` (`β ≤ 1`); `Counting.sum_incidenceFinset` and the
`neighborFinset` of `zeroGraph` is a filter of `G.neighborFinset`. (S) -/
theorem zeroGraph_degree_le (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hspare : ∀ v, ∑ e ∈ G.incidenceFinset v, (1 - β e) ≤ ((A v).card : ℚ)) (v : V) :
    (zeroGraph G β).degree v ≤ (A v).card := by
  have h := hspare v
  rw [Counting.sum_incidenceFinset (fun e => 1 - β e)] at h
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hsub : (zeroGraph G β).neighborFinset v =
      (G.neighborFinset v).filter (fun w => β s(v, w) = 0) := by
    ext w
    rw [mem_filter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
    rfl
  rw [hsub]
  have hle : (((G.neighborFinset v).filter (fun w => β s(v, w) = 0)).card : ℚ) ≤
      ∑ w ∈ G.neighborFinset v, (1 - β s(v, w)) := by
    rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
    refine sum_le_sum fun w hw => ?_
    have hadj : G.Adj v w := (SimpleGraph.mem_neighborFinset _ _ _).1 hw
    have hb := hβ s(v, w) (by simpa using hadj)
    split_ifs with h0
    · rw [h0]; simp
    · linarith [hb.2]
  exact_mod_cast hle.trans h

/-- Positive weight iff proper on the zero graph.
Proof: `x ∈ Ω (zeroGraph G β) A` iff `x ∈ piFinset A` and no monochromatic edge has
`β e = 0` (`Counting.mem_mono_mk`); then `Π_{mono} β e > 0` (all factors `> 0`
since `0 ≤ β e`); otherwise some factor is `0`. Sum of nonnegative terms is
positive iff some term is (`Finset.sum_pos_iff_of_nonneg`). (S) -/
theorem trueZ_pos_iff (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1) :
    0 < trueZ G β A ↔ (Ω (zeroGraph G β) A).Nonempty := by
  unfold trueZ
  have hnn : ∀ x ∈ Fintype.piFinset A, 0 ≤ ∏ e ∈ mono G x, (β e : ℝ) := fun x _ =>
    prod_nonneg fun e he => by exact_mod_cast (hβ e (Counting.mono_subset x he)).1
  rw [Finset.sum_pos_iff_of_nonneg hnn]
  constructor
  · rintro ⟨x, hx, hpos⟩
    refine ⟨x, (mem_Ω_iff ..).2 ⟨fun v => Fintype.mem_piFinset.1 hx v, fun u v huv hxuv => ?_⟩⟩
    have hmem : s(u, v) ∈ mono G x := Counting.mem_mono_mk.2 ⟨huv.1, hxuv⟩
    have h0 : ∏ e ∈ mono G x, (β e : ℝ) = 0 := prod_eq_zero hmem (by simp [huv.2])
    linarith
  · rintro ⟨x, hx⟩
    obtain ⟨h1, h2⟩ := (mem_Ω_iff ..).1 hx
    refine ⟨x, Fintype.mem_piFinset.2 h1, prod_pos fun e he => ?_⟩
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨hadj, hxuv⟩ := Counting.mem_mono_mk.1 he
      have hb := (hβ s(u, v) (by simpa using hadj)).1
      have hne : β s(u, v) ≠ 0 := fun h0 => h2 u v ⟨hadj, h0⟩ hxuv
      exact_mod_cast lt_of_le_of_ne hb (Ne.symm hne)

/-- **Exact zero test.**
Proof: `Potts.Rotor.rotorTest_iff_nonempty (zeroGraph_degree_le hβ hspare)` and
`trueZ_pos_iff`. (S) -/
theorem rotorTest_zeroGraph_iff (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hspare : ∀ v, ∑ e ∈ G.incidenceFinset v, (1 - β e) ≤ ((A v).card : ℚ)) :
    Potts.Rotor.rotorTest (zeroGraph G β) A = true ↔ 0 < trueZ G β A := by
  rw [Potts.Rotor.rotorTest_iff_nonempty (zeroGraph_degree_le hβ hspare), trueZ_pos_iff hβ]

end

end Potts.Final
