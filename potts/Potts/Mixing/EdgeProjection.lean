import Potts.Mixing.Defs
import Potts.Model.Gap
import Potts.Prob.Poincare
import Potts.Mixing.EdgeCond
import Potts.Mixing.EdgePoincare

/-! # Edge projection estimate (MIXING.md, lines 19–33)

For a List Potts measure with positive edge factors, let `E` be a set of
edges and let the positive masses satisfy `w_i ≥ deg_E i` and
`a · w_i ≤ effSpare i` at every movable site. Then
`Σ_{e ∈ E} Var(E[f | X_e]) ≤ (4 (q - 1) / a) · Var f`.

Proof plan: the averaged forest generator without blanks (`lam = 0`) has
`a ⟨g, L g⟩ ≤ 2 ‖L g‖²` (`averaged_gap`) and kernel the constants (the
empty hard graph has positive prior and allows every single-site move),
so `a Var g ≤ 2 ⟨g, L g⟩` (`poincare_of_gap`). For `g = Σ_e g_e` with
centered edge functions, each `g_e` depends on at most the two orientation
bits of its endpoints, so a mode `S` with winner `C` sees at most
`Σ_{i ∈ C} deg_E i ≤ W_C` edges; Cauchy–Schwarz and Parseval give
`⟨g, L g⟩ ≤ 2 (q - 1) Σ_e E[g_e²]`, as at most `2(q-1)` label pairs touch
a given edge at a given state. Duality turns this into the stated bound.

The helpers live in the namespace `Potts.EdgeProj`: `EdgeLocal` and
`EdgeEnergy` (one hard instance), `EdgeBridge` (the flag model with
`lam = 0` has spin weight `pw`), `EdgePoincare` (Poincaré inequality and
averaged edge energy) and `EdgeCond` (tower property and duality). The
hypothesis `hE` is not needed.
-/

open Finset ColoringFiveQuarters

namespace Potts

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem edge_projection (G : SimpleGraph V) [DecidableRel G.Adj] (β : Sym2 V → ℝ)
    (A : V → Finset ℕ) (q : ℕ) (hA : ∀ v, A v ⊆ range q)
    (hβ : ∀ e ∈ G.edgeFinset, 0 < β e ∧ β e ≤ 1)
    (E : Finset (Sym2 V)) (hE : E ⊆ G.edgeFinset)
    {a : ℝ} (ha : 0 < a) (w : V → ℝ) (hw : ∀ i, 0 < w i)
    (hwd : ∀ i, (edgeDeg E i : ℝ) ≤ w i)
    (hs : ∀ i, 2 ≤ (A i).card → a * w i ≤ effSpare G β A i)
    (f : (V → ℕ) → ℝ) :
    ∑ e ∈ E, wVar (Fintype.piFinset A) (pw G β A)
        (condE (Fintype.piFinset A) (pw G β A) f (ends e)) ≤
      (4 * ((q : ℝ) - 1) / a) * wVar (Fintype.piFinset A) (pw G β A) f := by
  -- The argument does not use `hE`: the edges of `E` need not be edges of `G`.
  -- At most one state: every variance vanishes.
  by_cases hdeg : (Fintype.piFinset A).card ≤ 1
  · rw [EdgeProj.wVar_eq_zero_of_card_le_one hdeg, mul_zero]
    exact (sum_eq_zero fun e _ => EdgeProj.wVar_eq_zero_of_card_le_one hdeg _ _).le
  rw [not_le] at hdeg
  -- Two states force a list with two labels below `q`.
  have hq : 2 ≤ q := by
    by_contra hq
    apply (not_le.mpr hdeg)
    rw [card_le_one]
    intro x hx y hy
    funext i
    have hAi : (A i).card ≤ 1 := (card_le_card (hA i)).trans (by rw [card_range]; omega)
    exact card_le_one.mp hAi _ (Fintype.mem_piFinset.mp hx i) _ (Fintype.mem_piFinset.mp hy i)
  have hβ' : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1 :=
    fun e he => ⟨(hβ e he).1.le, (hβ e he).2⟩
  have hK : 0 ≤ 4 * ((q : ℝ) - 1) / a := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    exact div_nonneg (by linarith) ha.le
  refine EdgeProj.edge_sum_var_le
    (fun x hx => EdgeProj.pw_pos G β A (fun e he => (hβ e he).1) hx)
    (card_pos.mp (by omega)) E f hK ?_
  -- Gap and edge energy for a centered sum of edge-local functions.
  intro φ hφ hmean
  have hP := EdgeProj.poincare_avgGen G β A q hA hβ hw ha hs (fun y => ∑ e ∈ E, φ e y)
  have hEn := EdgeProj.avgGen_energy_le G β A q hA (by omega) hβ' E hw hwd φ hφ
  rw [hmean, zero_pow two_ne_zero, zero_div, sub_zero] at hP
  rw [div_mul_eq_mul_div, le_div_iff₀ ha]
  nlinarith

end

end Potts
