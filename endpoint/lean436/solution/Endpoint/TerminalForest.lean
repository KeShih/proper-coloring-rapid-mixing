import Endpoint.TerminalForestEdges
import Endpoint.TerminalForestCount

/-! # Incidence of the terminal tree edges under a uniform posterior -/

open Finset ColoringFiveQuarters Endpoint.Pinning Endpoint.Routing
open scoped Classical
noncomputable section

namespace Endpoint.TerminalForest.Model

universe u

variable {V H : Type u} [Fintype V] [DecidableEq V] [Fintype H]
  {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}
  {f : (V → ℕ) → ℝ} {p : RevealProfile H} {k₀ : ℕ}
  {t : TerminalLaw G q f p k₀} (M : Model t)

local notation "X" => (V → Fin q)
local notation "Y" => (H × Fin t.pins)

def touching (z : Y) (l : Fin t.labels) (b : Bool) :=
  (M.pairs z).filter fun e => M.encode (if b then e.2 else e.1) = l

omit [Fintype H] in
lemma touching_card (z : Y) (l : Fin t.labels) (b : Bool) :
    (M.touching z l b).card ≤ Fintype.card V * q := by
  unfold touching
  rw [M.pairs_eq z (M.encode.symm l)]
  cases b
  · simpa only [Bool.false_eq_true, if_false, Equiv.eq_symm_apply] using
      left_count (M.graph z) (M.lists z) (M.encode.symm l) (M.encode.symm l)
  · simpa only [if_true, Equiv.eq_symm_apply] using
      right_count (M.graph z) (M.lists z) (M.encode.symm l) (M.encode.symm l)

lemma load_eq (z : Y) (l : Fin t.labels) (b : Bool) :
    load M.edges.weight (fun i => M.edges.finish i b) (z,l) =
      ∑ e ∈ M.touching z l b, M.coefficient z e := by
  unfold touching
  rw [sum_filter, ← M.sum_owned z (fun w e =>
    if M.encode (if b then e.2 else e.1) = l then M.coefficient w e else 0), sum_filter]
  unfold load
  refine sum_congr rfl fun i _ => ?_
  cases b <;> simp only [TerminalEdges.finish,edges,Prod.mk.injEq,Bool.false_eq_true,
    if_false,if_true,ite_and]

/-- Uniformity within each terminal history suffices, including histories
with no legal labels. Neither positivity of the history weight nor a
distinguished legal coloring is needed. -/
theorem load_le
    (hu : ∀ z l, l ∈ t.space z → t.probability z / (t.space z).card ≤ t.outcomeMass (z,l))
    (z : Y) (l : Fin t.labels) (b : Bool) :
    load M.edges.weight (fun i => M.edges.finish i b) (z,l) ≤
      (Fintype.card V : ℝ) * q * (t.outcomeMass (z,l) / 2) := by
  rw [M.load_eq]
  calc
    _ ≤ ∑ _ ∈ M.touching z l b, t.outcomeMass (z,l) / 2 := by
      refine sum_le_sum fun e he => ?_
      obtain ⟨hp, hmem⟩ := mem_filter.mp he
      have hl : l ∈ t.space z := by
        rw [← hmem]
        cases b
        · exact (M.endpoints z hp).1
        · exact (M.endpoints z hp).2
      exact (M.coefficient_bound z hp).trans (div_le_div_of_nonneg_right
        (hu z l hl) (by norm_num))
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast M.touching_card z l b)
        (div_nonneg (t.outcome_nonneg _) (by norm_num))

theorem incidence
    (hu : ∀ z l, l ∈ t.space z → t.probability z / (t.space z).card ≤ t.outcomeMass (z,l)) :
    M.edges.IncidenceBound ((Fintype.card V : ℝ) * q) := by
  rintro ⟨z,l⟩
  exact (add_le_add (M.load_le hu z l false) (M.load_le hu z l true)).trans_eq (by ring)

end Endpoint.TerminalForest.Model
