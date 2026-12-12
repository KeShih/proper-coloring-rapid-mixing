import Endpoint.ForestApplications
import Endpoint.RouteTerminal

/-! # The root tree inequality on each terminal list-coloring space -/

open Finset ColoringFiveQuarters Endpoint.Pinning
open scoped Classical

namespace Endpoint.TerminalForest

universe u

variable {V H : Type u} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}
  {f : (V → ℕ) → ℝ} {p : RevealProfile H} {k₀ : ℕ}

/-- An explicit graph and list assignment for every terminal history. -/
structure Model (t : TerminalLaw G q f p k₀) where
  encode : (V → Fin q) ≃ Fin t.labels
  graph : H × Fin t.pins → SimpleGraph V
  lists : H × Fin t.pins → V → Finset (Fin q)
  admissible : ∀ z, TruePin.Admissible (graph z) (lists z)
  space : ∀ z, t.space z = (Ω (graph z) (lists z)).map encode.toEmbedding

noncomputable section
namespace Model

variable {t : TerminalLaw G q f p k₀} (M : Model t)
  (z : H × Fin t.pins)

local notation "X" => (V → Fin q)
local notation "Y" => (H × Fin t.pins)

/-- Directed inversions, defined even when the list problem has no solution. -/
def pairs : Finset (X × X) :=
  ((Ω (M.graph z) (M.lists z)) ×ˢ (Ω (M.graph z) (M.lists z))).filter
    fun e => TreeFlip (M.graph z) univ e.1 e.2

lemma pairs_eq (σ : X) :
    M.pairs z = inversions (M.graph z) (M.lists z) univ σ := by
  ext e
  simp [pairs, mem_inversions, pinned]

lemma mem_pairs {e : X × X} (h : e ∈ M.pairs z) :
    (e.1 ∈ Ω (M.graph z) (M.lists z) ∧ e.2 ∈ Ω (M.graph z) (M.lists z)) ∧
    TreeFlip (M.graph z) univ e.1 e.2 :=
  ⟨mem_product.mp (mem_filter.mp h).1, (mem_filter.mp h).2⟩

lemma endpoints {e : X × X} (h : e ∈ M.pairs z) :
    M.encode e.1 ∈ t.space z ∧ M.encode e.2 ∈ t.space z := by
  obtain ⟨⟨hl, hr⟩, _⟩ := M.mem_pairs z h
  rw [M.space]
  exact ⟨mem_map.mpr ⟨_,hl,rfl⟩, mem_map.mpr ⟨_,hr,rfl⟩⟩

def excess (e : X × X) : ℝ :=
  ∑ i ∈ changed univ e.1 e.2,
    ((M.lists z i).card - ((M.graph z).degree i : ℝ))

theorem excess_ge {e : X × X} (h : e ∈ M.pairs z) : 2 ≤ M.excess z e := by
  obtain ⟨⟨hl, hr⟩, ht⟩ := M.mem_pairs z h
  have hsp (i : V) (hi : i ∈ changed univ e.1 e.2) :
      2 ≤ ((M.lists z i).card - ((M.graph z).degree i : ℝ)) := by
    rcases M.admissible z i with hs | hs
    · exact ((mem_filter.mp hi).2 (card_le_one.mp hs _
        (((mem_Ω_iff ..).mp hl).1 i) _ (((mem_Ω_iff ..).mp hr).1 i))).elim
    · rw [le_sub_iff_add_le, add_comm]
      exact_mod_cast hs
  obtain ⟨i⟩ := ht.1.connected.nonempty
  exact (hsp _ i.property).trans (single_le_sum (fun j hj =>
    (show (0:ℝ) ≤ 2 by norm_num).trans (hsp j hj)) i.property)

def coefficient (e : X × X) : ℝ :=
  t.probability z / (2 * (t.space z).card) / M.excess z e

theorem coefficient_nonneg {e : X × X} (he : e ∈ M.pairs z) :
    0 ≤ M.coefficient z e :=
  div_nonneg (div_nonneg (t.nonneg z) (by positivity))
    ((show (0:ℝ) ≤ 2 by norm_num).trans (M.excess_ge z he))

theorem coefficient_bound {e : X × X} (he : e ∈ M.pairs z) :
    M.coefficient z e ≤ t.probability z / (t.space z).card / 2 := by
  unfold coefficient
  refine (div_le_self (div_nonneg (t.nonneg z) (by positivity))
    ((show (1 : ℝ) ≤ 2 by norm_num).trans (M.excess_ge z he))).trans_eq ?_
  simp only [div_eq_mul_inv]
  ring

theorem curvature :
    t.probability z * finVar (t.space z) (t.value z) ≤
      ∑ e ∈ M.pairs z, M.coefficient z e *
        (t.value z (M.encode e.1) - t.value z (M.encode e.2)) ^ 2 := by
  have hvar : finVar (t.space z) (t.value z) =
      finVar (Ω (M.graph z) (M.lists z)) (fun x => t.value z (M.encode x)) := by
    simp [M.space,finVar,finNormSq,finInner,finE]
  rw [hvar]
  rcases (Ω (M.graph z) (M.lists z)).eq_empty_or_nonempty with h | ⟨σ,hσ⟩
  · simp [h,pairs,finVar,finNormSq,finInner,finE]
  have ht := root_tree_bound (M.graph z) (M.lists z) (M.admissible z) σ hσ
    (fun x => t.value z (M.encode x))
  refine (mul_le_mul_of_nonneg_left ht (t.nonneg z)).trans_eq ?_
  rw [← M.pairs_eq z σ, sum_div, mul_sum]
  refine sum_congr rfl fun e _ => ?_
  simp only [coefficient, excess, M.space, card_map,div_eq_mul_inv]
  ring

end Model
end
end Endpoint.TerminalForest
