import Bit.Assembly
import Bit.Bounds
/-! A single integer budget for all subinstances of the estimator. -/
open Potts Potts.Counting Potts.Final Finset
noncomputable section
namespace Bit

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A : V → Finset ℕ} {p : ℕ} {β : Sym2 V → ℚ} {ε δ : ℚ} {N E D : ℕ}

structure Control (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℕ) (ε δ : ℚ)
    (N E D : ℕ) : Prop where
  size : Fintype.card V + G.edgeFinset.card + p + 2 ≤ N
  acc : invUp ε ≤ E
  failure : Nat.clog 2 (invUp δ) ≤ D
  epos : 0 < ε
  eone : ε < 1
  dpos : 0 < δ
  done : δ < 1

lemma Control.parts (h : Control G p ε δ N E D) :
    Fintype.card (Sub G A β ε) ≤ subBound N := by
  have hp := h.size
  apply card_Sub_le.trans
  unfold subBound
  gcongr <;> omega

lemma Control.bounds (h : Control G p ε δ N E D) :
    (sizeN G p ≤ (N:ℝ)) ∧ (1/(ε:ℝ) ≤ (E:ℝ)) := by
  unfold sizeN
  exact ⟨by exact_mod_cast h.size,(inv_le _).trans (Nat.cast_le.mpr h.acc)⟩

lemma invUp_le {x : ℚ} {k : ℕ} (h : 1 / (x:ℝ) ≤ (k:ℝ)) : invUp x ≤ k := by
  apply Nat.ceil_le.mpr
  exact_mod_cast h

lemma Control.invAct (h : Control G p ε δ N E D) {l : ℚ}
    (hl : 1 / (l:ℝ) ≤ 2 ^ 22 * sizeN G p ^ 7 * (1 / (ε : ℝ)) ^ 3) :
    invUp l ≤ activityBound N E := by
  apply invUp_le
  apply hl.trans
  have h1 := h.bounds.1
  have h2 := h.bounds.2
  have hn : 0 ≤ sizeN G p := by unfold sizeN; positivity
  have he : 0 < (ε:ℝ) := by exact_mod_cast h.epos
  unfold activityBound
  push_cast
  gcongr <;> norm_num

lemma Control.e_bound (h : Control G p ε δ N E D) : invUp (accQ V ε) ≤ errorBound N E := by
  apply invUp_le
  apply (inv_accQ_le (G := G) (p := p) h.epos).trans
  have h1 := h.bounds.1
  have h2 := h.bounds.2
  have hn : 0 ≤ sizeN G p := by unfold sizeN; positivity
  have he : 0 < (ε:ℝ) := by exact_mod_cast h.epos
  unfold errorBound
  push_cast
  gcongr <;> norm_num

lemma Control.rem (h : Control G p ε δ N E D) :
    Limits (Fintype.card (RP G A β ε)) (remGraph G (betaR β) (etaR G ε) A).edgeFinset.card
      p N E D (lamR G A β ε) (accQ V ε) (failQ G A β ε δ) := by
  have hc := h.size
  exact ⟨card_RP_le.trans (by omega),remGraph_card_edges_le.trans (by omega),by omega,
    h.invAct (inv_lamR_le h.epos h.eone),h.e_bound,
    rounds_bound Fintype.card_pos h.dpos h.parts h.failure⟩

lemma Control.whole (h : Control G p ε δ N E D) (c : TComp G A β ε) :
    Limits (Fintype.card c) c.toSimpleGraph.edgeFinset.card
      p N E D (lamC G A β ε c) (accQ V ε) (failQ G A β ε δ) := by
  have hc := h.size
  exact ⟨(card_comp_le c).trans (by omega),(cGraph_card_edges_le c).trans (by omega),by omega,
    h.invAct (inv_lamC_le h.epos h.eone c),h.e_bound,
    rounds_bound Fintype.card_pos h.dpos h.parts h.failure⟩

lemma Control.peel (h : Control G p ε δ N E D) (c : TComp G A β ε) (j : Fin c.toSimpleGraph.edgeFinset.card) :
    Limits (Fintype.card c) (peelGraph c.toSimpleGraph j).edgeFinset.card
      p N E D (lamC G A β ε c) (accQ V ε) (failQ G A β ε δ) := by
  have hc := h.size
  exact { h.whole c with hm := (peelGraph_card_edges_le c j).trans (by omega) }

lemma Control.tape (h : Control G p ε δ N E D) :
    finalLen G A p β ε δ ≤ tapeBound N E D := by
  have hsub (s : Sub G A β ε) : subLen G A p β ε δ s ≤ unitBound N E D := by
    rcases s with _|⟨c,_|j⟩
    · exact (h.rem (A := A) (β := β)).tape _ _
    · exact (h.whole c).tape _ _
    · exact (h.peel c j).tape _ _
  refine (sum_le_sum (s := univ) fun s _ => hsub s).trans ?_
  rw [sum_const,card_univ,smul_eq_mul]
  exact Nat.mul_le_mul_right _ h.parts

end Bit
