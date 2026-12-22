import Endpoint.HistoryInsert
import Endpoint.HistoryLossAppend
import Endpoint.JointReportParent

/-! # The restricted report law is supported on marked extensions -/

open Finset ColoringFiveQuarters
open scoped Classical

namespace Endpoint.History.Frame

open ReportLaw JointReport

variable {V C S : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  {t : ℕ} (A : Frame V C) (d : C)

private lemma next_adj {v w i : V} {e : Event V C} (hf : A.factor i e ≠ 0)
    (hadj : (A.next i d e).graph.Adj v w) :
    A.graph.Adj v w ∧ (e ≠ none → w ≠ i) := by
  cases e with
  | none => exact ⟨hadj,fun h => (h rfl).elim⟩
  | some y =>
    rw [next, dif_pos (factor_some hf)] at hadj
    change (Erasure.isolate A.graph i).Adj v w at hadj
    rw [Erasure.isolate_adj] at hadj
    exact ⟨hadj.1,fun _ => hadj.2.2⟩

/-- A surviving edge avoids every center that was erased on this branch. -/
lemma finish_adj_second {v w : V} (a : Fin t → V) (e : Trace V C t) (hf : A.product d a e ≠ 0)
    (hadj : (A.finish d a e).graph.Adj v w) :
    A.graph.Adj v w ∧ ∀ k, e k ≠ none → w ≠ a k := by
  induction t generalizing A with
  | zero => exact ⟨hadj,fun k => Fin.elim0 k⟩
  | succ n ih =>
    rw [product] at hf
    obtain ⟨ht,hs⟩ := ih _ (Fin.tail a) (Fin.tail e) (right_ne_zero_of_mul hf) hadj
    obtain ⟨ha,hb⟩ := A.next_adj d (left_ne_zero_of_mul hf) ht
    exact ⟨ha,fun k => Fin.cases hb (fun j => hs j) k⟩

variable (j : S ↪ V) (h : Record S V C t) (i : Free h) (y : Index V C)

local notation "B" => (A.endFrame d j h)
local notation "v" => (j i.val)

theorem ratio_zero_of_not_marked (x : V → Option C) (ρ : ℝ)
    (hp : 0 < A.mass d (schedule j h) h.2)
    (he : (B).eventMass v (some y) ≠ 0)
    (hm : ¬ A.marked d j (snoc h i (some y))) :
    ratio x ((B).graph.neighborFinset v) ((B).original v) ρ y = 0 := by
  by_contra hr
  have hu : Thinning.u ((B).original v) ρ x ((B).graph.neighborFinset v) y ≠ 0 :=
    fun hz => hr (by rw [ratio,hz,zero_div])
  have hprod : A.product d (schedule j h) h.2 ≠ 0 := by
    intro hz
    simp [history_mass,hz] at hp
  apply hm
  refine ⟨?_,y,?_,?_,?_⟩
  · rw [mass_snoc]
    exact mul_pos hp (lt_of_le_of_ne (finE_nonneg _ (fun σ _ => (B).prob_nonneg _ _ σ)) he.symm)
  · simp [snoc]
  · have hy := Thinning.restricted_support _ _ _ _ hu
      (show v ∉ (B).graph.neighborFinset v by simp)
    rcases y with ⟨⟩ | _ | ⟨c,_ | _,P,N⟩
    · exact .inl rfl
    · contradiction
    · contradiction
    · exact .inr ⟨c,P,N,rfl⟩
  · intro k
    rw [schedule_snoc]
    simp only [snoc,Fin.snoc_castSucc]
    intro hk
    apply Thinning.restricted_support _ _ _ _ hu
    intro hm'
    rw [SimpleGraph.mem_neighborFinset] at hm'
    exact (A.finish_adj_second d (schedule j h) h.2 hprod hm').2 k hk rfl

theorem H_zero_of_not_marked {W : Type*} [Fintype W] {ρ : ℝ}
    (D : Draw ((B).original v) ρ W) (x : V → Option C) (g : Index V C → ℝ)
    (Z : W → ℝ) (n : ℕ) (p : Index V C → ℝ) (regular : Bool)
    (hρ : 0 < ρ) (hρ' : ρ < 1)
    (hp : 0 < A.mass d (schedule j h) h.2)
    (he : (B).eventMass v (some y) ≠ 0)
    (hm : ¬ A.marked d j (snoc h i (some y))) :
    D.H x ((B).graph.neighborFinset v) g Z n p regular y = 0 :=
  D.H_support x _ g Z n hρ hρ' ((B).slack v) p regular y
    (A.ratio_zero_of_not_marked d j h i y x ρ hp he hm)

end Endpoint.History.Frame
