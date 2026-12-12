import Endpoint.SpareTailStep
import Endpoint.HistorySpare

/-! # Live neighbors still available for selection -/

open Finset ColoringFiveQuarters
open scoped Classical

noncomputable section

namespace Endpoint.History.Frame

variable {V C S : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  [Fintype S] {t n : ℕ} (A : Frame V C) (d : C) (j : S ↪ V)
  (σ : V → C)

open Erasure ReportLaw

omit [Fintype S] in
theorem adj_next {i v w : V} {e : Event V C}
    (hv : (A.next i d e).live v) (hw : (A.next i d e).live w) :
    (A.next i d e).graph.Adj v w ↔ A.graph.Adj v w := by
  cases e with
  | none => rfl
  | some y =>
    simp only [next] at hv hw ⊢
    split
    · rename_i h
      rw [dif_pos h] at hv hw
      simp [erase,isolate_adj,hv.2.1,hw.2.1]
    · rfl

omit [Fintype S] in
theorem adj_end (h : Record S V C t) {v w : V}
    (hv : (A.endFrame d j h).live v) (hw : (A.endFrame d j h).live w) :
    (A.endFrame d j h).graph.Adj v w ↔ A.graph.Adj v w := by
  induction t with
  | zero => rfl
  | succ t ih =>
    obtain ⟨⟨z,i,e⟩,rfl⟩ := (snocEquiv (S := S) (V := V) (C := C) (t := t)).surjective h
    change (A.endFrame d j (snoc z i e)).live v at hv
    change (A.endFrame d j (snoc z i e)).live w at hw
    change (A.endFrame d j (snoc z i e)).graph.Adj v w ↔ _
    rw [endFrame_snoc] at hv hw ⊢
    exact ((A.endFrame d j z).adj_next d hv hw).trans
      (ih z ((A.endFrame d j z).live_before d hv) ((A.endFrame d j z).live_before d hw))

def near (v : V) : Finset S := univ.filter fun i => A.graph.Adj (j i) v ∧ A.live (j i)

def pool (h : Record S V C t) (v : V) : Finset S :=
  (A.near j v).filter fun i => i ∉ Set.range h.1 ∧ (A.endFrame d j h).live (j i)

lemma pool_zero (h : Record S V C 0) (v : V) : A.pool d j h v = A.near j v := by
  apply filter_true_of_mem
  intro i hi
  exact ⟨fun ⟨z,_⟩ => Fin.elim0 z,(mem_filter.mp hi).2.2⟩

lemma pool_sub (h : Record S V C t) (v : V) : A.pool d j h v ⊆ A.near j v :=
  filter_subset ..

lemma pool_snoc (h : Record S V C t) (i : Free h) (e : Event V C) (v : V) :
    A.pool d j (snoc h i e) v ⊆ A.pool d j h v := by
  intro z hz
  obtain ⟨hnear,hn,hl⟩ := mem_filter.mp hz
  rw [endFrame_snoc] at hl
  refine mem_filter.mpr ⟨hnear,?_,(A.endFrame d j h).live_before d hl⟩
  rintro ⟨a,rfl⟩
  exact hn ⟨a.castSucc,Fin.snoc_castSucc (α := fun _ : Fin (t+1) => S) i.val h.1 a⟩

lemma pool_miss (h : Record S V C t) (i : Free h) (e : Event V C) (v z : V)
    (u : S) (hz : z = j u) (hu : u ∈ A.pool d j h v)
    (hm : u ∉ A.pool d j (snoc h i e) v) (hne : j i.val ≠ z) :
    ¬ ((A.endFrame d j h).next (j i.val) d e).live z := by
  subst z
  intro hl
  apply hm
  refine mem_filter.mpr ⟨(mem_filter.mp hu).1,?_,by rw [endFrame_snoc]; exact hl⟩
  rintro ⟨a,ha⟩
  change Fin.snoc (α := fun _ : Fin (t+1) => S) h.1 i.val a = u at ha
  induction a using Fin.lastCases
  · exact hne (congrArg j ((Fin.snoc_last (α := fun _ : Fin (t+1) => S)
      i.val h.1).symm.trans ha))
  · rename_i a
    exact (mem_filter.mp hu).2.1 ⟨a,(Fin.snoc_castSucc (α := fun _ : Fin (t+1) => S)
      i.val h.1 a).symm.trans ha⟩

lemma pool_card (h : Record S V C t) (v : V) (hv : (A.endFrame d j h).live v) :
    (univ.filter (fun i : Free h => (A.endFrame d j h).live (j i.val) ∧
      (A.endFrame d j h).graph.Adj (j i.val) v)).card = (A.pool d j h v).card := by
  refine card_bij (fun i _ => i.val) ?_ (fun _ _ _ _ he => Subtype.ext he) ?_
  · intro i hi
    obtain ⟨hl,ha⟩ := (mem_filter.mp hi).2
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(A.adj_end d j h hl hv).mp ha,
      A.live_start d (schedule j h) h.2 hl⟩,i.property,hl⟩
  · intro i hi
    obtain ⟨hnear,hn,hl⟩ := mem_filter.mp hi
    exact ⟨⟨i,hn⟩,mem_filter.mpr ⟨mem_univ _,hl,(A.adj_end d j h hl hv).mpr
      (mem_filter.mp hnear).2.1⟩,rfl⟩

omit [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C] in
lemma free_card_real (h : Record S V C t) :
    (Fintype.card (Free h) : ℝ) = Fintype.card S - (t : ℝ) := by
  have ht : t ≤ Fintype.card S := by simpa using Fintype.card_le_of_injective _ h.1.injective
  rw [free_card,Nat.cast_sub ht]

end Endpoint.History.Frame
