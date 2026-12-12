import Endpoint.ReportLaw

/-! # Sequential erasures with real and virtual slots

The original slots stay fixed as the current graph shrinks. True pins
retain their labels and edges, but are skipped on their scheduled turns.
-/

open Finset ColoringFiveQuarters
open scoped Classical

noncomputable section

namespace Endpoint.History

open Erasure ReportLaw

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

abbrev Event (V C : Type*) := Option (Index V C)

structure Frame (V C : Type*) [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C] where
  original : V → Finset V
  graph : SimpleGraph V
  adj : DecidableRel graph.Adj
  palette : V → Finset C
  live : V → Prop
  memo : V → V → Option C
  slack : ∀ i, (original i).card < Fintype.card C
  sub : letI := adj
        ∀ i, graph.neighborFinset i ⊆ original i
  legal : letI := adj
          ∀ i, live i → palette i =
            Reports.legal (original i \ graph.neighborFinset i) (memo i)

namespace Frame

attribute [instance] adj

def initial (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : ∀ i, G.degree i < Fintype.card C) : Frame V C where
  original i := G.neighborFinset i
  graph := G
  adj := inferInstance
  palette := fun _ => univ
  live := fun _ => True
  memo := fun _ _ => none
  slack i := by simpa using h i
  sub _ := Subset.rfl
  legal _ _ := by simp [Reports.legal, Reports.holders]

variable (A : Frame V C) (i : V) (d : C)

def space := Ω A.graph A.palette

def likelihood (y : Index V C) :=
  chance (A.original i) (A.memo i) A.graph A.palette i y

def possible (y : Index V C) : Prop :=
  ∃ σ ∈ A.space, A.likelihood i y σ ≠ 0

def erase (y : Index V C) (hy : A.possible i y) : Frame V C where
  original := A.original
  graph := isolate A.graph i
  adj := inferInstance
  palette := lists A.palette i d (realTests A.graph i y)
  live j := A.live j ∧ j ≠ i ∧ (A.graph.Adj i j → ¬ pins y j)
  memo j := if A.graph.Adj i j then
    Function.update (A.memo j) i (tests y j).virtualSlot else A.memo j
  slack := A.slack
  sub j := by
    intro k hk
    apply A.sub j
    rw [SimpleGraph.mem_neighborFinset] at hk ⊢
    exact hk.1
  legal j hj := by
    obtain ⟨hl,hji,hpin⟩ := hj
    by_cases h : A.graph.Adj i j
    · obtain ⟨σ,_,hσ⟩ := hy
      rw [if_pos h]
      exact survivor_palette (A.original i) (A.memo i) A.graph A.palette i d hσ h
        (hpin h) _ _ (A.sub j) (A.legal j hl)
    · have he : (isolate A.graph i).neighborFinset j = A.graph.neighborFinset j := by
        ext v
        simp only [SimpleGraph.mem_neighborFinset,isolate_adj]
        exact ⟨fun a => a.1, fun a => ⟨a,hji,fun he => h (he ▸ a.symm)⟩⟩
      rw [if_neg h, he, lists_eq _ _ _ _ hji (fun c _ => by simp [realTests,h])]
      exact A.legal j hl

/-- Zero-probability choices are padded by keeping the current state. -/
def next : Event V C → Frame V C
  | none => A
  | some y => if h : A.live i ∧ A.possible i y then A.erase i d y h.2 else A

def outcome : Event V C → (V → C) → V → C
  | none => id
  | some _ => project i d

def prob : Event V C → (V → C) → ℝ
  | none => fun _ => if A.live i then 0 else 1
  | some y => fun σ => if A.live i then A.likelihood i y σ else 0

def factor : Event V C → ℝ
  | none => if A.live i then 0 else 1
  | some y => if A.live i ∧ A.possible i y then weight (A.original i) y else 0

lemma prob_nonneg (e : Event V C) (σ : V → C) : 0 ≤ A.prob i e σ := by
  cases e <;> rw [prob] <;> split <;> try norm_num
  exact chance_nonneg _ _ _ _ _ _ _

lemma prob_sum {σ : V → C} (hσ : σ ∈ A.space) : ∑ e, A.prob i e σ = 1 := by
  rw [Fintype.sum_option]
  by_cases hi : A.live i
  · simp only [prob, if_pos hi, zero_add, likelihood]
    exact chance_sum _ _ _ _ _ (A.slack i).le (A.sub i) (A.legal i hi) hσ
  · simp [prob,hi]

lemma forward (e : Event V C) {σ : V → C} (hσ : σ ∈ A.space)
    (h : A.prob i e σ ≠ 0) : outcome i d e σ ∈ (A.next i d e).space := by
  cases e with
  | none => exact hσ
  | some y =>
    have hi : A.live i := by by_contra hn; simp [prob, hn] at h
    simp only [prob,if_pos hi] at h
    have hp : A.possible i y := ⟨σ,hσ,h⟩
    rw [next, dif_pos (And.intro hi hp)]
    apply project_mem A.graph A.palette i d (realTests A.graph i y)
    refine mem_filter.mpr ⟨hσ,?_⟩
    by_contra hn
    simp [likelihood,chance,probability,hn] at h

theorem push (e : Event V C) (f : (V → C) → ℝ) :
    ∑ σ ∈ A.space, A.prob i e σ * f (outcome i d e σ) =
      A.factor i e * ∑ τ ∈ (A.next i d e).space, f τ := by
  cases e with
  | none => simp [prob, factor, outcome, next, mul_sum]
  | some y =>
    by_cases h : A.live i ∧ A.possible i y
    · obtain ⟨σ,_,hσ⟩ := h.2
      have hw := (passes_virtual (A.original i) (A.memo i) A.graph A.palette i hσ).1
      have hsp := spare _ _ _ _ _ (A.slack i) (A.sub i) (A.legal i h.1)
      simp only [prob, if_pos h.1, likelihood, chance, outcome, factor, if_pos h,
        next, dif_pos h, ← hw]
      exact disintegrate A.graph A.palette i d _ hsp _ f
    · rw [factor, if_neg h, zero_mul]
      apply sum_eq_zero
      intro σ hσ
      by_cases hi : A.live i
      · have hz : A.likelihood i y σ = 0 := by
          by_contra hn
          exact h ⟨hi,σ,hσ,hn⟩
        simp [prob,hi,hz]
      · simp [prob,hi]

end Frame
end Endpoint.History
