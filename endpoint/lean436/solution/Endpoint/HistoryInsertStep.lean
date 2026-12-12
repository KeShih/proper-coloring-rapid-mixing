import Endpoint.HistoryBranch

/-! # Reversing two adjacent erasures -/

open Finset ColoringFiveQuarters
open scoped Classical

noncomputable section
namespace Endpoint.History.Frame
open Erasure ReportLaw

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  (A : Frame V C) (i j : V) (d : C) (z y : Index V C)

def state : State V C := ⟨A.graph, A.adj, A.palette⟩

def op : Step V C := .erase i (realTests A.graph i z) (weight (A.original i) z)

def virtualOK : Prop :=
  ∀ v, ¬ A.graph.Adj i v → (tests z v).check (A.memo i v) = true

lemma possible_parts (hp : A.possible i z) :
    A.virtualOK i z ∧ weight (A.original i) z ≠ 0 ∧
      (A.state.next d (A.op i z)).space.Nonempty := by
  obtain ⟨σ,hσ,h⟩ := hp
  obtain ⟨hw,hv⟩ := passes_virtual (A.original i) (A.memo i) A.graph A.palette i h
  refine ⟨hv, ?_, Erasure.project i d σ,
    project_mem A.graph A.palette i d (realTests A.graph i z) ?_⟩
  · intro hz
    simp [likelihood,chance,probability,hw,hz] at h
  · refine mem_filter.mpr ⟨hσ,?_⟩
    by_contra hn
    simp [likelihood,chance,probability,hn] at h

lemma enabled (hi : A.live i) : A.state.allowed (A.op i z) :=
  spare (A.original i) (A.memo i) A.graph A.palette i (A.slack i) (A.sub i) (A.legal i hi)

lemma possible_of_child (hi : A.live i) (hv : A.virtualOK i z)
    (hw : weight (A.original i) z ≠ 0)
    (hc : (A.state.next d (A.op i z)).space.Nonempty) : A.possible i z := by
  by_contra hn
  have he : ∀ σ ∈ A.space, A.likelihood i z σ = 0 :=
    fun σ hσ => by_contra fun h => hn ⟨σ,hσ,h⟩
  have hs := A.state.one_step d (A.op i z) (A.enabled i z hi) (fun _ => 1)
  have hc' : ((A.state.next d (A.op i z)).space.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_pos.mpr hc).ne'
  have hz : ∑ σ ∈ A.state.space, A.state.chance (A.op i z) σ = 0 := by
    apply sum_eq_zero
    intro σ hσ
    have ht := he σ hσ
    unfold likelihood chance gated at ht
    unfold virtualOK at hv
    rw [if_pos hv] at ht
    exact ht
  simp only [mul_one,sum_const,nsmul_eq_mul,hz] at hs
  exact mul_ne_zero hw hc' hs.symm

omit [Fintype C] in
lemma lift_nonempty (B : State V C) (e : Step V C) (he : B.allowed e)
    (hw : e.weight ≠ 0) (hc : (B.next d e).space.Nonempty) : B.space.Nonempty := by
  by_contra hn
  have hs := B.one_step d e he (fun _ => 1)
  have hc' : ((B.next d e).space.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr hc).ne'
  simp [not_nonempty_iff_eq_empty.mp hn, hw, hc'] at hs

lemma op_after (h : i ≠ j) (hp : A.possible j y) :
    (A.erase j d y hp).op i z = (A.op i z).after j := by
  unfold op
  apply congrArg (fun a => Step.erase i a (weight (A.original i) z))
  funext v c
  change realTests (isolate A.graph j) i z v c = ignoreSlot j (realTests A.graph i z) v c
  by_cases hv : v = j <;> simp [realTests,isolate_adj,h,ignoreSlot,hv]

theorem two_steps (h : i ≠ j) (hy : A.possible j y) :
    (A.erase j d y hy).state.next d ((A.erase j d y hy).op i z) =
      (A.state.next d (A.op i z)).next d ((A.op j y).after i) := by
  rw [op_after _ _ _ _ _ _ h]
  exact (A.state.swap i d (realTests A.graph i z) (weight (A.original i) z) (A.op j y)).symm

lemma virtual_before (hy : A.possible j y)
    (hz : (A.erase j d y hy).virtualOK i z) : A.virtualOK i z := by
  intro v hv
  have ht := hz v (show ¬(isolate A.graph j).Adj i v from fun e => hv e.1)
  by_cases hji : A.graph.Adj j i
  · have hvj : v ≠ j := fun he => hv (he ▸ hji.symm)
    simpa [erase,hji,hvj] using ht
  · simpa [erase,hji] using ht

lemma virtual_after (h : i ≠ j) (hy : A.possible j y)
    (hi : (A.erase j d y hy).live i) (hz : (A.erase j d y hy).virtualOK i z)
    (hp : A.possible i z) (hm : unpinnedPair z j) : (A.erase i d z hp).virtualOK j y := by
  intro v hv
  have hvy := (A.possible_parts j d y hy).1
  change ¬(isolate A.graph i).Adj j v at hv
  by_cases hij : A.graph.Adj i j
  · by_cases hvi : v = i
    · subst v
      have h1 := hz j (show ¬(isolate A.graph j).Adj i j from fun e => e.2.2 rfl)
      have h2 : (tests z j).check (tests y i).virtualSlot = true := by
        simpa [erase,hij.symm] using h1
      obtain ⟨σ,_,hσ⟩ := hy
      have h3 := movable_survivor (A.original j) (A.memo j) A.graph A.palette j hσ
        hij.symm (hi.2.2 hij.symm)
      simpa [erase,hij] using (Test.exchange (pair_movable hm) h3).mp h2
    · have hv' : ¬ A.graph.Adj j v := fun e => hv ⟨e,h.symm,hvi⟩
      simpa [erase,hij,hvi] using hvy v hv'
  · have hv' : ¬ A.graph.Adj j v :=
      fun e => hv ⟨e,h.symm,fun he => hij (he ▸ e.symm)⟩
    simpa [erase,hij] using hvy v hv'

theorem reverse_possible (h : i ≠ j) (hj : A.live j) (hy : A.possible j y)
    (hi : (A.erase j d y hy).live i) (hz : (A.erase j d y hy).possible i z)
    (hm : unpinnedPair z j) :
    ∃ hp : A.possible i z, (A.erase i d z hp).live j ∧ (A.erase i d z hp).possible j y := by
  obtain ⟨hv,hw,hc⟩ := (A.erase j d y hy).possible_parts i d z hz
  rw [two_steps _ _ _ _ _ _ h hy] at hc
  have hcross : A.state.crosses i (realTests A.graph i z) (A.op j y) :=
    pair_crosses A.graph A.palette i h.symm hm _ _
  have ha := A.state.allowed_after i d (realTests A.graph i z) (weight (A.original i) z)
    (A.op j y) (A.enabled j y hj) hcross
  have hw' := (A.possible_parts j d y hy).2.1
  have hp := A.possible_of_child i d z hi.1 (A.virtual_before i j d z y hy hv) hw
    (lift_nonempty d _ _ ha hw' hc)
  have hl : (A.erase i d z hp).live j := by
    refine ⟨hj,h.symm,fun _ hn => ?_⟩
    obtain ⟨c,he⟩ := hn
    have he' := pair_movable hm
    rw [he] at he'
    contradiction
  refine ⟨hp,hl,(A.erase i d z hp).possible_of_child j d y hl
    (A.virtual_after i j d z y h hy hi hv hp hm) hw' ?_⟩
  rw [op_after _ _ _ _ _ _ h.symm hp]
  exact hc

end Endpoint.History.Frame
