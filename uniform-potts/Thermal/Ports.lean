import Potts.Counting.Basic
/-! Splitting exceptional vertices into disjoint pinned incidences.
Unused ports are isolated, so their singleton lists contribute weight one. -/
open Finset Potts
noncomputable section
namespace Thermal.Exceptions

abbrev Copy (V : Type) := V × Option V

variable {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (L : V → Finset ℕ) (β : Sym2 V → ℚ)

def port (i j : V) : Copy V := (i,if i ∈ S then some j else none)

def splitGraph : SimpleGraph (Copy V) where
  Adj u v := G.Adj u.1 v.1 ∧ u = port S u.1 v.1 ∧ v = port S v.1 u.1
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

instance : DecidableRel (splitGraph G S).Adj :=
  inferInstanceAs (DecidableRel fun u v : Copy V =>
    G.Adj u.1 v.1 ∧ u = port S u.1 v.1 ∧ v = port S v.1 u.1)

def splitFactor (e : Sym2 (Copy V)) := β (e.map Prod.fst)

def splitList (d : V → ℕ) (u : Copy V) :=
  if u.1 ∈ S then {d u.1} else if u.2 = none then L u.1 else {0}

def liftEdge : Sym2 V → Sym2 (Copy V) :=
  Sym2.lift ⟨fun i j => s(port S i j,port S j i),fun _ _ => Sym2.eq_swap⟩

omit [Fintype V] in
lemma project_lift (e : Sym2 V) : (liftEdge S e).map Prod.fst = e := by
  induction e using Sym2.ind with
  | h i j => rfl

lemma lift_project {e : Sym2 (Copy V)} (he : e ∈ (splitGraph G S).edgeFinset) :
    liftEdge S (e.map Prod.fst) = e := by
  induction e using Sym2.ind with
  | h u v =>
    have h : (splitGraph G S).Adj u v := by simpa using he
    change s(port S u.1 v.1,port S v.1 u.1) = s(u,v)
    exact congrArg₂ Sym2.mk h.2.1.symm h.2.2.symm

lemma lift_mem {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    liftEdge S e ∈ (splitGraph G S).edgeFinset := by
  induction e using Sym2.ind with
  | h i j =>
    change s(port S i j,port S j i) ∈ (splitGraph G S).edgeFinset
    rw [SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet]
    exact ⟨by simpa [port] using he,rfl,rfl⟩

lemma project_mem {e : Sym2 (Copy V)} (he : e ∈ (splitGraph G S).edgeFinset) :
    e.map Prod.fst ∈ G.edgeFinset := by
  induction e using Sym2.ind with
  | h u v =>
    have h : (splitGraph G S).Adj u v := by simpa using he
    change s(u.1,v.1) ∈ G.edgeFinset
    simpa using h.1

lemma edge_count : (splitGraph G S).edgeFinset.card = G.edgeFinset.card := by
  refine card_bij (fun e _ => e.map Prod.fst) (fun e he => project_mem G S he) ?_ ?_
  · intro a ha b hb h
    exact (lift_project G S ha).symm.trans ((congrArg (liftEdge S) h).trans (lift_project G S hb))
  · exact fun e he => ⟨liftEdge S e,lift_mem G S he,project_lift S e⟩

lemma split_factor_ok (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1) :
    ∀ e ∈ (splitGraph G S).edgeFinset, 0 ≤ splitFactor β e ∧ splitFactor β e ≤ 1 :=
  fun _ he => hβ _ (project_mem G S he)

lemma port_injective (u : Copy V) :
    Set.InjOn Prod.fst (↑((splitGraph G S).neighborFinset u) : Set (Copy V)) := by
  intro v hv w hw h
  have hv' := ((splitGraph G S).mem_neighborFinset u v).mp hv
  have hw' := ((splitGraph G S).mem_neighborFinset u w).mp hw
  exact hv'.2.2.trans ((congrArg (fun i => port S i u.1) h).trans hw'.2.2.symm)

lemma spare_ok (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hs : ∀ i ∉ S, ∑ e ∈ G.incidenceFinset i, (1 - β e) ≤ ((L i).card : ℚ))
    (d : V → ℕ) (u : Copy V) :
    ∑ e ∈ (splitGraph G S).incidenceFinset u, (1 - splitFactor β e) ≤
      ((splitList S L d u).card : ℚ) := by
  rw [Counting.sum_incidenceFinset (fun e => 1 - splitFactor β e)]
  by_cases hi : u.1 ∈ S
  · have ha : ((splitGraph G S).neighborFinset u).card ≤ 1 := by
      apply card_le_one.mpr
      intro v hv w hw
      apply port_injective G S u hv hw
      have hv' := ((splitGraph G S).mem_neighborFinset u v).mp hv
      have hw' := ((splitGraph G S).mem_neighborFinset u w).mp hw
      have h := congrArg Prod.snd (hv'.2.1.symm.trans hw'.2.1)
      simpa [port,hi] using h
    have h : ∀ v ∈ (splitGraph G S).neighborFinset u, (1 - splitFactor β s(u,v)) ≤ 1 := by
      intro v hv
      refine sub_le_self _ (split_factor_ok G S β hβ _ ?_).1
      simpa using hv
    apply (sum_le_sum h).trans
    simpa [splitList,hi] using ha
  · by_cases hj : u.2 = none
    · have hk : ((splitGraph G S).neighborFinset u).image Prod.fst ⊆ G.neighborFinset u.1 := by
        intro j hj
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
        exact (G.mem_neighborFinset _ _).mpr
          (((splitGraph G S).mem_neighborFinset u v).mp hv).1
      have h := hs u.1 hi
      rw [Counting.sum_incidenceFinset (fun e => 1 - β e)] at h
      simp only [splitList,if_neg hi,if_pos hj]
      refine le_trans ?_ h
      have hp (j : V) (hj : j ∈ G.neighborFinset u.1) (_ :
          j ∉ ((splitGraph G S).neighborFinset u).image Prod.fst) : 0 ≤ 1 - β s(u.1,j) :=
        sub_nonneg.mpr (hβ _ (by simpa using hj)).2
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg hk hp)
      rw [sum_image (port_injective G S u)]
      exact le_rfl
    · have hn : (splitGraph G S).neighborFinset u = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro v hv
        have hv' := ((splitGraph G S).mem_neighborFinset u v).mp hv
        exact hj (by simpa [port,hi] using congrArg Prod.snd hv'.2.1)
      simp [hn,splitList,hi,hj]

end Thermal.Exceptions
