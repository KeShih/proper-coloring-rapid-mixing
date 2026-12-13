import Potts.Hardness.Assembly

/-!
# Edges of the physical graph

The edge set of the physical graph is the disjoint union of the gadget edges inside each
copy and the new edges `{port (ℓ,false) σ, port (ℓ,true) σ}` for a logical edge `ℓ` and a
side `σ`; the two maps are injective. Consequently the Potts weight of a physical
configuration factorises into the gadget weights and the interactions across the new
edges (the first step of the tensor contraction, CUT.md, "Physical graph and score").
-/

open Finset
open scoped Classical

namespace Potts.Hardness

noncomputable section

variable {Λ E : Type*} [Fintype Λ] [DecidableEq Λ] [Fintype E] [DecidableEq E]

namespace Gadgets

variable {Δ M : ℕ} (Γ : Gadgets Δ M) {ends : E → Λ × Λ}

omit [Fintype Λ] [DecidableEq E] in
/-- A new edge never joins two vertices of the same gadget copy that are adjacent in the
copy (marked vertices are not adjacent). -/
theorem port_not_gadget_adj (hdeg : ∀ v, ldeg ends v ≤ M) (ℓ : E) (σ : Bool) :
    ¬ ((Γ.port ends (ℓ, false) σ).1 = (Γ.port ends (ℓ, true) σ).1 ∧
      (Γ.gadget (ldeg ends (Γ.port ends (ℓ, false) σ).1)).Adj
        (Γ.port ends (ℓ, false) σ).2 (Γ.port ends (ℓ, true) σ).2) :=
  fun h => (Γ.port_far hdeg (ℓ, false) σ h.1).1 h.2

omit [DecidableEq E] in
/-- The edge set of the physical graph as a disjoint union. -/
theorem edgeFinset_phys (hdeg : ∀ v, ldeg ends v ≤ M) :
    (Γ.phys ends).edgeFinset =
      ((univ.sigma fun v : Λ => (Γ.gadget (ldeg ends v)).edgeFinset).image
          (fun p => Sym2.map (Prod.mk p.1) p.2)) ∪
        (univ.image fun p : E × Bool =>
          s(Γ.port ends (p.1, false) p.2, Γ.port ends (p.1, true) p.2)) := by
  ext e
  constructor
  · intro h
    induction e using Sym2.ind with
    | h p q =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at h
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
      rcases Γ.phys_adj_cases h with ⟨h1, h2⟩ | ⟨⟨ℓ, b⟩, σ, rfl, rfl⟩
      · left
        obtain ⟨v, a⟩ := p
        obtain ⟨w, c⟩ := q
        simp only at h1 h2
        subst h1
        refine ⟨⟨v, s(a, c)⟩, ?_, rfl⟩
        rw [Finset.mem_sigma, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        exact ⟨Finset.mem_univ _, h2⟩
      · right
        refine ⟨(ℓ, σ), Finset.mem_univ _, ?_⟩
        cases b
        · rfl
        · exact Sym2.eq_swap
  · intro h
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at h
    rcases h with ⟨⟨v, e⟩, he, rfl⟩ | ⟨⟨ℓ, σ⟩, -, rfl⟩
    · rw [Finset.mem_sigma] at he
      have he2 := he.2
      induction e using Sym2.ind with
      | h a c =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he2
        rw [SimpleGraph.mem_edgeFinset, Sym2.map_mk, SimpleGraph.mem_edgeSet]
        exact Γ.phys_adj_of_gadget he2
    · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact Γ.phys_adj_of_new hdeg ⟨(ℓ, false), σ, rfl, rfl⟩

omit [DecidableEq E] in
/-- The embedding of the gadget edges of all copies is injective. -/
theorem injOn_gadgetEdges :
    Set.InjOn (fun p : (Σ _ : Λ, Sym2 (Fin Γ.g)) => Sym2.map (Prod.mk p.1) p.2)
      ↑(univ.sigma fun v : Λ => (Γ.gadget (ldeg ends v)).edgeFinset) := by
  rintro ⟨v, e⟩ - ⟨w, f⟩ - h
  simp only at h
  have hvw : v = w := by
    induction e using Sym2.ind with
    | h a c =>
      have hmem : (v, a) ∈ Sym2.map (Prod.mk w) f := by
        rw [← h, Sym2.map_mk]
        exact Sym2.mem_mk_left _ _
      rw [Sym2.mem_map] at hmem
      obtain ⟨_, -, hb⟩ := hmem
      exact (congrArg Prod.fst hb).symm
  subst hvw
  rw [Sym2.map.injective (Prod.mk_right_injective v) h]

omit [Fintype Λ] [DecidableEq E] in
/-- The new edges are pairwise distinct. -/
theorem injOn_newEdges (hdeg : ∀ v, ldeg ends v ≤ M) :
    Set.InjOn (fun p : E × Bool =>
      s(Γ.port ends (p.1, false) p.2, Γ.port ends (p.1, true) p.2)) ↑(univ : Finset (E × Bool)) := by
  rintro ⟨ℓ, σ⟩ - ⟨ℓ', σ'⟩ - h
  simp only [Sym2.eq_iff] at h
  rcases h with ⟨h1, -⟩ | ⟨h1, -⟩
  · have h2 := Γ.port_injective hdeg (a₁ := ((ℓ, false), σ)) (a₂ := ((ℓ', false), σ')) h1
    simp only [Prod.mk.injEq, and_true] at h2
    rw [h2.1, h2.2]
  · have h2 := Γ.port_injective hdeg (a₁ := ((ℓ, false), σ)) (a₂ := ((ℓ', true), σ')) h1
    simp at h2

omit [DecidableEq E] in
/-- The gadget edges and the new edges are disjoint. -/
theorem disjoint_edges (hdeg : ∀ v, ldeg ends v ≤ M) :
    Disjoint ((univ.sigma fun v : Λ => (Γ.gadget (ldeg ends v)).edgeFinset).image
          (fun p => Sym2.map (Prod.mk p.1) p.2))
      (univ.image fun p : E × Bool =>
          s(Γ.port ends (p.1, false) p.2, Γ.port ends (p.1, true) p.2)) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  rw [Finset.mem_image] at hx1 hx2
  obtain ⟨⟨v, e⟩, he, rfl⟩ := hx1
  obtain ⟨⟨ℓ, σ⟩, -, hx⟩ := hx2
  rw [Finset.mem_sigma] at he
  have he2 := he.2
  induction e using Sym2.ind with
  | h a c =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he2
    simp only [Sym2.map_mk, Sym2.eq_iff] at hx
    apply Γ.port_not_gadget_adj hdeg ℓ σ
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
      exact ⟨rfl, he2⟩
    · rw [h1, h2]
      exact ⟨rfl, he2.symm⟩

omit [DecidableEq E] in
/-- Factorisation of the weight of a physical configuration. -/
theorem weight_phys (hdeg : ∀ v, ldeg ends v ≤ M) (B : ℝ) {q : ℕ}
    (X : Λ × Fin Γ.g → Fin q) :
    weight B (Γ.phys ends) X =
      (∏ v, weight B (Γ.gadget (ldeg ends v)) (fun a => X (v, a))) *
        ∏ ℓ, ∏ σ : Bool, K B (X (Γ.port ends (ℓ, false) σ)) (X (Γ.port ends (ℓ, true) σ)) := by
  unfold weight
  rw [Γ.edgeFinset_phys hdeg, Finset.prod_union (Γ.disjoint_edges hdeg),
    Finset.prod_image (Γ.injOn_gadgetEdges), Finset.prod_image (Γ.injOn_newEdges hdeg),
    Finset.prod_sigma, Fintype.prod_prod_type]
  congr 1
  refine Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun e _ => ?_
  induction e using Sym2.ind with
  | h a c => rfl

end Gadgets

end

end Potts.Hardness
