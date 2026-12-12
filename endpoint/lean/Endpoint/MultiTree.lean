import Endpoint.Cubes
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! # Two-color tree components in a loopless multigraph -/

open Finset ColoringFiveQuarters

namespace Endpoint

/-- Multiplicities retain the parallel edges created by contraction. -/
structure Multi (V : Type*) where
  mult : V → V → ℕ
  symm : ∀ i j, mult i j = mult j i
  loopless : ∀ i, mult i i = 0

namespace Multi

variable {V C : Type*} (M : Multi V)

/-- The graph determining properness and connected components. -/
def support : SimpleGraph V where
  Adj i j := 0 < M.mult i j
  symm := ⟨fun i j h => by rw [M.symm j i]; exact h⟩
  loopless := ⟨fun i => by simp [M.loopless]⟩

instance : DecidableRel M.support.Adj := fun i j => inferInstanceAs (Decidable (0 < M.mult i j))

@[simp] lemma support_adj (i j : V) : M.support.Adj i j ↔ 0 < M.mult i j := Iff.rfl

def deg (d : Finset V) (i : V) : ℕ := ∑ j ∈ d, M.mult i j

def degree [Fintype V] (i : V) : ℕ := M.deg univ i

noncomputable def spare [Fintype V] (L : V → Finset C) (i : V) : ℝ :=
  ((L i).card : ℝ) - M.degree i

/-- The internal edge count with each undirected edge counted in both directions. -/
def twiceEdges (d : Finset V) : ℕ := ∑ i ∈ d, M.deg d i

def Tree (d : Finset V) : Prop :=
  (M.support.induce (↑d : Set V)).Connected ∧ M.twiceEdges d + 2 = 2 * d.card

/-- A whole two-color component, flippable in both directions, with no cycles. -/
def Active (L : V → Finset C) (x : V → C) (a b : C) (d : Finset V) : Prop :=
  M.Tree d ∧
  (∀ i ∈ d, (x i = a ∨ x i = b) ∧ a ∈ L i ∧ b ∈ L i) ∧
  ∀ i ∈ d, ∀ j, M.support.Adj i j → (x j = a ∨ x j = b) → j ∈ d

def ofSimple (G : SimpleGraph V) [DecidableRel G.Adj] : Multi V where
  mult i j := if G.Adj i j then 1 else 0
  symm i j := by simp only [G.adj_comm i j]
  loopless i := by simp

@[simp] lemma support_ofSimple (G : SimpleGraph V) [DecidableRel G.Adj] :
    (ofSimple G).support = G := by
  ext i j
  by_cases h : G.Adj i j <;> simp [support,ofSimple,h]

@[simp] lemma deg_ofSimple (G : SimpleGraph V) [DecidableRel G.Adj] (d : Finset V) (i : V) :
    (ofSimple G).deg d i = Pinning.liveDeg G d i := by
  simp only [deg,ofSimple,Pinning.liveDeg,← sum_filter,sum_const,smul_eq_mul,mul_one]

@[simp] lemma degree_ofSimple [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    (ofSimple G).degree i = G.degree i := by
  rw [degree,deg_ofSimple,Pinning.liveDeg]
  have h : univ.filter (G.Adj i) = G.neighborFinset i := by ext; simp
  rw [h,SimpleGraph.card_neighborFinset_eq_degree]

private lemma simple_edge_sum (G : SimpleGraph V) [DecidableRel G.Adj] (d : Finset V) :
    (ofSimple G).twiceEdges d = 2 * Nat.card (G.induce (↑d : Set V)).edgeSet := by
  let H := G.induce (↑d : Set V)
  have hd (i : ↥d) : H.degree i = (ofSimple G).deg d i := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree,deg_ofSimple]
    refine card_bij (fun j _ => j.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
    · intro j hj
      exact mem_filter.mpr ⟨j.property,(H.mem_neighborFinset ..).mp hj⟩
    · intro j hj
      obtain ⟨hj,hij⟩ := mem_filter.mp hj
      exact ⟨⟨j,hj⟩,(H.mem_neighborFinset ..).mpr hij,rfl⟩
  change _ = 2 * Nat.card H.edgeSet
  rw [Nat.card_eq_fintype_card,SimpleGraph.card_edgeSet,← H.sum_degrees_eq_twice_card_edges]
  simp_rw [hd]
  exact (sum_coe_sort d ((ofSimple G).deg d)).symm

/-- Internal multiplicity beyond one copy of each support edge, in both directions. -/
def excess (d : Finset V) : ℕ := ∑ i ∈ d, ∑ j ∈ d, (M.mult i j - 1)

lemma twiceEdges_eq (d : Finset V) :
    M.twiceEdges d = 2 * Nat.card (M.support.induce (↑d : Set V)).edgeSet + M.excess d := by
  rw [← simple_edge_sum,twiceEdges,twiceEdges,excess,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [deg,deg,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [ofSimple,support_adj]
  split <;> omega

lemma excess_zero_iff (d : Finset V) :
    M.excess d = 0 ↔ ∀ i ∈ d, ∀ j ∈ d, M.mult i j ≤ 1 := by
  simp only [excess,sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _),
    Nat.sub_eq_zero_iff_le]

/-- A connected component is a multigraph tree precisely when its support is
a tree and no internal edge has multiplicity two or more. -/
theorem tree_iff (d : Finset V) :
    M.Tree d ↔ (M.support.induce (↑d : Set V)).IsTree ∧
      ∀ i ∈ d, ∀ j ∈ d, M.mult i j ≤ 1 := by
  rw [Tree,twiceEdges_eq,← excess_zero_iff,SimpleGraph.isTree_iff_connected_and_card]
  have hc : Nat.card (↑d : Set V) = d.card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_coe d
  rw [hc]
  constructor
  · rintro ⟨h,hc'⟩
    have hn := h.card_vert_le_card_edgeSet_add_one
    rw [hc] at hn
    exact ⟨⟨h,by omega⟩,by omega⟩
  · rintro ⟨⟨h,he⟩,hz⟩
    exact ⟨h,by omega⟩

theorem active_iff [Fintype V] (L : V → Finset C) (x : V → C) (a b : C) (d : Finset V) :
    M.Active L x a b d ↔ Pinning.Cube.Active M.support L univ x a b d ∧
      ∀ i ∈ d, ∀ j ∈ d, M.mult i j ≤ 1 := by
  unfold Active Pinning.Cube.Active
  rw [tree_iff]
  exact ⟨fun h => ⟨⟨subset_univ _,h.1.1,h.2⟩,h.1.2⟩,
    fun h => ⟨⟨h.1.2.1,h.2⟩,h.1.2.2⟩⟩

theorem active_iff_of_simple_on [Fintype V] (L : V → Finset C)
    (x : V → C) (a b : C) {d : Finset V}
    (hd : ∀ i ∈ d, ∀ j ∈ d, M.mult i j ≤ 1) :
    M.Active L x a b d ↔ Pinning.Cube.Active M.support L univ x a b d := by
  rw [active_iff, and_iff_left hd]

@[simp] theorem active_ofSimple [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : V → Finset C) (x : V → C) (a b : C) (d : Finset V) :
    (ofSimple G).Active L x a b d ↔ Pinning.Cube.Active G L univ x a b d := by
  have hd : ∀ i ∈ d, ∀ j ∈ d, (ofSimple G).mult i j ≤ 1 := by
    intro i _ j _
    unfold ofSimple
    dsimp only
    split <;> simp
  rw [active_iff_of_simple_on _ _ _ _ _ hd,support_ofSimple]

theorem not_tree_of_parallel {d : Finset V} {i j : V} (hi : i ∈ d) (hj : j ∈ d)
    (h : 2 ≤ M.mult i j) : ¬ M.Tree d := by
  intro ht
  have := ((M.tree_iff d).mp ht).2 i hi j hj
  omega

/-- If the other end of a double edge uses either active color, the entire
component at the first end is frozen. -/
theorem frozen_of_parallel {L : V → Finset C} {x : V → C} {a b : C}
    {d : Finset V} {i j : V} (hi : i ∈ d) (hj : x j = a ∨ x j = b)
    (h : 2 ≤ M.mult i j) : ¬ M.Active L x a b d := by
  intro ha
  have hjd := ha.2.2 _ hi j (show 0 < M.mult i j by omega) hj
  exact M.not_tree_of_parallel hi hjd h ha.1

section Edge

variable [DecidableEq V] {i j : V}

/-- Insert one undirected copy. The support may already contain this edge. -/
def addEdge (hij : i ≠ j) : Multi V where
  mult u v := M.mult u v + if (u = i ∧ v = j) ∨ (u = j ∧ v = i) then 1 else 0
  symm u v := by rw [M.symm u v]; congr 1; apply if_congr <;> grind
  loopless u := by simp only [M.loopless,zero_add]; split <;> grind

@[simp] lemma addEdge_mult (hij : i ≠ j) :
    (M.addEdge hij).mult i j = M.mult i j + 1 := by simp [addEdge]

lemma support_add_parallel (ha : M.support.Adj i j) :
    (M.addEdge (M.support.ne_of_adj ha)).support = M.support := by
  ext u v
  rw [support_adj,support_adj]
  unfold addEdge
  dsimp only
  split
  · rename_i h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact iff_of_true (by omega) ha
    · exact iff_of_true (by omega) ha.symm
  · rfl

theorem frozen_add_parallel {L : V → Finset C} {x : V → C} {a b : C}
    {d : Finset V} (ha : M.support.Adj i j) (hi : i ∈ d) (hj : x j = a ∨ x j = b) :
    ¬ (M.addEdge (M.support.ne_of_adj ha)).Active L x a b d := by
  refine frozen_of_parallel _ hi hj ?_
  rw [addEdge_mult]
  exact Nat.succ_le_succ ha

/-- Duplicating an existing edge erases exactly the active components
containing both ends. All remaining components have the same orientations. -/
theorem active_add_parallel [Fintype V] (ha : M.support.Adj i j)
    (L : V → Finset C) (x : V → C) (a b : C) (d : Finset V) :
    (M.addEdge (M.support.ne_of_adj ha)).Active L x a b d ↔
      M.Active L x a b d ∧ ¬(i ∈ d ∧ j ∈ d) := by
  rw [active_iff, M.support_add_parallel ha, active_iff]
  constructor
  · rintro ⟨h,h'⟩
    refine ⟨⟨h,fun u hu v hv => ?_⟩,?_⟩
    · exact (Nat.le_add_right _ _).trans (h' u hu v hv)
    · rintro ⟨hi,hj⟩
      have hh := h' i hi j hj
      rw [addEdge_mult] at hh
      have hp : 0 < M.mult i j := ha
      omega
  · rintro ⟨⟨h,h'⟩,hn⟩
    refine ⟨h,fun u hu v hv => ?_⟩
    have hno : ¬ ((u = i ∧ v = j) ∨ (u = j ∧ v = i)) := by grind
    simpa [addEdge,hno] using h' u hu v hv

lemma degree_addEdge [Fintype V] (hij : i ≠ j) (v : V) :
    (M.addEdge hij).degree v = M.degree v + if v = i ∨ v = j then 1 else 0 := by
  simp only [degree,deg,addEdge,sum_add_distrib]
  by_cases hi : v = i
  · subst v
    simp [hij]
  by_cases hj : v = j
  · subst v
    simp [hi]
  simp [hi,hj]

lemma spare_addEdge [Fintype V] (hij : i ≠ j) (L : V → Finset C) (v : V) :
    (M.addEdge hij).spare L v = M.spare L v - if v = i ∨ v = j then 1 else 0 := by
  simp [spare,degree_addEdge,sub_add_eq_sub_sub]

end Edge

end Multi
end Endpoint
