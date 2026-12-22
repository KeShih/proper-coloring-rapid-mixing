import Endpoint.DoublePassiveMix
import Endpoint.Leaf

/-! # The case of a single neighbor in the selected color pair -/

open Finset

namespace Endpoint.Multi

variable {V : Type*} [DecidableEq V] {M : Multi V} {v : V} {x : {i : V // i ≠ v}}
  {L : V → Finset ℕ} {s : V → ℕ} {u : {i : V // i ≠ v} → ℕ} {p : Finset ℕ}

local notation "Y" => {i : V // i ≠ v}

/-- The center is attached to exactly one neighbor inside the pair. -/
structure LeafMatch (M : Multi V) (v : V) (x : {i : V // i ≠ v}) (p : Finset ℕ)
    (s : V → ℕ) (u : {i : V // i ≠ v} → ℕ) : Prop where
  color : ∀ i : {i : V // i ≠ v}, s i.val = u i
  center : s v ∈ p
  unique : ∀ i, M.support.Adj v i ∧ s i ∈ p ↔ i = x.val
  single : M.mult v x.val = 1

theorem TwoNeighbors.leafMatch {y : Y} (hn : M.TwoNeighbors v x y)
    (hc : ∀ i : Y, s i.val = u i) (hv : s v ∈ p) (hx : s x.val ∈ p) (hy : s y.val ∉ p) :
    LeafMatch M v x p s u := by
  refine ⟨hc, hv, fun i => ?_, by rw [hn.mult, if_pos (.inl rfl)]⟩
  rw [hn.adj]
  exact ⟨fun h => h.1.resolve_right (fun hi => hy (hi ▸ h.2)), fun hi => ⟨.inl hi, hi.symm ▸ hx⟩⟩

theorem TwoNeighbors.symm {y : Y} (hn : M.TwoNeighbors v x y) : M.TwoNeighbors v y x :=
  ⟨hn.ne.symm, fun i => by simp only [hn.mult, or_comm]⟩

/-- Restore the zero-mass vertex only in the component of its neighbor. -/
def leafSet (v : V) (x : {i : V // i ≠ v}) (d : Finset {i : V // i ≠ v}) : Finset V :=
  if x ∈ d then insert v (includeSet v d) else includeSet v d

@[simp] lemma mem_leafSet (d : Finset Y) (i : Y) :
    i.val ∈ leafSet v x d ↔ i ∈ d := by
  rw [leafSet]
  split <;> simp [i.property]

@[simp] lemma center_leafSet (d : Finset Y) :
    v ∈ leafSet v x d ↔ x ∈ d := by
  rw [leafSet]
  split <;> simp_all

lemma leafSet_injective (x : Y) : Function.Injective (leafSet v x) := by
  intro d e he
  ext i
  simpa using (show i.val ∈ leafSet v x d ↔ i.val ∈ leafSet v x e by rw [he])

lemma mass_leafSet (x : Y) (d : Finset Y) {w : V → ℝ} (hv : w v = 0) :
    ∑ i ∈ leafSet v x d, w i = ∑ j ∈ d, w j.val := by
  rw [leafSet]
  split
  · rw [sum_insert (notMem_includeSet _ _), hv, zero_add, sum_includeSet]
  · rw [sum_includeSet]

lemma LeafMatch.tree (hr : LeafMatch M v x p s u) {d : Finset Y}
    (hc : ∀ i ∈ d, u i ∈ p) : M.Tree (leafSet v x d) ↔ (M.delete v).Tree d := by
  rw [tree_delete, leafSet]
  split
  case isFalse => exact Iff.rfl
  rename_i hx
  have hu : ∀ i ∈ insert v (includeSet v d), M.support.Adj v i → i = x.val := by
    intro i hi ha
    obtain ⟨j, hj, rfl⟩ := mem_map.mp ((mem_insert.mp hi).resolve_left ha.ne.symm)
    exact (hr.unique j.val).mp ⟨ha, by rw [hr.color]; exact hc j hj⟩
  have hone : ∃! i : ↥(insert v (includeSet v d)), M.support.Adj v i.val := by
    refine ⟨⟨x.val, mem_insert_of_mem ((mem_includeSet ..).mpr hx)⟩,
      ((hr.unique _).mpr rfl).1, fun j hj => Subtype.ext (hu _ j.property hj)⟩
  have he := Palette.Leaf.tree_erase (G := M.support) (mem_insert_self v (includeSet v d)) hone
  rw [erase_insert (notMem_includeSet _ _)] at he
  rw [tree_iff, tree_iff, he]
  have hsmall (i : V) (hi : i ∈ insert v (includeSet v d)) : M.mult v i ≤ 1 := by
    by_cases ha : M.support.Adj v i
    · rw [hu i hi ha, hr.single]
    · exact (Nat.eq_zero_of_not_pos ha).le.trans (Nat.zero_le _)
  refine and_congr_right fun _ => ⟨fun h i hi j hj => h i (mem_insert_of_mem hi)
    j (mem_insert_of_mem hj), ?_⟩
  intro h i hi j hj
  rcases mem_insert.mp hi with rfl | hi
  · exact hsmall j hj
  rcases mem_insert.mp hj with rfl | hj
  · rw [M.symm]
    exact hsmall i (mem_insert_of_mem hi)
  · exact h i hi j hj

variable {a b : ℕ}

theorem LeafMatch.active_iff (hr : LeafMatch M v x {a,b} s u) (hl : ({a,b} : Finset ℕ) ⊆ L v)
    (d : Finset Y) : M.Active L s a b (leafSet v x d) ↔
      (M.delete v).Active (fun i => L i.val) u a b d := by
  constructor
  · intro hd
    have hc (i : Y) (hi : i ∈ d) : (u i = a ∨ u i = b) ∧ a ∈ L i.val ∧ b ∈ L i.val := by
      rw [← hr.color]
      exact hd.2.1 i.val ((mem_leafSet d i).mpr hi)
    refine ⟨(hr.tree (fun i hi => by simpa using (hc i hi).1)).mp hd.1, hc, ?_⟩
    intro i hi j hij hj
    exact (mem_leafSet d j).mp (hd.2.2 i.val ((mem_leafSet d i).mpr hi) _ hij
      (by rw [hr.color]; exact hj))
  · intro hd
    have hc : ∀ i ∈ d, u i ∈ ({a,b} : Finset ℕ) :=
      fun i hi => by simpa using (hd.2.1 i hi).1
    refine ⟨(hr.tree hc).mpr hd.1, ?_, ?_⟩
    · intro i hi
      by_cases h : i = v
      · subst i
        exact ⟨by simpa using hr.center, hl (by simp), hl (by simp)⟩
      let j : Y := ⟨i, h⟩
      change (s j.val = a ∨ s j.val = b) ∧ _
      rw [hr.color]
      exact hd.2.1 j ((mem_leafSet d j).mp hi)
    · intro i hi j hij hj
      by_cases h : i = v
      · subst i
        rw [(hr.unique j).mp ⟨hij, by simpa using hj⟩]
        exact (mem_leafSet ..).mpr ((center_leafSet d).mp hi)
      let k : Y := ⟨i,h⟩
      have hk := (mem_leafSet (x := x) d k).mp hi
      by_cases hjv : j = v
      · subst j
        have he : k = x := Subtype.ext ((hr.unique k.val).mp
          ⟨hij.symm, by rw [hr.color]; exact hc k hk⟩)
        exact (center_leafSet d).mpr (he ▸ hk)
      let l : Y := ⟨j,hjv⟩
      exact (mem_leafSet d l).mpr (hd.2.2 k hk l hij (by rw [← hr.color]; exact hj))

theorem LeafMatch.active_range (hr : LeafMatch M v x {a,b} s u)
    {d : Finset V} (hd : M.Active L s a b d) : ∃ e, leafSet v x e = d := by
  obtain ⟨e, he⟩ := includeSet_range (notMem_erase v d)
  have h := ((hr.unique _).mpr rfl)
  have hx : x ∈ e ↔ x.val ∈ d := by
    rw [← mem_includeSet v e x, he]
    simp [x.property]
  refine ⟨e, ?_⟩
  rw [leafSet, he]
  split
  · rename_i hm
    exact insert_erase (hd.2.2 _ (hx.mp hm) _ h.1.symm (by simpa using hr.center))
  · rename_i hm
    exact erase_eq_of_notMem fun hv => hm (hx.mpr (hd.2.2 _ hv _ h.1 (by simpa using h.2)))

end Endpoint.Multi
