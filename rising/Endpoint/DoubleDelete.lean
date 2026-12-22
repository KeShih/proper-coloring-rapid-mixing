import Endpoint.Contract

/-! # Vertex deletion in a loopless multigraph -/

open Finset ColoringFiveQuarters

namespace Endpoint.Multi

variable {V C : Type*} (M : Multi V) (v : V)

/-- Restrict the multigraph to all vertices except the deleted vertex. -/
def delete : Multi {i : V // i ≠ v} where
  mult i j := M.mult i.val j.val
  symm i j := M.symm i.val j.val
  loopless i := M.loopless i.val

@[simp] lemma delete_mult (i j : {i : V // i ≠ v}) :
    (M.delete v).mult i j = M.mult i.val j.val := rfl

@[simp] lemma delete_adj (i j : {i : V // i ≠ v}) :
    (M.delete v).support.Adj i j ↔ M.support.Adj i.val j.val := Iff.rfl

/-- View a set of surviving vertices in the original vertex type. -/
def includeSet (d : Finset {i : V // i ≠ v}) : Finset V :=
  d.map ⟨Subtype.val, Subtype.val_injective⟩

@[simp] lemma mem_includeSet (d : Finset {i : V // i ≠ v}) (i : {i : V // i ≠ v}) :
    i.val ∈ includeSet v d ↔ i ∈ d := by
  simp [includeSet]

@[simp] lemma notMem_includeSet (d : Finset {i : V // i ≠ v}) :
    v ∉ includeSet v d := by
  intro h
  obtain ⟨i, _, hi⟩ := mem_map.mp h
  exact i.property hi

@[simp] lemma card_includeSet (d : Finset {i : V // i ≠ v}) :
    (includeSet v d).card = d.card := card_map _

lemma sum_includeSet {A : Type*} [AddCommMonoid A]
    (d : Finset {i : V // i ≠ v}) (f : V → A) :
    ∑ i ∈ includeSet v d, f i = ∑ i ∈ d, f i.val := by
  rw [includeSet, sum_map]
  rfl

lemma deg_delete (d : Finset {i : V // i ≠ v}) (i : {i : V // i ≠ v}) :
    (M.delete v).deg d i = M.deg (includeSet v d) i.val :=
  (sum_includeSet v d (M.mult i.val)).symm

lemma twiceEdges_delete (d : Finset {i : V // i ≠ v}) :
    (M.delete v).twiceEdges d = M.twiceEdges (includeSet v d) := by
  simp only [twiceEdges, deg_delete, sum_includeSet]

theorem tree_delete (d : Finset {i : V // i ≠ v}) :
    (M.delete v).Tree d ↔ M.Tree (includeSet v d) := by
  let φ : ((M.delete v).support.induce (↑d : Set {i : V // i ≠ v})) ≃g
      (M.support.induce (↑(includeSet v d) : Set V)) :=
    { toFun := fun i => ⟨i.val.val, (mem_includeSet v d i.val).mpr i.property⟩
      invFun := fun i =>
        let j : {i : V // i ≠ v} := ⟨i.val, fun h =>
          notMem_includeSet v d ((congrArg (fun a => a ∈ includeSet v d) h).mp i.property)⟩
        ⟨j, (mem_includeSet v d j).mp i.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := by intro i j; rfl }
  rw [Tree, Tree, twiceEdges_delete, card_includeSet, φ.connected_iff]

theorem proper_delete {L : V → Finset C} {f : V → C} (hf : IsProper M.support L f) :
    IsProper (M.delete v).support (fun i => L i.val) (fun i => f i.val) :=
  ⟨fun i => hf.1 i.val, fun i j hij => hf.2 i.val j.val hij⟩

variable [Fintype V] [DecidableEq V]

@[simp] theorem includeSet_univ :
    includeSet v univ = (univ : Finset V).erase v := by
  ext i
  by_cases hi : i = v
  · simp [hi]
  · exact iff_of_true ((mem_includeSet v univ ⟨i, hi⟩).mpr (mem_univ _)) (by simp [hi])

lemma sum_delete {A : Type*} [AddCommMonoid A] (f : V → A) :
    (∑ i : {i : V // i ≠ v}, f i.val) + f v = ∑ i, f i := by
  rw [← sum_includeSet, includeSet_univ, sum_erase_add _ _ (mem_univ _)]

theorem degree_delete (i : {i : V // i ≠ v}) :
    (M.delete v).degree i + M.mult i.val v = M.degree i.val :=
  sum_delete v (M.mult i.val)

theorem spare_delete (L : V → Finset C) (i : {i : V // i ≠ v}) :
    (M.delete v).spare (fun j => L j.val) i = M.spare L i.val + M.mult i.val v := by
  rw [spare, spare, ← degree_delete, Nat.cast_add]
  ring

omit [Fintype V] [DecidableEq V] in
theorem generic_delete {w : V → ℝ}
    (hg : ∀ d e : Finset V, v ∉ d → v ∉ e →
      (∑ i ∈ d, w i) = (∑ i ∈ e, w i) → d = e) :
    Palette.Generic (fun i : {i : V // i ≠ v} => w i.val) := by
  intro d e h
  have he := hg (includeSet v d) (includeSet v e) (notMem_includeSet _ _)
    (notMem_includeSet _ _) (by rw [sum_includeSet, sum_includeSet]; exact h)
  ext i
  rw [← mem_includeSet v d i, he, mem_includeSet]

end Endpoint.Multi
