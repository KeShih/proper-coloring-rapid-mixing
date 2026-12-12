import Endpoint.DoubleTree

/-! # Active two-color components through a degree-two vertex -/

open Finset

namespace Endpoint.Multi

variable {V C : Type*} [DecidableEq V] [Fintype V] [DecidableEq C]
  {M : Multi V} (v : V) {x y : {i : V // i ≠ v}} (h : x ≠ y)

variable (hn : M.TwoNeighbors v x y) (hxy : ¬ (M.delete v).support.Adj x y)
  {L : V → Finset C} {f : V → C} {g : {i : {i : V // i ≠ v} // i ≠ y} → C} {a b : C}
  (hc : ∀ i : {i : V // i ≠ v}, f i.val = g (merge h i))
  (hv : f v = a ∨ f v = b) (hz : g ⟨x, h⟩ = a ∨ g ⟨x, h⟩ = b)
  (hL : a ∈ L v ∧ b ∈ L v)

local notation "Y" => {i : V // i ≠ v}
local notation "Z" => {i : Y // i ≠ y}
local notation "z" => (Subtype.mk x h : Z)

include hc hv hz in
omit [Fintype V] [DecidableEq C] in
lemma jointMap_pair (i : V) :
    f i = a ∨ f i = b ↔ g (jointMap v h i) = a ∨ g (jointMap v h i) = b := by
  by_cases hi : i = v
  · subst i
    rw [jointMap_v]
    exact iff_of_true hv hz
  rw [jointMap_coe v h ⟨i, hi⟩, hc ⟨i, hi⟩]

include hn hc hv hz hL in
/-- When the entire path uses the selected pair, lifting a vertex set from
the contracted graph preserves both tree status and the eligibility of a flip. -/
theorem active_joined_iff (d : Finset Z) :
    M.Active L f a b (joined v h d) ↔
      ((M.delete v).contract h hxy).Active (contractList h (fun i => L i.val)) g a b d := by
  have hp := jointMap_pair v h hc hv hz
  have hi (u : Z) (hu : u ∈ d) (i : Y) (hm : i ∈ mergeFiber h u) :
      i.val ∈ joined v h d := by
    rw [mem_joined, jointMap_coe, (mem_mergeFiber ..).mp hm]
    exact hu
  rw [Active, Active, tree_joined v h hn hxy]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨hcolors, hclosed⟩
    constructor
    · intro u hu
      have hu' := hcolors u.val.val (by simp [hu])
      have hp' := (hp u.val.val).mp hu'.1
      rw [jointMap_section] at hp'
      exact ⟨hp',
        (mem_contractList ..).mpr (fun i hm => (hcolors _ (hi u hu i hm)).2.1),
        (mem_contractList ..).mpr (fun i hm => (hcolors _ (hi u hu i hm)).2.2)⟩
    · intro u hu w ha hw
      obtain ⟨i, j, rfl, rfl, hij⟩ := jointMap_lift v h hxy u w ha
      exact (mem_joined ..).mp (hclosed i ((mem_joined ..).mpr hu) j hij ((hp j).mpr hw))
  · rintro ⟨hcolors, hclosed⟩
    constructor
    · intro i hi'
      have hu := hcolors _ ((mem_joined ..).mp hi')
      refine ⟨(hp i).mpr hu.1, ?_⟩
      by_cases he : i = v
      · exact he.symm ▸ hL
      let j : Y := ⟨i, he⟩
      have hj : j ∈ mergeFiber h (jointMap v h i) :=
        (mem_mergeFiber ..).mpr (jointMap_coe v h j).symm
      exact ⟨(mem_contractList ..).mp hu.2.1 j hj, (mem_contractList ..).mp hu.2.2 j hj⟩
    · intro i hi' j hij hj
      have hu := (mem_joined ..).mp hi'
      apply (mem_joined ..).mpr
      rcases jointMap_edge v h hn hxy i j hij with he | ha
      · rw [← he]
        exact hu
      · exact hclosed _ hu _ ha ((hp j).mp hj)

lemma image_joined (d : Finset Z) : (joined v h d).image (jointMap v h) = d := by
  ext u
  constructor
  · rintro hu
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
    exact (mem_joined ..).mp hi
  · intro hu
    exact mem_image.mpr ⟨u.val.val, by simp [hu], jointMap_section v h u⟩

include hn hc hv hz in
omit [DecidableEq C] in
theorem joined_image_active {d : Finset V} (hd : M.Active L f a b d) :
    joined v h (d.image (jointMap v h)) = d := by
  ext i
  rw [mem_joined]
  refine ⟨fun hi => ?_, fun hi => mem_image_of_mem _ hi⟩
  obtain ⟨j, hj, he⟩ := mem_image.mp hi
  have hp := jointMap_pair v h hc hv hz
  refine jointMap_fiber v h hn (jointMap v h i) (fun k => k ∈ d) ?_ j i he rfl hj
  intro m n hm hne hmn hmd
  refine hd.2.2 m hmd n hmn ((hp n).mpr ?_)
  rw [hne, ← hm]
  exact (hp m).mp (hd.2.1 m hmd).1

include hn hc hv hz hL in
/-- The two active component families correspond exactly, with inverse
given by the image of a component under the contraction map. -/
def activeJoinedEquiv :
    {d : Finset Z // ((M.delete v).contract h hxy).Active
      (contractList h (fun i => L i.val)) g a b d} ≃
      {d : Finset V // M.Active L f a b d} where
  toFun d := ⟨joined v h d.val, (active_joined_iff v h hn hxy hc hv hz hL _).mpr d.property⟩
  invFun d := ⟨d.val.image (jointMap v h), (active_joined_iff v h hn hxy hc hv hz hL _).mp
    (by rw [joined_image_active v h hn hc hv hz d.property]; exact d.property)⟩
  left_inv d := Subtype.ext (image_joined v h d.val)
  right_inv d := Subtype.ext (joined_image_active v h hn hc hv hz d.property)

include hc in
omit [DecidableEq C] in
theorem joined_recolor (d : Finset Z) (τ : C → C) (i : Y) :
    (if i.val ∈ joined v h d then τ (f i.val) else f i.val) =
      (if merge h i ∈ d then τ (g (merge h i)) else g (merge h i)) := by
  simp [hc]

end Endpoint.Multi
