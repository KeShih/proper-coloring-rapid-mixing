import Endpoint.DoubleClassify
import Endpoint.MultiWalshFrame

/-! # Counting extensions after deleting a multigraph vertex

Evaluation at the deleted vertex identifies a fibre of `offCenter` with
the colours avoiding the surviving neighbours. At an isolated site or
a full-list leaf the number of extensions is exactly the spare.
-/

open Finset ColoringFiveQuarters Endpoint.Forest

namespace Endpoint.Multi

variable {V : Type*} [Fintype V] [DecidableEq V] (M : Multi V)
  (L : V → Finset ℕ) (v : V)

local notation "Y" => {i : V // i ≠ v}
local notation "X" => {x // x ∈ Ω (support M) L}
local notation "U" => {u // u ∈ Ω (support (delete M v)) (L ∘ Subtype.val)}
local notation "π" => (offCenter (M := M) (L := L) v)

def extensionColors (u : U) : Finset ℕ :=
  (L v).filter fun a => ∀ j : Y, M.support.Adj v j.val → a ≠ u.val j

theorem mem_extensionColors (u : U) (a : ℕ) :
    a ∈ M.extensionColors L v u ↔
      a ∈ L v ∧ ∀ j : Y, M.support.Adj v j.val → a ≠ u.val j := mem_filter

theorem offCenter_eq (s t : X) :
    π s = π t ↔ ∀ i, i ≠ v → s.val i = t.val i := by
  rw [Subtype.ext_iff]
  exact ⟨fun e i hi => congrFun e ⟨i, hi⟩, fun e => funext fun i => e i i.property⟩

theorem fiber_project_eq (s : X) :
    fiber (M.project L v) (M.project L v s) = fiber π (π s) := by
  ext t
  simp only [fiber, mem_filter, M.project_eq, M.offCenter_eq]

private def putBack (u : U) (a : ℕ) (i : V) : ℕ :=
  if hi : i = v then a else u.val ⟨i, hi⟩

private theorem putBack_proper (u : U) (a : ↥(M.extensionColors L v u)) :
    IsProper M.support L (M.putBack L v u a.val) := by
  obtain ⟨ha, hn⟩ := (M.mem_extensionColors L v u a.val).mp a.property
  obtain ⟨hu, he⟩ := (mem_Ω_iff ..).mp u.property
  constructor
  · intro i
    by_cases hi : i = v
    · simpa [hi, putBack] using ha
    · rw [putBack, dif_neg hi]
      exact hu ⟨i, hi⟩
  · intro i j hij
    by_cases hi : i = v
    · subst i
      have hj := (M.support.ne_of_adj hij).symm
      simpa [putBack, hj] using hn ⟨j, hj⟩ hij
    by_cases hj : j = v
    · subst j
      simpa [putBack, hi] using (hn ⟨i, hi⟩ hij.symm).symm
    rw [putBack, dif_neg hi, putBack, dif_neg hj]
    exact he ⟨i, hi⟩ ⟨j, hj⟩ hij

/-- Evaluation at the deleted site and reinsertion are inverse bijections. -/
def offCenterEquiv (u : U) : ↥(fiber π u) ≃ ↥(M.extensionColors L v u) where
  toFun s := ⟨s.val.val v, by
    obtain ⟨hs, he⟩ := (mem_Ω_iff ..).mp s.val.property
    refine mem_filter.mpr ⟨hs v, fun i hi => ?_⟩
    have hu : π s.val = u := (mem_filter.mp s.property).2
    exact fun eq => he _ _ hi (eq.trans (congrArg (fun t : U => t.val i) hu).symm)⟩
  invFun a := ⟨⟨M.putBack L v u a.val, (mem_Ω_iff ..).mpr (M.putBack_proper L v u a)⟩, by
    refine mem_filter.mpr ⟨mem_univ _, Subtype.ext (funext fun i => ?_)⟩
    exact dif_neg i.property⟩
  left_inv s := by
    refine Subtype.ext (Subtype.ext (funext fun i => ?_))
    change M.putBack L v u (s.val.val v) i = s.val.val i
    by_cases hi : i = v
    · simp [putBack, hi]
    · have hu : π s.val = u := (mem_filter.mp s.property).2
      rw [putBack, dif_neg hi]
      exact (congrArg (fun t : U => t.val ⟨i, hi⟩) hu).symm
  right_inv a := Subtype.ext (by
    change M.putBack L v u a.val v = a.val
    simp [putBack])

theorem offCenter_count (u : U) :
    (fiber π u).card = (M.extensionColors L v u).card := by
  simpa using Fintype.card_congr (M.offCenterEquiv L v u)

theorem extensionColors_zero (hd : M.degree v = 0) (u : U) :
    M.extensionColors L v u = L v := by
  ext a
  rw [mem_extensionColors]
  refine and_iff_left_of_imp fun _ j hj => ?_
  have h : M.mult v j.val ≤ M.degree v :=
    single_le_sum (f := M.mult v) (fun _ _ => Nat.zero_le _) (mem_univ _)
  exact ((Nat.not_lt_of_le (h.trans_eq hd)) hj).elim

/-- Degree one means one incident edge, with multiplicities counted. -/
theorem unique_leaf_neighbor (hd : M.degree v = 1) :
    ∃ i : Y, ∀ j : V, M.support.Adj v j ↔ j = i.val := by
  have hs : ∑ i, M.mult v i = 1 := hd
  obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero (hs.trans_ne one_ne_zero)
  have hiv : i ≠ v := fun e => hi (e.symm ▸ M.loopless v)
  have hsum := sum_erase_add univ (M.mult v) (mem_univ i)
  rw [hs] at hsum
  have hz : ∑ j ∈ univ.erase i, M.mult v j = 0 := by omega
  refine ⟨⟨i, hiv⟩, fun j => ?_⟩
  change 0 < M.mult v j ↔ j = i
  constructor
  · intro hj
    by_contra hne
    have := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hz j
      (mem_erase.mpr ⟨hne, mem_univ _⟩)
    omega
  · rintro rfl
    exact Nat.pos_of_ne_zero hi

theorem extensionColors_leaf (i : Y) (hn : ∀ j : V, M.support.Adj v j ↔ j = i.val)
    (u : U) : M.extensionColors L v u = (L v).erase (u.val i) := by
  ext a
  rw [mem_extensionColors, mem_erase]
  constructor
  · rintro ⟨ha, h⟩
    exact ⟨h i ((hn _).mpr rfl), ha⟩
  · rintro ⟨ha, h⟩
    refine ⟨h, fun j hj => ?_⟩
    rw [show j = i from Subtype.ext ((hn _).mp hj)]
    exact ha

variable {T : Finset ℕ} (hL : ∀ i, L i ⊆ T)
  (hcase : M.degree v = 0 ∨ (M.degree v = 1 ∧ L v = T))

include hL hcase

theorem leaf_count (u : U) :
    ((fiber π u).card : ℝ) = M.spare L v := by
  rw [offCenter_count, spare]
  rcases hcase with hd | ⟨hd, hfull⟩
  · rw [M.extensionColors_zero L v hd, hd]
    simp
  · obtain ⟨i, hi⟩ := M.unique_leaf_neighbor v hd
    have hu : u.val i ∈ L v := by
      rw [hfull]
      exact hL i.val (((mem_Ω_iff ..).mp u.property).1 i)
    rw [M.extensionColors_leaf L v i hi, card_erase_of_mem hu, hd, Nat.cast_sub
      (show 1 ≤ (L v).card from card_pos.mpr ⟨_, hu⟩)]

theorem leaf_surjective (hr : 0 < M.spare L v) : Function.Surjective π := by
  intro u
  rw [← M.leaf_count L v hL hcase u] at hr
  obtain ⟨s, hs⟩ := card_pos.mp (Nat.cast_pos.mp hr)
  exact ⟨s, (mem_filter.mp hs).2⟩

theorem leaf_project_count (j : ↥(M.deleted L v)) :
    ((fiber (M.project L v) j).card : ℝ) = M.spare L v := by
  obtain ⟨s, rfl⟩ := M.project_surjective L v j
  rw [M.fiber_project_eq L v s]
  exact M.leaf_count L v hL hcase _

end Endpoint.Multi
