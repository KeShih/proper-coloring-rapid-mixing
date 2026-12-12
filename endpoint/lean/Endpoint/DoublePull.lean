import Endpoint.DoubleAction

/-! # Coloring maps for the two smaller problems -/

open Finset ColoringFiveQuarters

namespace Endpoint.Multi

variable {V : Type*} [Fintype V] [DecidableEq V]
  {M : Multi V} {x y : V} (h : x ≠ y) (hxy : ¬ M.support.Adj x y)
  (L : V → Finset ℕ)

local notation "U" => {s // s ∈ Ω (support M) L}
local notation "A" => {t // t ∈ Ω (support (contract M h hxy)) (contractList h L)}

/-- Pull back a coloring of the contracted graph to the two equal sites. -/
def contractPull (u : A) : U :=
  ⟨u.val ∘ merge h, (mem_Ω_iff ..).mpr ((M.proper_contract h hxy L u.val).mp
    ((mem_Ω_iff ..).mp u.property))⟩

theorem contractPull_injective : Function.Injective (contractPull h hxy L) := by
  intro u t he
  refine Subtype.ext (funext fun j => ?_)
  simpa [contractPull] using congrFun (congrArg Subtype.val he) j.val

theorem contractPull_range (s : U) :
    (∃ u, contractPull h hxy L u = s) ↔ s.val x = s.val y := by
  constructor
  · rintro ⟨u, rfl⟩
    simp [contractPull]
  intro he
  let E := M.contractEquiv h hxy L
  let t := E.symm ⟨s.val, (mem_Ω_iff ..).mp s.property, he⟩
  have ht : t.val ∘ merge h = s.val :=
    congrArg Subtype.val (E.apply_symm_apply ⟨s.val, (mem_Ω_iff ..).mp s.property, he⟩)
  exact ⟨⟨t.val, (mem_Ω_iff ..).mpr t.property⟩, Subtype.ext ht⟩

variable (x) {a : ℕ}
local notation "P" => {s // s ∈ Ω (support M) (Function.update L x (singleton a : Finset ℕ))}

/-- A coloring pinned to a listed color is an ordinary coloring. -/
def pinPull (ha : a ∈ L x) (u : P) : U := by
  have hu := (mem_Ω_iff ..).mp u.property
  have hl := hu.1
  refine ⟨u.val, (mem_Ω_iff ..).mpr ⟨fun i => ?_, hu.2⟩⟩
  by_cases hi : i = x
  · subst i
    have hcol : u.val x = a := by simpa using hl x
    exact hcol.symm ▸ ha
  simpa [hi] using hl i

def pinColor (s : U) : ↥(Ω M.support (Function.update L x {s.val x})) := by
  have hs := (mem_Ω_iff ..).mp s.property
  have hl := hs.1
  refine ⟨s.val, (mem_Ω_iff ..).mpr ⟨fun i => ?_, hs.2⟩⟩
  by_cases hi : i = x
  · simp [hi]
  simpa [hi] using hl i

lemma pin_value (u : P) : u.val x = a := by
  simpa using ((mem_Ω_iff ..).mp u.property).1 x

end Endpoint.Multi
