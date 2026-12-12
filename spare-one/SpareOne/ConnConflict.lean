import SpareOne.ConnAvail

/-! # Resolving a tree flip with no common available color -/

open Endpoint.Pinning Finset

namespace SpareOne

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
  {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset C}
  {v : V} {x y : V → C}

/-- If the two ends of a flip have disjoint choices at the restored vertex,
the flip meets its neighborhood in exactly one place. Swapping the color of
that neighbor with the restored color gives a legal extension. -/
theorem flip_conflict {B D : Finset V} {a : C}
    (hL : G.degree v + 1 ≤ (L v).card) (hs : B ⊆ D)
    (he : ∀ i ∈ D, i ∉ B → x i = y i) (h : TreeFlip G B x y)
    (ha : FreeAt G L D x v a)
    (hn : ∀ c, FreeAt G L D x v c → ¬ FreeAt G L D y v c) :
    ∃ i ∈ changed B x y, G.Adj v i ∧
      (∀ j ∈ changed B x y, G.Adj v j → j = i) ∧
      y i = a ∧ FreeAt G L D y v (x i) := by
  have diff {i : V} (hi : i ∈ D) (hne : x i ≠ y i) : i ∈ changed B x y :=
    mem_filter.mpr ⟨by_contra fun h' => hne (he i hi h'), hne⟩
  have lost (c : C) (hc : FreeAt G L D x v c) :
      ∃ i ∈ changed B x y, G.Adj v i ∧ y i = c := by
    by_contra! bad
    apply hn c hc
    refine ⟨hc.1, fun i hi had hiy => ?_⟩
    exact bad i (diff hi fun e => hc.2 i hi had (e.trans hiy)) had hiy
  obtain ⟨i, hi, had, hiy⟩ := lost a ha
  have hD : i ∈ D := hs (mem_filter.mp hi).1
  have same (j : V) (hj : j ∈ changed B x y) (haj : G.Adj v j) :
      x j = x i ∧ y j = y i :=
    (h.2 i hi j hj).resolve_right fun e =>
      ha.2 j (hs (mem_filter.mp hj).1) haj (e.1.trans hiy)
  have only (c : C) (hc : FreeAt G L D x v c) : c = a := by
    obtain ⟨j, hj, haj, hjy⟩ := lost c hc
    exact hjy.symm.trans ((same j hj haj).2.trans hiy)
  obtain ⟨hl, hinj⟩ := freeAt_unique hL ha only
  refine ⟨i, hi, had, fun j hj haj =>
    hinj j (hs (mem_filter.mp hj).1) haj i hD had (same j hj haj).1, hiy,
    hl i hD had, fun j hj haj hyj => ?_⟩
  by_cases e : x j = y j
  · have eji := hinj j hj haj i hD had (e.trans hyj)
    subst j
    exact (mem_filter.mp hi).2 e
  · exact ha.2 i hD had (hyj.symm.trans ((same j (diff hj e) haj).2.trans hiy))

end SpareOne
