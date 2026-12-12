import Endpoint.Extensions

/-! # A fixed palette sector as an ordinary list-coloring space -/

open Finset ColoringFiveQuarters Endpoint.Pinning

namespace Endpoint.Palette

variable {V : Type*}

/-- Isolating exterior sites keeps the original vertex type. -/
def sectorGraph (G : SimpleGraph V) (e : V → Option ℕ) : SimpleGraph V where
  Adj i j := G.Adj i j ∧ e i = none ∧ e j = none
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

instance (G : SimpleGraph V) [DecidableRel G.Adj] (e : V → Option ℕ) :
    DecidableRel (sectorGraph G e).Adj := fun i j =>
  inferInstanceAs (Decidable (G.Adj i j ∧ e i = none ∧ e j = none))

@[simp] lemma sectorGraph_adj {G : SimpleGraph V} {e : V → Option ℕ} {i j : V} :
    (sectorGraph G e).Adj i j ↔ G.Adj i j ∧ e i = none ∧ e j = none := Iff.rfl

variable [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
  (s : Finset V) (σ : V → ℕ) (T : Finset ℕ) (e : V → Option ℕ)

def sectorList (c : ℕ) (i : V) : Finset ℕ :=
  if e i = none then residual G L s σ i ∩ T else {c}

variable {G L s σ T e}

lemma key_none_iff (x : ↥(sector G L s σ T e)) (i : V) :
    e i = none ↔ i ∈ s ∧ x.val.val i ∈ T := by
  rw [← congrFun (mem_sector.mp x.property) i]
  simp [extKey]

lemma exterior_eq (x y : ↥(sector G L s σ T e)) {i : V} (hi : e i ≠ none) :
    x.val.val i = y.val.val i := by
  have h := congrFun ((mem_sector.mp x.property).trans (mem_sector.mp y.property).symm) i
  simpa [extKey,← key_none_iff x,← key_none_iff y,hi] using h

variable (x₀ : ↥(sector G L s σ T e)) (c : ℕ)

private lemma paste_ne {i j : V} (hj : e j ≠ none)
    (hij : G.Adj i j) {a : ℕ} (ha : a ∈ residual G L s σ i ∩ T) :
    a ≠ x₀.val.val j := by
  obtain ⟨hr,hT⟩ := mem_inter.mp ha
  intro he
  by_cases hs : j ∈ s
  · exact hj ((key_none_iff x₀ j).mpr ⟨hs,he ▸ hT⟩)
  · exact (mem_sdiff.mp hr).2 (mem_image.mpr ⟨j,
      mem_sdiff.mpr ⟨(G.mem_neighborFinset ..).mpr hij,hs⟩,
      ((mem_filter.mp x₀.val.property).2 j hs).symm.trans he.symm⟩)

private def restrictSector (x : ↥(sector G L s σ T e)) :
    ↥(Ω (sectorGraph G e) (sectorList G L s σ T e c)) := by
  refine ⟨fun i => if e i = none then x.val.val i else c,(mem_Ω_iff ..).mpr ?_⟩
  refine ⟨fun i => ?_,fun i j hij => ?_⟩
  · by_cases hi : e i = none
    · simpa [sectorList,hi] using (live_mem_residual hi x).2
    · simp [sectorList,hi]
  · obtain ⟨hij,hi,hj⟩ := sectorGraph_adj.mp hij
    simpa [hi,hj] using ((mem_Ω_iff ..).mp (mem_filter.mp x.val.property).1).2 i j hij

private def pasteSector (y : ↥(Ω (sectorGraph G e) (sectorList G L s σ T e c))) :
    ↥(sector G L s σ T e) := by
  let z : V → ℕ := fun i => if e i = none then y.val i else x₀.val.val i
  have hL := ((mem_Ω_iff ..).mp y.property).1
  have hn := ((mem_Ω_iff ..).mp y.property).2
  have hL₀ := ((mem_Ω_iff ..).mp (mem_filter.mp x₀.val.property).1).1
  have hn₀ := ((mem_Ω_iff ..).mp (mem_filter.mp x₀.val.property).1).2
  have hl (i) (hi : e i = none) : y.val i ∈ residual G L s σ i ∩ T := by
    simpa only [sectorList,if_pos hi] using hL i
  have hz : z ∈ Ω G L := by
    rw [mem_Ω_iff]
    refine ⟨fun i => ?_,fun i j hij => ?_⟩
    · by_cases hi : e i = none
      · simpa only [z,if_pos hi] using (mem_sdiff.mp (mem_inter.mp (hl i hi)).1).1
      · simpa [z,hi] using hL₀ i
    · by_cases hi : e i = none <;> by_cases hj : e j = none
      · simpa [z,hi,hj] using hn i j ⟨hij,hi,hj⟩
      · simpa [z,hi,hj] using paste_ne x₀ hj hij (hl i hi)
      · simpa [z,hi,hj] using (paste_ne x₀ hi hij.symm (hl j hj)).symm
      · simpa [z,hi,hj] using hn₀ i j hij
  have hp : z ∈ pinned G L s σ := by
    refine mem_filter.mpr ⟨hz,fun i his => ?_⟩
    have hi : e i ≠ none := fun he => his ((key_none_iff x₀ i).mp he).1
    simpa [z,hi] using (mem_filter.mp x₀.val.property).2 i his
  refine ⟨⟨z,hp⟩,mem_sector.mpr (funext fun i => ?_)⟩
  by_cases hi : e i = none
  · simp [z,extKey,hi,((key_none_iff x₀ i).mp hi).1,(mem_inter.mp (hl i hi)).2]
  · simpa [z,extKey,hi] using congrFun (mem_sector.mp x₀.property) i

/-- Replace the exterior by the common dummy color, and restore it using
any representative of the sector. -/
def sectorEquiv : ↥(sector G L s σ T e) ≃ ↥(Ω (sectorGraph G e) (sectorList G L s σ T e c)) where
  toFun := restrictSector c
  invFun := pasteSector x₀ c
  left_inv x := by
    refine Subtype.ext (Subtype.ext (funext fun i => ?_))
    by_cases hi : e i = none
    · simp [pasteSector,restrictSector,hi]
    · simpa [pasteSector,restrictSector,hi] using exterior_eq x₀ x hi
  right_inv y := by
    refine Subtype.ext (funext fun i => ?_)
    by_cases hi : e i = none
    · simp [pasteSector,restrictSector,hi]
    · have hh : y.val i = c := by
        simpa [sectorList,hi] using ((mem_Ω_iff ..).mp y.property).1 i
      simp [pasteSector,restrictSector,hi,hh]

lemma sectorEquiv_apply (x : ↥(sector G L s σ T e)) (i : V) :
    (sectorEquiv x₀ c x).val i = if e i = none then x.val.val i else c := rfl

lemma sectorEquiv_symm_apply (y : ↥(Ω (sectorGraph G e) (sectorList G L s σ T e c))) (i : V) :
    ((sectorEquiv x₀ c).symm y).val.val i =
      if e i = none then y.val i else x₀.val.val i := rfl

include x₀ in
lemma localSpare_eq_sector {i : V} (hi : e i = none) :
    localSpare G L s σ T e i =
      ((sectorList G L s σ T e c i).card : ℝ) - (sectorGraph G e).degree i := by
  have hn : ((s.filter (G.Adj i)).filter fun j => e j = none) =
      (sectorGraph G e).neighborFinset i := by
    ext j
    simp only [mem_filter,SimpleGraph.mem_neighborFinset,sectorGraph_adj]
    exact ⟨fun h => ⟨h.1.2,hi,h.2⟩,fun h =>
      ⟨⟨((key_none_iff x₀ j).mp h.2.2).1,h.1⟩,h.2.2⟩⟩
  rw [localSpare,sectorList,if_pos hi,if_pos hi,hn,SimpleGraph.card_neighborFinset_eq_degree]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma sectorGraph_induce {d : Finset V} (hlive : ∀ i ∈ d, e i = none) :
    (sectorGraph G e).induce (↑d : Set V) = G.induce (↑d : Set V) := by
  ext i j
  change (sectorGraph G e).Adj i.val j.val ↔ G.Adj i.val j.val
  simp [hlive _ i.property,hlive _ j.property]

lemma active_sector_live (x : ↥(sector G L s σ T e)) {a b : ℕ}
    (hp : ({a,b} : Finset ℕ) ⊆ T) {d : Finset V}
    (h : Cube.Active G L s x.val.val a b d) {i : V} (hi : i ∈ d) : e i = none :=
  (key_none_iff x i).mpr ⟨h.1 hi,hp (by simpa using (h.2.2.1 i hi).1)⟩

lemma active_graph_live {y : V → ℕ} {a b : ℕ} (hab : a ≠ b) {d : Finset V}
    (h : Cube.Active (sectorGraph G e) (sectorList G L s σ T e c) univ y a b d)
    {i : V} (hi : i ∈ d) : e i = none := by
  by_contra hn
  obtain ⟨_,ha,hb⟩ := h.2.2.1 _ hi
  simp only [sectorList,if_neg hn,mem_singleton] at ha hb
  exact hab (ha.trans hb.symm)

/-- The component test on a pair contained in the palette is unchanged
when the fixed exterior is replaced by isolated vertices. -/
lemma active_sectorEquiv (x : ↥(sector G L s σ T e)) {a b : ℕ}
    (hab : a ≠ b) (hp : ({a,b} : Finset ℕ) ⊆ T) (d : Finset V) :
    Cube.Active G L s x.val.val a b d ↔
      Cube.Active (sectorGraph G e) (sectorList G L s σ T e c) univ
        (sectorEquiv x₀ c x).val a b d := by
  constructor
  · intro h
    have hl (i) (hi : i ∈ d) := active_sector_live x hp h hi
    refine ⟨subset_univ _,?_,fun i hi => ?_,fun i hi j hij hj => ?_⟩
    · rw [sectorGraph_induce hl]
      exact h.2.1
    · rw [sectorEquiv_apply,sectorList,if_pos (hl i hi),if_pos (hl i hi)]
      obtain ⟨hpair,ha,hb⟩ := h.2.2.1 i hi
      have hmem (u : ℕ) (hu : u = a ∨ u = b) (huL : u ∈ L i) :
          u ∈ residual G L s σ i ∩ T := by
        refine mem_inter.mpr ⟨mem_sdiff.mpr ⟨huL,?_⟩,hp (by simpa using hu)⟩
        intro hused
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hused
        obtain ⟨hij,hjs⟩ := mem_sdiff.mp hj
        rw [← (mem_filter.mp x.val.property).2 j hjs] at hu
        exact hjs (h.1 (h.2.2.2 i hi j ((G.mem_neighborFinset ..).mp hij) hu))
      exact ⟨hpair,hmem a (.inl rfl) ha,hmem b (.inr rfl) hb⟩
    · rw [sectorEquiv_apply,if_pos hij.2.2] at hj
      exact h.2.2.2 i hi j hij.1 hj
  · intro h
    have hl (i) (hi : i ∈ d) := active_graph_live c hab h hi
    refine ⟨fun i hi => ((key_none_iff x i).mp (hl i hi)).1,?_,fun i hi => ?_,
      fun i hi j hij hj => ?_⟩
    · rw [← sectorGraph_induce hl]
      exact h.2.1
    · have hh := h.2.2.1 i hi
      rw [sectorEquiv_apply,sectorList,if_pos (hl i hi),if_pos (hl i hi)] at hh
      exact ⟨hh.1,(mem_sdiff.mp (mem_inter.mp hh.2.1).1).1,
        (mem_sdiff.mp (mem_inter.mp hh.2.2).1).1⟩
    · have hs : j ∈ s := by
        by_contra hjs
        have hjσ := (mem_filter.mp x.val.property).2 j hjs
        obtain ⟨_,ha,hb⟩ := h.2.2.1 i hi
        rw [sectorList,if_pos (hl i hi)] at ha hb
        have hm : x.val.val j ∈ residual G L s σ i :=
          hj.elim (fun h => h.symm ▸ (mem_inter.mp ha).1)
            (fun h => h.symm ▸ (mem_inter.mp hb).1)
        exact (mem_sdiff.mp hm).2 (mem_image.mpr ⟨j,
          mem_sdiff.mpr ⟨(G.mem_neighborFinset ..).mpr hij,hjs⟩,hjσ.symm⟩)
      have hj' := (key_none_iff x j).mpr ⟨hs,hp (by simpa using hj)⟩
      exact h.2.2.2 i hi j ⟨hij,hl i hi,hj'⟩ (by rwa [sectorEquiv_apply,if_pos hj'])

end Endpoint.Palette
