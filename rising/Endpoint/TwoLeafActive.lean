import Endpoint.TwoLeafGraph

/-! # Which two-color components survive leaf deletion -/

open Finset ColoringFiveQuarters Endpoint.Pinning Endpoint.Pinning.Cube
open Endpoint.Palette.LeafEnergy

namespace Endpoint.Palette.TwoLeaf

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset ℕ}
  {s : Finset V} {σ : V → ℕ} {T : Finset ℕ} {e : V → Option ℕ}
  {v i : V} {a b c : ℕ} {d : Finset V}
  {x : ↥(pinned G L s σ)}

/-- A pair gets blocked precisely when both endpoints use it but the leaf
cannot take both of its colors. -/
def Blocked (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
    (s : Finset V) (σ : V → ℕ) (v i : V) (p : Finset ℕ) (z : V → ℕ) : Prop :=
  z v ∈ p ∧ z i ∈ p ∧ ¬p ⊆ residual G L s σ v

lemma available_pair (h : Active G L s x.val a b d) (hv : v ∈ d) :
    ({a,b} : Finset ℕ) ⊆ residual G L s σ v := by
  intro t ht
  obtain ⟨_,ha,hb⟩ := h.2.2.1 v hv
  have ht' : t = a ∨ t = b := by simpa using ht
  refine mem_sdiff.mpr ⟨ht'.elim (fun he => he.symm ▸ ha) (fun he => he.symm ▸ hb),?_⟩
  intro hf
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hf
  obtain ⟨hadj,hs⟩ := mem_sdiff.mp hj
  rw [← (mem_filter.mp x.property).2 j hs] at ht'
  exact hs (h.1 (h.2.2.2 v hv j ((G.mem_neighborFinset ..).mp hadj) ht'))

omit [Fintype V] [DecidableEq V] in
lemma thin_of_neighbors (hn : sectorNeighbors G s e v = {i}) : Leaf.Thin G s e v := by
  simpa [Leaf.Thin,filter_filter,← show s.filter (fun j => G.Adj v j ∧ e j = none) =
    sectorNeighbors G s e v from rfl] using (show (sectorNeighbors G s e v).card ≤ 1 by simp [hn])

lemma active_erase_iff (hx : extKey s T x.val = e) (hv : e v = none)
    (hn : sectorNeighbors G s e v = {i}) (hp : ({a,b} : Finset ℕ) ⊆ T)
    (hnd : v ∉ d) (hd : d.Nonempty) :
    Active G L s x.val a b d ∨ Active G L s x.val a b (insert v d) ↔
      Leaf.Reduced G L s v x.val a b d ∧
      (Blocked G L s σ v i {a,b} x.val → i ∉ d) := by
  have hvi : i ∈ sectorNeighbors G s e v := by simp [hn]
  have ha := thin_of_neighbors hn
  have hvs : v ∈ s := by
    have h := (congrFun hx v).trans hv
    exact (show v ∈ s ∧ x.val v ∈ T by simpa [extKey] using h).1
  constructor
  · rintro (h|h)
    · refine ⟨⟨h.1,h.2.1,h.2.2.1,fun j hj k _ => h.2.2.2 j hj k⟩,?_⟩
      intro hb hi
      exact hnd (h.2.2.2 i hi v (mem_filter.mp hvi).2.1.symm (by simpa using hb.1))
    · exact ⟨Leaf.reduce_insert (x := x) hx hp ha hnd hd h,
        fun hb => (hb.2.2 (available_pair (x := x) h (mem_insert_self _ _))).elim⟩
  · rintro ⟨hr,hblock⟩
    by_cases hadj : ∃ j ∈ d, G.Adj v j ∧ (x.val v = a ∨ x.val v = b)
    · obtain ⟨j,hj,hvj,hpair⟩ := hadj
      have hjp : x.val j ∈ ({a,b} : Finset ℕ) := by simpa using (hr.2.2.1 j hj).1
      have hej : e j = none := by rw [← congrFun hx j]; simp [extKey,hr.1 hj,hp hjp]
      have hji : j = i := mem_singleton.mp (hn ▸
        (show j ∈ sectorNeighbors G s e v from mem_filter.mpr ⟨hr.1 hj,hvj,hej⟩))
      subst j
      have hpv : x.val v ∈ ({a,b} : Finset ℕ) := by simpa using hpair
      have hl : ({a,b} : Finset ℕ) ⊆ residual G L s σ v :=
        by_contra fun h => hblock ⟨hpv,hjp,h⟩ hj
      let e' := extKey s {a,b} x.val
      have hv' : e' v = none := by simp [e',extKey,hvs,hpv]
      have ha' : Leaf.Thin G s e' v := by
        refine le_trans (card_le_card ?_) ha
        intro k hk
        obtain ⟨hk,hk'⟩ := mem_filter.mp hk
        have hkp : k ∈ s ∧ x.val k ∈ ({a,b} : Finset ℕ) := by
          simp [e',extKey] at hk'
          simp only [mem_insert,mem_singleton]
          exact ⟨hk'.1, or_iff_not_imp_left.mpr hk'.2⟩
        refine mem_filter.mpr ⟨hk,?_⟩
        rw [← congrFun hx k]; simp [extKey,hkp.1,hp hkp.2]
      exact Leaf.lift (x := x) rfl hv' hl Subset.rfl ha' hnd hr
    · left
      refine ⟨hr.1,hr.2.1,hr.2.2.1,fun j hj k hjk hk => hr.2.2.2 j hj k ?_ hjk hk⟩
      rintro rfl
      exact hadj ⟨j,hj,hjk.symm,hk⟩

variable (G L) (L' : V → Finset ℕ) (s σ T e v c i) (γ : ℕ) (p : Finset ℕ)

local notation "H" => G.deleteIncidenceSet v
local notation "S" => {x // x ∈ pinned G L s σ}
local notation "Y" => {y // y ∈ pinned H L' (s.erase v) (Function.update σ v c)}

/-- A blocked pair requires pinning. Either child works if the neighbor
is outside the pair. -/
def Match (G : SimpleGraph V) [DecidableRel G.Adj] (L L' : V → Finset ℕ)
    (s : Finset V) (σ : V → ℕ) (T : Finset ℕ) (e : V → Option ℕ)
    (v : V) (c : ℕ) (i : V) (γ : ℕ) (p : Finset ℕ)
    (x : ↥(pinned G L s σ)) (y : ↥(pinned (G.deleteIncidenceSet v) L'
      (s.erase v) (Function.update σ v c))) : Prop :=
  extKey s T x.val = e ∧
  extKey (s.erase v) T y.val = Function.update e v (some c) ∧
  (∀ j, j ≠ v → x.val j = y.val j) ∧
  ((¬ Blocked G L s σ v i p x.val ∧ L' = L) ∨
    ((Blocked G L s σ v i p x.val ∨ x.val i ∉ p) ∧ L' = pinList L i γ))

variable {G L L' s σ T e v c i γ p}

lemma active_transfer {y : ↥(pinned (G.deleteIncidenceSet v) L' (s.erase v) (Function.update σ v c))}
    (hv : e v = none) (hn : sectorNeighbors G s e v = {i})
    (hab : a ≠ b) (hp : ({a,b} : Finset ℕ) ⊆ T)
    (hxy : Match G L L' s σ T e v c i γ {a,b} x y) (hnd : v ∉ d) (hd : d.Nonempty) :
    Active G L s x.val a b d ∨ Active G L s x.val a b (insert v d) ↔
      Active (G.deleteIncidenceSet v) L' (s.erase v) y.val a b d := by
  rw [active_erase_iff (x := x) hxy.1 hv hn hp hnd hd]
  obtain ⟨hx,hy,he,hm⟩ := hxy
  rcases hm with ⟨hb,hL⟩ | ⟨hb,hL⟩ <;> subst L'
  · rw [active_child hnd (show Matches G L s σ T e v c x y from ⟨hx,hy,he⟩)]
    simp [hb]
  · let y' : ↥(pinned H L (s.erase v) (Function.update σ v c)) :=
      ⟨y.val,((mem_pinned_pinList H L (s.erase v) (Function.update σ v c) i γ _).mp
        y.property).1⟩
    rw [active_pinList hab]
    have hh := active_child (a := a) (b := b) hnd
      (show Matches G L s σ T e v c x y' from ⟨hx,hy,he⟩)
    change _ ↔ Active H L (s.erase v) y'.val a b d ∧ i ∉ d
    rw [hh]
    rcases hb with hb | hb
    · simp [hb]
    · have him (h : Leaf.Reduced G L s v x.val a b d) : i ∉ d := by
        intro hi
        exact hb (by simpa using (h.2.2.1 i hi).1)
      exact ⟨fun h => ⟨h.1,him h.1⟩,fun h => ⟨h.1,fun _ => h.2⟩⟩

end Endpoint.Palette.TwoLeaf
