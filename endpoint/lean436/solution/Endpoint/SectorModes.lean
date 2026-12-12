import Endpoint.SectorGraph
import Endpoint.SimpleModes

/-! # Canonical Walsh modes of a palette sector

Replacing the exterior by isolated sites of a fixed color preserves each
active tree as a vertex set. Its chosen root, and therefore the sign of
its Walsh coordinate, is unchanged.
-/

open Finset ColoringFiveQuarters Endpoint.Pinning
open scoped Classical

namespace Endpoint.Palette

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset ℕ}
  {s : Finset V} {σ : V → ℕ} {T : Finset ℕ} {e : V → Option ℕ}

private def allLive (H : SimpleGraph V) [DecidableRel H.Adj] (J : V → Finset ℕ)
    (τ : V → ℕ) : ↥(Ω H J) ≃ ↥(pinned H J univ τ) where
  toFun x := ⟨x.val, mem_filter.mpr ⟨x.property, fun i hi => (hi (mem_univ i)).elim⟩⟩
  invFun y := ⟨y.val, (mem_filter.mp y.property).1⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- State identification with all vertices live on the reduced graph. -/
def sectorPinnedEquiv (x₀ : ↥(sector G L s σ T e)) (c : ℕ) :
    ↥(sector G L s σ T e) ≃
      ↥(pinned (sectorGraph G e) (sectorList G L s σ T e c) univ (fun _ => c)) :=
  (sectorEquiv x₀ c).trans (allLive _ _ _)

lemma sectorPinnedEquiv_apply (x₀ : ↥(sector G L s σ T e)) (c : ℕ)
    (x : ↥(sector G L s σ T e)) (i : V) :
    (sectorPinnedEquiv x₀ c x).val i = if e i = none then x.val.val i else c := rfl

namespace SectorModes

variable (x₀ : ↥(sector G L s σ T e)) (c : ℕ) (x : ↥(sector G L s σ T e))
  {a b : ℕ} (hab : a ≠ b) (hp : ({a,b} : Finset ℕ) ⊆ T)

include hab hp in
theorem trees_eq :
    Cube.trees G L s x.val.val a b =
      Cube.trees (sectorGraph G e) (sectorList G L s σ T e c) univ
        (sectorPinnedEquiv x₀ c x).val a b := by
  ext D
  rw [Cube.mem_trees, Cube.mem_trees]
  exact active_sectorEquiv x₀ c x hab hp D

def coord :
    Cube.Index G L s x.val.val a b ≃
      Cube.Index (sectorGraph G e) (sectorList G L s σ T e c) univ
        (sectorPinnedEquiv x₀ c x).val a b where
  toFun d := ⟨d.val, by rw [← trees_eq x₀ c x hab hp]; exact d.property⟩
  invFun d := ⟨d.val, by rw [trees_eq x₀ c x hab hp]; exact d.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

include hab hp in
theorem orient_iff (z : ↥(sector G L s σ T e))
    (t : Cube.Index G L s x.val.val a b → Bool) :
    Cube.orient t = z.val.val ↔
      Cube.orient (t ∘ (coord x₀ c x hab hp).symm) = (sectorPinnedEquiv x₀ c z).val := by
  rw [funext_iff, funext_iff]
  refine forall_congr' fun i => ?_
  by_cases hi : ∃ d : Cube.Index G L s x.val.val a b, i ∈ d.val
  · obtain ⟨d, hd⟩ := hi
    have hl : e i = none := active_sector_live x hp (Cube.act d) hd
    rw [Cube.inside t d hd, Cube.inside _ (coord x₀ c x hab hp d) hd,
      sectorPinnedEquiv_apply, sectorPinnedEquiv_apply, if_pos hl, if_pos hl]
    rfl
  · push Not at hi
    rw [Cube.outside t hi, Cube.outside _ (fun d => hi ((coord x₀ c x hab hp).symm d)),
      sectorPinnedEquiv_apply, sectorPinnedEquiv_apply]
    by_cases hl : e i = none
    · rw [if_pos hl, if_pos hl]
    simp [hl, exterior_eq x z hl]

include hab hp in
theorem canonical_iff :
    Cube.base G L s x.val.val a b = x.val.val ↔
      Cube.base (sectorGraph G e) (sectorList G L s σ T e c) univ
        (sectorPinnedEquiv x₀ c x).val a b = (sectorPinnedEquiv x₀ c x).val := by
  unfold Cube.base
  rw [orient_iff x₀ c x hab hp x]
  suffices he : Cube.bits G L s x.val.val a b ∘ (coord x₀ c x hab hp).symm =
      Cube.bits (sectorGraph G e) (sectorList G L s σ T e c) univ
        (sectorPinnedEquiv x₀ c x).val a b by rw [he]
  funext d
  let d' := (coord x₀ c x hab hp).symm d
  have hl : e (Cube.root d') = none := active_sector_live x hp (Cube.act d') (Cube.root_mem d')
  have hr : Cube.root d = Cube.root d' := rfl
  simp only [Function.comp_apply, Cube.bits, hr, sectorPinnedEquiv_apply, if_pos hl]
  rfl

private lemma in_catalog {y : V → ℕ} (hy : y ∈ pinned G L s σ)
    (hne : a ≠ b) (hsel : Cube.pick a b = a) (hbase : Cube.base G L s y a b = y)
    (m : Walsh.Mask (Cube.Index G L s y a b)) : (y,a,b) ∈ Cube.catalog G L s σ := by
  obtain ⟨d, _⟩ := m.property
  obtain ⟨i, hi⟩ := (Cube.act d).ne
  obtain ⟨_, ha, hb⟩ := (Cube.act d).2.2.1 i hi
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hy, mem_product.mpr
    ⟨mem_biUnion.mpr ⟨i, mem_univ _, ha⟩, mem_biUnion.mpr ⟨i, mem_univ _, hb⟩⟩⟩,
    hne, hsel, hbase⟩

private def origin (k : ↥(modes G L s σ T e)) : ↥(sector G L s σ T e) :=
  ⟨⟨k.val.1.val.1, (Cube.spec k.val.1).1⟩, mem_sector.mpr (mem_modes.mp k.property).2⟩

private def signs (k : ↥(modes G L s σ T e)) :=
  coord x₀ c (origin k) (Cube.spec k.val.1).2.1 (mem_modes.mp k.property).1

private def reducedCube (k : ↥(modes G L s σ T e)) :
    Cube.J (sectorGraph G e) (sectorList G L s σ T e c) univ (fun _ => c) :=
  ⟨((sectorPinnedEquiv x₀ c (origin k)).val, k.val.1.val.2),
    in_catalog (sectorPinnedEquiv x₀ c (origin k)).property (Cube.spec k.val.1).2.1
      (Cube.spec k.val.1).2.2.1
      ((canonical_iff x₀ c (origin k) (Cube.spec k.val.1).2.1
        (mem_modes.mp k.property).1).mp (Cube.spec k.val.1).2.2.2)
      (Walsh.maskEquiv (signs x₀ c k) k.val.2)⟩

private def makeMode {y : V → ℕ} (h : (y,a,b) ∈ Cube.catalog G L s σ)
    (m : Walsh.Mask (Cube.Index G L s y a b)) : Walsh.Mode (B G L s σ) :=
  ⟨⟨(y,a,b),h⟩,m⟩

private theorem makeMode_trees {y : V → ℕ} (h : (y,a,b) ∈ Cube.catalog G L s σ)
    (m : Walsh.Mask (Cube.Index G L s y a b)) :
    Walsh.trees (B G L s σ) (makeMode h m) =
      Walsh.marked (⟨Subtype.val, Subtype.val_injective⟩ :
        Cube.Index G L s y a b ↪ Finset V) m := rfl

private theorem makeMode_key {y : V → ℕ} (h : (y,a,b) ∈ Cube.catalog G L s σ)
    (m : Walsh.Mask (Cube.Index G L s y a b)) :
    (makeMode h m).1.val = (y,a,b) := rfl

private theorem map_trees {I : Type*} [Fintype I] {y : V → ℕ}
    (h : (y,a,b) ∈ Cube.catalog G L s σ)
    (q : I ≃ Cube.Index G L s y a b) (p : I ↪ Finset V)
    (hq : ∀ d, (q d).val = p d) (m : Walsh.Mask I) :
    Walsh.marked p m = Walsh.trees (B G L s σ) (makeMode h (Walsh.maskEquiv q m)) :=
  (Walsh.marked_equiv q p ⟨Subtype.val, Subtype.val_injective⟩ hq m).trans
    (makeMode_trees h _).symm

private def forward (k : ↥(modes G L s σ T e)) :
    Walsh.Mode (B (sectorGraph G e) (sectorList G L s σ T e c) univ (fun _ => c)) :=
  makeMode (y := (sectorPinnedEquiv x₀ c (origin k)).val)
    (a := k.val.1.val.2.1) (b := k.val.1.val.2.2)
    (reducedCube x₀ c k).property (Walsh.maskEquiv (signs x₀ c k) k.val.2)

private theorem forward_trees (k : ↥(modes G L s σ T e)) :
    Walsh.trees (B G L s σ) k.val =
      Walsh.trees (B (sectorGraph G e) (sectorList G L s σ T e c) univ (fun _ => c))
        (forward x₀ c k) :=
  map_trees (y := (sectorPinnedEquiv x₀ c (origin k)).val)
    (a := k.val.1.val.2.1) (b := k.val.1.val.2.2)
    (reducedCube x₀ c k).property (signs x₀ c k)
    ((B G L s σ).name k.val.1) (fun _ => rfl) k.val.2

set_option maxHeartbeats 2000000 in
private theorem forward_key (k : ↥(modes G L s σ T e)) :
    (forward x₀ c k).1.val = ((sectorPinnedEquiv x₀ c (origin k)).val,k.val.1.val.2) := by
  erw [forward, makeMode_key]

private theorem mode_ext {k l : Walsh.Mode (B G L s σ)}
    (hj : k.1 = l.1) (ht : Walsh.trees (B G L s σ) k = Walsh.trees (B G L s σ) l) :
    k = l := by
  obtain ⟨j, m⟩ := k
  obtain ⟨j', n⟩ := l
  change j = j' at hj
  subst j'
  suffices m = n by rw [this]
  have hm (u : Walsh.Mask ((B G L s σ).I j)) (d : (B G L s σ).I j) :
      (B G L s σ).name j d ∈ Walsh.trees (B G L s σ) ⟨j,u⟩ ↔ u.val d = true := by
    simp [Walsh.trees, Walsh.marked]
  apply Subtype.ext
  funext d
  apply Bool.eq_iff_iff.mpr
  rw [← hm m d, ht, hm]

private lemma forward_inj : Function.Injective (forward x₀ c) := by
  intro k l h
  have hj := forward_key x₀ c k
  rw [h, forward_key] at hj
  have horigin : origin k = origin l := (sectorPinnedEquiv x₀ c).injective
    (Subtype.ext (congrArg Prod.fst hj.symm))
  apply Subtype.ext
  apply mode_ext
  · have hp := congrArg Prod.snd hj.symm
    exact Subtype.ext (Prod.ext (congrArg (fun x => x.val.val) horigin) hp)
  · rw [forward_trees x₀ c k, forward_trees x₀ c l, h]

include hab hp in
private lemma of_trees (hsel : Cube.pick a b = a)
    (hb : Cube.base G L s x.val.val a b = x.val.val) (U : Finset (Finset V))
    (hne : U.Nonempty) (hU : U ⊆ Cube.trees G L s x.val.val a b) :
    ∃ k : ↥(modes G L s σ T e), origin k = x ∧ k.val.1.val.2 = (a,b) ∧
      Walsh.trees (B G L s σ) k.val = U := by
  let m : Walsh.Mask (Cube.Index G L s x.val.val a b) :=
    ⟨fun d => decide (d.val ∈ U), by
      obtain ⟨d, hd⟩ := hne
      exact ⟨⟨d, hU hd⟩, decide_eq_true hd⟩⟩
  have hj := in_catalog x.val.property hab hsel hb m
  have hk : makeMode hj m ∈ modes G L s σ T e :=
    mem_modes.mpr ⟨hp, mem_sector.mp x.property⟩
  refine ⟨⟨makeMode hj m, hk⟩, rfl, rfl, (makeMode_trees hj m).trans ?_⟩
  ext d
  simp only [Walsh.marked, mem_map, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨D, hD, rfl⟩
    exact of_decide_eq_true hD
  · intro hd
    exact ⟨⟨d, hU hd⟩, decide_eq_true hd, rfl⟩

private lemma forward_surj (hc : c ∈ T) : Function.Surjective (forward x₀ c) := by
  intro l
  obtain ⟨hy, hne, hsel, hb⟩ := Cube.spec l.1
  have hp : ({l.1.val.2.1,l.1.val.2.2} : Finset ℕ) ⊆ T := by
    obtain ⟨d, _⟩ := l.2.property
    obtain ⟨i, hi⟩ := (Cube.act d).ne
    obtain ⟨_, ha, hB⟩ := (Cube.act d).2.2.1 i hi
    have hiT : sectorList G L s σ T e c i ⊆ T := by
      unfold sectorList
      split
      · exact inter_subset_right
      · exact singleton_subset_iff.mpr hc
    exact insert_subset (hiT ha) (singleton_subset_iff.mpr (hiT hB))
  obtain ⟨z, hz⟩ := (sectorPinnedEquiv x₀ c).surjective ⟨_,hy⟩
  have hz' : (sectorPinnedEquiv x₀ c z).val = l.1.val.1 := congrArg Subtype.val hz
  have hcanon := (canonical_iff x₀ c z hne hp).mpr (by rw [hz']; exact hb)
  let U := Walsh.trees (B (sectorGraph G e) (sectorList G L s σ T e c) univ
    (fun _ => c)) l
  have hu : U ⊆ Cube.trees G L s z.val.val l.1.val.2.1 l.1.val.2.2 := by
    rw [trees_eq x₀ c z hne hp, hz']
    intro d hd
    obtain ⟨D, _, rfl⟩ := mem_map.mp hd
    exact D.property
  obtain ⟨k, hk, hk', hk''⟩ := of_trees z hne hp hsel hcanon U
    (Walsh.trees_nonempty _ l) hu
  refine ⟨k, mode_ext ?_ ((forward_trees x₀ c k).symm.trans hk'')⟩
  apply Subtype.ext
  rw [forward_key, hk, hz', hk']

private theorem map_rows {I S : Type*} [Fintype I] [DecidableEq I] [DecidableEq S]
    {y : V → ℕ} (h : (y,a,b) ∈ Cube.catalog G L s σ)
    (q : I ≃ Cube.Index G L s y a b) (F : (I → Bool) → S) (m : Walsh.Mask I)
    (z : S) (z' : ↥(pinned G L s σ))
    (hl : ∀ t, F t = z ↔ Cube.orient (t ∘ q.symm) = z'.val) :
    Walsh.extend F m z = Walsh.rows (B G L s σ) (makeMode h (Walsh.maskEquiv q m)) z' := by
  let H : (Cube.Index G L s y a b → Bool) → ↥(pinned G L s σ) :=
    fun t => ⟨Cube.orient t, Cube.legal (mem_product.mp (mem_filter.mp h).1).1 t⟩
  change Walsh.extend F m z = Walsh.extend H (Walsh.maskEquiv q m) z'
  unfold Walsh.extend
  rw [sum_filter, sum_filter, ← Equiv.sum_comp (Equiv.arrowCongr q (Equiv.refl Bool))]
  refine sum_congr rfl fun t _ => ?_
  change (if F t = z then Walsh.row m.val t else 0) =
    if H (t ∘ q.symm) = z' then Walsh.row (m.val ∘ q.symm) (t ∘ q.symm) else 0
  have he : H (t ∘ q.symm) = z' ↔ F t = z := Subtype.ext_iff.trans (hl t).symm
  simp only [he, Walsh.row_equiv q m.val t]

private theorem forward_rows (k : ↥(modes G L s σ T e)) (z : ↥(sector G L s σ T e)) :
    psi G L s σ T e k z =
      Walsh.rows (B (sectorGraph G e) (sectorList G L s σ T e c) univ (fun _ => c))
        (forward x₀ c k) (sectorPinnedEquiv x₀ c z) :=
  map_rows (y := (sectorPinnedEquiv x₀ c (origin k)).val)
    (a := k.val.1.val.2.1) (b := k.val.1.val.2.2)
    (reducedCube x₀ c k).property (signs x₀ c k)
    ((B G L s σ).lift k.val.1) k.val.2 z.val (sectorPinnedEquiv x₀ c z)
    (fun t => Subtype.ext_iff.trans
      (orient_iff x₀ c (origin k) (Cube.spec k.val.1).2.1 (mem_modes.mp k.property).1 z t))

end SectorModes

open SectorModes

variable (x₀ : ↥(sector G L s σ T e)) {c : ℕ} (hc : c ∈ T)

/-- Nonempty Walsh masks correspond under replacement of the exterior. -/
def sectorModeEquiv :
    ↥(modes G L s σ T e) ≃
      Walsh.Mode (B (sectorGraph G e) (sectorList G L s σ T e c) univ (fun _ => c)) :=
  Equiv.ofBijective (forward x₀ c) ⟨forward_inj x₀ c, forward_surj x₀ c hc⟩

theorem sectorModeEquiv_trees (k : ↥(modes G L s σ T e)) :
    Walsh.trees (B G L s σ) k.val =
      Walsh.trees (B (sectorGraph G e) (sectorList G L s σ T e c) univ (fun _ => c))
        (sectorModeEquiv x₀ hc k) := forward_trees x₀ c k

theorem sectorModeEquiv_rows (k : ↥(modes G L s σ T e)) (z : ↥(sector G L s σ T e)) :
    psi G L s σ T e k z =
      Walsh.rows (B (sectorGraph G e) (sectorList G L s σ T e c) univ (fun _ => c))
        (sectorModeEquiv x₀ hc k) (sectorPinnedEquiv x₀ c z) := forward_rows x₀ c k z

end

end Endpoint.Palette
