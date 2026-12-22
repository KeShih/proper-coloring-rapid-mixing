import Endpoint.Leaf
import Endpoint.DeletionEnergy

/-! # Colorings after removal of a free leaf -/

open Finset ColoringFiveQuarters Endpoint.Pinning Endpoint.Forest

namespace Endpoint.Palette.LeafEnergy

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
  (s : Finset V) (σ : V → ℕ) (T : Finset ℕ) (e : V → Option ℕ) (v : V) (c : ℕ)

abbrev child := sector (G.deleteIncidenceSet v) L (s.erase v) (Function.update σ v c)
  T (Function.update e v (some c))

variable {G L s σ T e v c} {i : V}

local notation "P" => {x // x ∈ sector G L s σ T e}
local notation "Y" => {y // y ∈ child G L s σ T e v c}

def reduce (hc : c ∈ L v) (x : P) : Y := by
  let z := Function.update x.val.val v c
  have hz : z ∈ pinned (G.deleteIncidenceSet v) L (s.erase v) (Function.update σ v c) := by
    obtain ⟨hΩ,hpin⟩ := mem_filter.mp x.val.property
    obtain ⟨hl,hp⟩ := (mem_Ω_iff ..).mp hΩ
    apply mem_filter.mpr
    refine ⟨(mem_Ω_iff ..).mpr ⟨?_,?_⟩,?_⟩
    · intro j
      by_cases hj : j = v
      · simpa [z,hj] using hc
      · simpa [z,hj] using hl j
    · intro j k hjk
      obtain ⟨hadj,hj,hk⟩ := SimpleGraph.deleteIncidenceSet_adj.mp hjk
      simpa [z,hj,hk] using hp j k hadj
    · intro j hj
      by_cases hn : j = v
      · simp [z,hn]
      simpa [z,hn] using hpin j (fun h => hj (mem_erase.mpr ⟨hn,h⟩))
  refine ⟨⟨z,hz⟩,mem_sector.mpr ?_⟩
  funext j
  by_cases hj : j = v
  · simp [z,hj,extKey]
  simpa [z,hj,extKey] using congrFun (mem_sector.mp x.property) j

lemma reduce_val (hc : c ∈ L v) (x : P) :
    (reduce hc x).val.val = Function.update x.val.val v c := rfl

lemma child_self (y : Y) : y.val.val v = c := by
  simpa using (mem_filter.mp y.val.property).2 v (notMem_erase _ _)

lemma reduce_eq (hc : c ∈ L v) (x : P) (y : Y) :
    reduce hc x = y ↔ ∀ i, i ≠ v → x.val.val i = y.val.val i := by
  constructor
  · rintro rfl i hi
    rw [reduce_val, Function.update_of_ne hi]
  · intro h
    refine Subtype.ext (Subtype.ext (funext fun i => ?_))
    rw [reduce_val]
    by_cases hi : i = v
    · simp [hi, child_self]
    simpa [hi] using h i hi

def choices (y : Y) : Finset ℕ :=
  (residual G L s σ v ∩ T) \ (sectorNeighbors G s e v).image y.val.val

lemma lift_color (hv : e v = none) (hvs : v ∈ s) (hc : c ∈ L v) (y : Y)
    {a : ℕ} (ha : a ∈ choices y) :
    ∃ x : P, reduce hc x = y ∧ x.val.val v = a := by
  obtain ⟨hΩ,hpin⟩ := mem_filter.mp y.val.property
  obtain ⟨hL,hproper⟩ := (mem_Ω_iff ..).mp hΩ
  obtain ⟨hlist,hfree⟩ := mem_sdiff.mp ha
  obtain ⟨hr,hT⟩ := mem_inter.mp hlist
  obtain ⟨hLv,hfixed⟩ := mem_sdiff.mp hr
  have hne : ∀ j, G.Adj v j → y.val.val j ≠ a := by
    intro j hj he
    have hjv := hj.ne.symm
    by_cases hjs : j ∈ s
    · have hkey : e j = none := by
        have h := congrFun (mem_sector.mp y.property) j
        simpa [extKey,hjv,hjs,he,hT] using h.symm
      exact hfree (mem_image.mpr ⟨j,mem_filter.mpr ⟨hjs,hj,hkey⟩,he⟩)
    · have hσ : y.val.val j = σ j := by
        simpa [hjv] using hpin j (by simp [hjs])
      exact hfixed (mem_image.mpr ⟨j,mem_sdiff.mpr
        ⟨(G.mem_neighborFinset ..).mpr hj,hjs⟩,hσ.symm.trans he⟩)
  let z := Function.update y.val.val v a
  have hz : z ∈ pinned G L s σ := by
    apply mem_filter.mpr
    refine ⟨(mem_Ω_iff ..).mpr ⟨?_,?_⟩,?_⟩
    · intro j
      by_cases hj : j = v
      · simpa [z,hj] using hLv
      · simpa [z,hj] using hL j
    · intro j k hjk
      by_cases hj : j = v
      · subst j
        simpa [z,hjk.ne.symm] using (hne k hjk).symm
      by_cases hk : k = v
      · subst k
        simpa [z,hj] using hne j hjk.symm
      simpa [z,hj,hk] using hproper j k (SimpleGraph.deleteIncidenceSet_adj.mpr ⟨hjk,hj,hk⟩)
    · intro j hj
      have hjv : j ≠ v := fun h => hj (h.symm ▸ hvs)
      simpa [z,hjv] using hpin j (by simp [hj])
  have hz' : (⟨z,hz⟩ : ↥(pinned G L s σ)) ∈ sector G L s σ T e := by
    apply mem_sector.mpr
    funext j
    by_cases hj : j = v
    · simp [extKey,hj,z,hv,hvs,hT]
    simpa [extKey,hj,z] using congrFun (mem_sector.mp y.property) j
  exact ⟨⟨⟨z,hz⟩,hz'⟩,(reduce_eq hc _ y).mpr (fun j hj => Function.update_of_ne hj _ _),
    Function.update_self _ _ _⟩

lemma choices_image (hv : e v = none) (hvs : v ∈ s) (hc : c ∈ L v) (y : Y) :
    (fiber (reduce hc : P → Y) y).image (fun x => x.val.val v) = choices y := by
  ext a
  constructor
  · intro ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    refine mem_sdiff.mpr ⟨(live_mem_residual hv x).2,?_⟩
    intro he
    obtain ⟨j,hj,hc'⟩ := mem_image.mp he
    have hadj := (mem_filter.mp hj).2.1
    have h := (reduce_eq hc x y).mp (mem_filter.mp hx).2 j hadj.ne.symm
    exact ((mem_Ω_iff ..).mp (mem_filter.mp x.val.property).1).2 _ _ hadj (h.trans hc').symm
  · intro ha
    obtain ⟨x,hx,h⟩ := lift_color hv hvs hc y ha
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩,h⟩

lemma choices_inj (hc : c ∈ L v) (y : Y) :
    Set.InjOn (fun x : P => x.val.val v) ↑(fiber (reduce hc : P → Y) y) := by
  intro x hx z hz he
  refine Subtype.ext (Subtype.ext (funext fun j => ?_))
  by_cases hj : j = v
  · subst j; exact he
  exact ((reduce_eq hc x y).mp (mem_filter.mp hx).2 j hj).trans
    ((reduce_eq hc z y).mp (mem_filter.mp hz).2 j hj).symm

omit [Fintype V] [DecidableEq V] in
lemma unique_neighbor (ha : Leaf.Thin G s e v) (hi : i ∈ sectorNeighbors G s e v) :
    sectorNeighbors G s e v = {i} := by
  have h : (sectorNeighbors G s e v).card ≤ 1 := by
    simpa [Leaf.Thin, sectorNeighbors, filter_filter] using ha
  ext j
  rw [mem_singleton]
  exact ⟨fun hj => card_le_one.mp h _ hj _ hi, fun he => he.symm ▸ hi⟩

lemma leaf_choices (hl : T ⊆ residual G L s σ v) (ha : Leaf.Thin G s e v)
    (hi : i ∈ sectorNeighbors G s e v) (y : Y) :
    choices y = T.erase (y.val.val i) := by
  rw [choices, unique_neighbor ha hi, image_singleton, inter_eq_right.mpr hl]
  ext j
  simp [and_comm]

theorem card_reduce (hv : e v = none) (hvs : v ∈ s) (hc : c ∈ L v)
    (_hT : T.card = 3) (_hr : 0 < localSpare G L s σ T e v)
    (hcase : sectorNeighbors G s e v = ∅ ∨ (T ⊆ residual G L s σ v ∧ Leaf.Thin G s e v))
    (y : Y) :
    ((fiber (reduce hc : P → Y) y).card : ℝ) = localSpare G L s σ T e v := by
  rw [← card_image_of_injOn (choices_inj hc y), choices_image hv hvs hc, localSpare_live hv]
  by_cases hn : sectorNeighbors G s e v = ∅
  · simp [choices,hn]
  obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr hn
  obtain ⟨hl,ha⟩ := hcase.resolve_left hn
  have he : Function.update e v (some c) i = none := by
    rw [Function.update_of_ne (mem_filter.mp hi).2.1.ne.symm]
    exact (mem_filter.mp hi).2.2
  have hy : y.val.val i ∈ T := (live_of_key he y).2
  rw [leaf_choices hl ha hi, card_erase_of_mem hy, unique_neighbor ha hi,
    inter_eq_right.mpr hl, _hT]
  norm_num

theorem sum_reduce_zero (hv : e v = none) (hvs : v ∈ s) (hc : c ∈ L v)
    (hT : T.card = 3) (hl : T ⊆ residual G L s σ v) (ha : Leaf.Thin G s e v)
    (hi : i ∈ sectorNeighbors G s e v) {p : Finset ℕ} (hp : p ⊆ T) (hpc : p.card = 2)
    (y : Y) (hy : y.val.val i ∈ p) :
    ∑ x ∈ fiber (reduce hc : P → Y) y, (if x.val.val v ∈ p then 1 else (-1 : ℝ)) = 0 := by
  let f := fun a : ℕ => if a ∈ p then 1 else (-1 : ℝ)
  have h := sum_image (f := f) (choices_inj hc y)
  rw [choices_image hv hvs hc, leaf_choices hl ha hi] at h
  rw [← h]
  let A := T.erase (y.val.val i)
  have hA : A.card = 2 := by rw [card_erase_of_mem (hp hy), hT]
  have he : A.filter (· ∈ p) = p.erase (y.val.val i) := by
    ext a
    simp [A, and_assoc]
    tauto_set
  have hf (a : ℕ) : f a = 2 * (if a ∈ p then 1 else 0) - 1 := by
    by_cases h : a ∈ p <;> norm_num [f,h]
  change ∑ a ∈ A, f a = 0
  simp_rw [hf]
  rw [sum_sub_distrib, ← mul_sum, ← sum_filter, he, sum_const, sum_const,
    card_erase_of_mem hy, hpc, hA]
  norm_num

end
end Endpoint.Palette.LeafEnergy
