import Endpoint.Sector
import Endpoint.BitProjection

/-! # The singleton frame inside a fixed palette exterior -/

open Finset ColoringFiveQuarters Endpoint.Pinning Endpoint.Forest
open scoped Classical

namespace Endpoint.Palette

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
  (s : Finset V) (σ : V → ℕ) (T : Finset ℕ) (e : V → Option ℕ) (v : V)

/-- Actual deletion states, represented by erasing the color at `v`. -/
def deleted : Finset (V → ℕ) :=
  (sector G L s σ T e).image (fun x => Function.update x.val v 0)

def project (x : ↥(sector G L s σ T e)) : ↥(deleted G L s σ T e v) :=
  ⟨Function.update x.val.val v 0,mem_image.mpr ⟨x.val,x.property,rfl⟩⟩

variable {G L s σ T e v}

lemma project_eq {x y : ↥(sector G L s σ T e)} :
    project G L s σ T e v x = project G L s σ T e v y ↔
      ∀ i, i ≠ v → x.val.val i = y.val.val i := by
  rw [Subtype.ext_iff]
  change Function.update _ v 0 = Function.update _ v 0 ↔ _
  constructor
  · intro h i hi
    simpa [hi] using congrFun h i
  · intro h
    funext i
    by_cases hi : i = v <;> simp [hi,h]

private lemma named_projection {I S D : Type*} [Fintype I] [DecidableEq I]
    [Fintype S] [DecidableEq S] [DecidableEq D] (lift : (I → Bool) → S)
    (f : S → ℝ) (name : I ↪ D) (d : D) (z : S) :
    (∑ M : Walsh.Mask I with d ∈ Walsh.marked name M,
      Walsh.extend lift M z * coeff (Walsh.extend lift) f M) =
    ∑ i with name i = d, ∑ x : I → Bool, if lift x = z then
      (f (lift x) - f (lift (Walsh.turn i x))) / 2 else 0 := by
  by_cases h : ∃ i, name i = d
  · obtain ⟨i,rfl⟩ := h
    have hn : (univ.filter fun j => name j = name i) = {i} := by ext; simp
    have hm : (univ.filter fun M : Walsh.Mask I => name i ∈ Walsh.marked name M) =
        (univ.filter fun M : Walsh.Mask I => M.val i = true) := by
      ext M; simp [Walsh.marked]
    rw [hn,sum_singleton,hm,Walsh.bit_projection]
  · have hn : (univ.filter fun j => name j = d) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun i hi => h ⟨i,(mem_filter.mp hi).2⟩
    rw [hn,sum_empty]
    refine sum_eq_zero fun M hM => ?_
    obtain ⟨i,_,hi⟩ := mem_map.mp (mem_filter.mp hM).2
    exact (h ⟨i,hi⟩).elim

private abbrev good (T : Finset ℕ) (e : V → Option ℕ) (j : Cube.J G L s σ) : Prop :=
  ({j.val.2.1,j.val.2.2} : Finset ℕ) ⊆ T ∧ extKey s T j.val.1 = e

private def source (p : Cube.Edge G L s σ) : ↥(pinned G L s σ) :=
  (B G L s σ).lift p.1 p.2.2

private def target (p : Cube.Edge G L s σ) : ↥(pinned G L s σ) :=
  (B G L s σ).lift p.1 (Cube.toggle p.2.2 p.2.1)

private def edges (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
    (s : Finset V) (σ : V → ℕ) (T : Finset ℕ) (e : V → Option ℕ)
    (v : V) (x : ↥(pinned G L s σ)) : Finset (Cube.Edge G L s σ) :=
  univ.filter fun p => good T e p.1 ∧ p.2.1.val = {v} ∧ source p = x

private lemma edge_projection (x : ↥(pinned G L s σ)) (f : ↥(pinned G L s σ) → ℝ)
    (T : Finset ℕ) (e : V → Option ℕ) (v : V) :
    (∑ k ∈ modes G L s σ T e with {v} ∈ Walsh.trees (B G L s σ) k,
      Walsh.rows (B G L s σ) k x * coeff (Walsh.rows (B G L s σ)) f k) =
    ∑ p ∈ edges G L s σ T e v x, (f (source p) - f (target p)) / 2 := by
  rw [sum_filter, modes, sum_filter, Fintype.sum_sigma, edges, sum_filter, Fintype.sum_sigma]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type]
  let W := B G L s σ
  let h := named_projection (W.lift j) f (W.name j) {v} x
  rw [sum_filter,sum_filter] at h
  change (∑ M : Walsh.Mask (Cube.I G L s σ j), if good T e j then
    (if {v} ∈ Walsh.marked (W.name j) M then
      Walsh.extend (W.lift j) M x * coeff (Walsh.extend (W.lift j)) f M else 0) else 0) = _
  by_cases hj : good T e j
  · simp only [iff_true_intro hj, true_and, if_true]
    refine h.trans ?_
    refine sum_congr rfl fun D _ => ?_
    change (if D.val = {v} then _ else _) = _
    by_cases hd : D.val = {v}
    · simp only [hd, true_and, if_true]
      rfl
    · simp [hd]
  · simp [hj]

private def zeroExt (h : ↥(sector G L s σ T e) → ℝ) (x : ↥(pinned G L s σ)) :=
  if hx : x ∈ sector G L s σ T e then h ⟨x,hx⟩ else 0

private lemma zeroExt_val (h : ↥(sector G L s σ T e) → ℝ) (x : ↥(sector G L s σ T e)) :
    zeroExt h x.val = h x := by simp [zeroExt,x.property]

private lemma coeff_sector (h : ↥(sector G L s σ T e) → ℝ) (k : ↥(modes G L s σ T e)) :
    coeff (psi G L s σ T e) h k = coeff (Walsh.rows (B G L s σ)) (zeroExt h) k.val := by
  unfold coeff
  rw [← sum_subset (subset_univ (sector G L s σ T e))
    (fun x _ hx => by simp [zeroExt,hx])]
  rw [← sum_coe_sort (sector G L s σ T e)]
  refine sum_congr rfl fun i _ => ?_
  rw [zeroExt_val]; rfl

private lemma edge_target {x : ↥(sector G L s σ T e)}
    {p : Cube.Edge G L s σ} (hp : p ∈ edges G L s σ T e v x.val) :
    target p ∈ sector G L s σ T e ∧ target p ≠ x.val ∧
      ∀ i, i ≠ v → (target p).val i = x.val.val i := by
  obtain ⟨⟨hT,he⟩,hd,hx⟩ := (mem_filter.mp hp).2
  have hc : changed s (source p).val (target p).val = {v} := (Cube.edge_changed p).trans hd
  rw [hx] at hc
  refine ⟨mem_sector.mpr ((orient_key (j := p.1) hT _).trans he),?_,?_⟩
  · intro h
    rw [h] at hc
    simp [changed] at hc
  · intro i hi
    by_cases his : i ∈ s
    · have hn : i ∉ changed s x.val.val (target p).val := by simp [hc,hi]
      exact (not_ne_iff.mp (fun h => hn (mem_filter.mpr ⟨his,h⟩))).symm
    · exact ((mem_filter.mp (target p).property).2 i his).trans
        ((mem_filter.mp x.val.property).2 i his).symm

lemma live_of_key (hv : e v = none) (x : ↥(sector G L s σ T e)) :
    v ∈ s ∧ x.val.val v ∈ T := by
  have h := (congrFun (mem_sector.mp x.property) v).trans hv
  simpa [extKey] using h

private lemma edge_exists (hv : e v = none) {x y : ↥(sector G L s σ T e)}
    (hy : y ≠ x) (hp : project G L s σ T e v y = project G L s σ T e v x) :
    ∃ p ∈ edges G L s σ T e v x.val, target p = y.val := by
  have hxy := project_eq.mp hp
  obtain ⟨hvs,hxT⟩ := live_of_key hv x
  have hyT := (live_of_key hv y).2
  have hn : x.val.val v ≠ y.val.val v := by
    intro he
    apply hy
    refine Subtype.ext (Subtype.ext (funext fun i => ?_))
    by_cases hi : i = v
    · rw [hi,he]
    · exact hxy i hi
  have hd : changed s x.val.val y.val.val = {v} := by
    ext i
    by_cases hi : i = v
    · simp [changed,hi,hvs,hn]
    · simp [changed,hi,hxy i hi]
  have he : (x.val.val,y.val.val) ∈ inversions G L s σ := by
    refine mem_inversions.mpr ⟨⟨x.val.property,y.val.property⟩,?_⟩
    change TreeFlip G s x.val.val y.val.val
    unfold TreeFlip
    rw [hd]
    exact ⟨by rw [coe_singleton]; exact SimpleGraph.IsTree.of_subsingleton,by simp⟩
  obtain ⟨p,he⟩ := Cube.edge_surj he
  have hs : source p = x.val := Subtype.ext (congrArg Prod.fst he)
  have ht : target p = y.val := Subtype.ext (congrArg Prod.snd he)
  have hd' := Cube.edge_changed p
  rw [he] at hd'
  have hd'' : p.2.1.val = {v} := hd'.symm.trans hd
  have hT : ({p.1.val.2.1,p.1.val.2.2} : Finset ℕ) ⊆ T := by
    have h := Cube.on_toggle p.2.2 p.2.1 (show v ∈ p.2.1.val by rw [hd'']; simp)
    rw [← hs] at hxT
    rw [← ht] at hyT
    change Cube.orient p.2.2 v ∈ T at hxT
    change Cube.orient (Cube.toggle p.2.2 p.2.1) v ∈ T at hyT
    rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rw [h₁] at hxT <;> rw [h₂] at hyT
    · exact insert_subset hxT (singleton_subset_iff.mpr hyT)
    · exact insert_subset hyT (singleton_subset_iff.mpr hxT)
  have hk : extKey s T (source p).val = e := by rw [hs]; exact mem_sector.mp x.property
  exact ⟨p,mem_filter.mpr ⟨mem_univ _,⟨hT,(orient_key (j := p.1) hT p.2.2).symm.trans hk⟩,
    hd'',hs⟩,ht⟩

private lemma edge_sum (hv : e v = none) (h : ↥(sector G L s σ T e) → ℝ)
    (x : ↥(sector G L s σ T e)) (j : ↥(deleted G L s σ T e v))
    (hx : x ∈ fiber (project G L s σ T e v) j) :
    (∑ p ∈ edges G L s σ T e v x.val, (zeroExt h (source p) - zeroExt h (target p)) / 2) =
    ∑ y ∈ (fiber (project G L s σ T e v) j).erase x, (h x - h y) / 2 := by
  let F : ∀ p ∈ edges G L s σ T e v x.val, ↥(sector G L s σ T e) :=
    fun p hp => ⟨target p,(edge_target hp).1⟩
  have hj := (mem_filter.mp hx).2
  refine sum_bij F ?_ ?_ ?_ ?_
  · intro p hp
    have h' := (edge_target hp).2
    refine mem_erase.mpr ⟨fun he => h'.1 (congrArg Subtype.val he),mem_filter.mpr
      ⟨mem_univ _,?_⟩⟩
    exact (project_eq.mpr h'.2).trans hj
  · intro p hp q hq he
    have h₁ : source p = source q :=
      (mem_filter.mp hp).2.2.2.trans (mem_filter.mp hq).2.2.2.symm
    have h₂ : target p = target q := congrArg Subtype.val he
    exact Cube.edge_inj (Prod.ext (congrArg Subtype.val h₁) (congrArg Subtype.val h₂))
  · intro y hy
    obtain ⟨hne,hy⟩ := mem_erase.mp hy
    obtain ⟨p,hp,he⟩ := edge_exists hv hne ((mem_filter.mp hy).2.trans hj.symm)
    exact ⟨p,hp,Subtype.ext he⟩
  · intro p hp
    rw [(mem_filter.mp hp).2.2.2,zeroExt_val,← zeroExt_val h (F p hp)]

/-- On a fixed exterior the fast singleton rows induce half the complete-graph
Laplacian on each deletion fiber. -/
theorem singletonFrame (hv : e v = none) (b : ↥(modes G L s σ T e) → ℝ)
    (hb : ∀ k, b k = 0 ↔ {v} ∈ Walsh.trees (B G L s σ) k.val) :
    SingletonFrame (psi G L s σ T e) b (project G L s σ T e v) := by
  intro h j x hx
  calc
    _ = (∑ k ∈ modes G L s σ T e with {v} ∈ Walsh.trees (B G L s σ) k,
        Walsh.rows (B G L s σ) k x.val * coeff (Walsh.rows (B G L s σ)) (zeroExt h) k) := by
      rw [sum_filter,← sum_coe_sort (modes G L s σ T e)]
      unfold total
      refine sum_congr rfl fun k _ => ?_
      have hc : coeff (fast (psi G L s σ T e) b) h k =
          if b k = 0 then coeff (psi G L s σ T e) h k else 0 := by
        by_cases hk : b k = 0 <;> simp [coeff,fast,hk]
      rw [hc,fast,coeff_sector]
      simp only [← hb k]
      split
      · rfl
      · exact mul_zero _
    _ = ∑ y ∈ (fiber (project G L s σ T e v) j).erase x, (h x - h y) / 2 := by
      rw [edge_projection,edge_sum hv h x j hx]
    _ = _ := by
      rw [sum_erase_eq_sub hx, sub_self, zero_div, sub_zero, ← sum_div,
        sum_sub_distrib, sum_const, nsmul_eq_mul]

end

end Endpoint.Palette
