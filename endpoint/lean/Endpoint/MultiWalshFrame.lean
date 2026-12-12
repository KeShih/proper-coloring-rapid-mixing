import Endpoint.MultiWalsh
import Endpoint.BitProjection

/-! # The singleton projection on multigraph deletion fibers -/

open Finset ColoringFiveQuarters Endpoint.Pinning Endpoint.Forest
open scoped Classical

namespace Endpoint.Multi

noncomputable section

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
  (M : Multi V) (L : V → Finset C) (σ : V → C) (v : V)

/-- Restrictions of legal states to the surviving vertices. -/
def deleted : Finset ({i : V // i ≠ v} → C) :=
  (Ω M.support L).image fun x i => x i.val

def project (x : ↥(Ω M.support L)) : ↥(M.deleted L v) :=
  ⟨fun i => x.val i.val,mem_image.mpr ⟨x.val,x.property,rfl⟩⟩

lemma project_eq (x y : ↥(Ω M.support L)) :
    M.project L v x = M.project L v y ↔ ∀ i, i ≠ v → x.val i = y.val i := by
  rw [Subtype.ext_iff]
  exact ⟨fun h i hi => congrFun h ⟨i,hi⟩,fun h => funext fun i => h i i.property⟩

lemma project_surjective : Function.Surjective (M.project L v) := by
  intro y
  obtain ⟨x,hx,he⟩ := mem_image.mp y.property
  exact ⟨⟨x,hx⟩,Subtype.ext he⟩

private lemma marked_projection {I S D : Type*} [Fintype I] [DecidableEq I]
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

private def src {M : Multi V} {L : V → Finset C} {σ : V → C}
    (p : M.Move L σ) : ↥(Ω M.support L) := lift p.1 p.2.2

private def dst {M : Multi V} {L : V → Finset C} {σ : V → C}
    (p : M.Move L σ) : ↥(Ω M.support L) := lift p.1 (Walsh.turn p.2.1 p.2.2)

private def siteMoves (x : ↥(Ω M.support L)) : Finset (M.Move L σ) :=
  univ.filter fun p => p.2.1.val.val = {v} ∧ src p = x

private lemma projection_sum (x : ↥(Ω M.support L)) (f : ↥(Ω M.support L) → ℝ) :
    (∑ k : M.Mode L σ with {v} ∈ M.trees L σ k,
      M.rows L σ k x * coeff (M.rows L σ) f k) =
    ∑ p ∈ M.siteMoves L σ v x, (f (src p) - f (dst p)) / 2 := by
  rw [sum_filter,Fintype.sum_sigma,siteMoves,sum_filter]
  conv_rhs => rw [Fintype.sum_sigma]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_filter,Fintype.sum_prod_type]
  refine (marked_projection (lift j) f (M.name L σ j) {v} x).trans ?_
  rw [sum_filter]
  refine sum_congr rfl fun D _ => ?_
  change (if D.val.val = {v} then _ else _) = _
  by_cases hd : D.val.val = {v}
  · simp only [hd,true_and,if_true]
    rfl
  · simp [hd]

private lemma singleton_inversion (x y : ↥(Ω M.support L)) (hne : y ≠ x)
    (h : ∀ i, i ≠ v → y.val i = x.val i) :
    (x.val,y.val) ∈ M.inversions L σ ∧ changed univ x.val y.val = {v} := by
  have hn : x.val v ≠ y.val v := by
    intro he
    apply hne
    exact Subtype.ext (funext fun i => if hi : i = v then hi.symm ▸ he.symm else h i hi)
  have hd : changed univ x.val y.val = {v} := by
    ext i
    by_cases hi : i = v
    · simp [changed,hi,hn]
    · simp [changed,hi,h i hi]
  have hp (z : ↥(Ω M.support L)) : z.val ∈ pinned M.support L univ σ :=
    mem_filter.mpr ⟨z.property, fun i hi => (hi (mem_univ _)).elim⟩
  refine ⟨mem_filter.mpr ⟨mem_inversions.mpr ⟨⟨hp x,hp y⟩,?_⟩,?_⟩,hd⟩
  · change TreeFlip M.support univ x.val y.val
    unfold TreeFlip
    rw [hd]
    exact ⟨by rw [coe_singleton]; exact SimpleGraph.IsTree.of_subsingleton,by simp⟩
  · change M.simpleOn (changed univ x.val y.val)
    simp [simpleOn,hd,M.loopless]

variable {Y : Type*} [DecidableEq Y]

private lemma sum_siteMoves (π : ↥(Ω M.support L) → Y)
    (hπ : ∀ x y, π x = π y ↔ ∀ i, i ≠ v → x.val i = y.val i)
    (f : ↥(Ω M.support L) → ℝ) (j : Y) (x : ↥(Ω M.support L)) (hx : x ∈ fiber π j) :
    (∑ p ∈ M.siteMoves L σ v x, (f (src p) - f (dst p)) / 2) =
    ∑ y ∈ (fiber π j).erase x, (f x - f y) / 2 := by
  have hj := (mem_filter.mp hx).2
  refine sum_bij (fun p _ => dst p) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hd,hs⟩ := (mem_filter.mp hp).2
    have hc : changed univ (src p).val (dst p).val = {v} := (edge_changed p).trans hd
    rw [hs] at hc
    refine mem_erase.mpr ⟨?_,mem_filter.mpr ⟨mem_univ _,Eq.trans ((hπ _ _).mpr ?_) hj⟩⟩
    · intro h
      rw [h] at hc
      simp [changed] at hc
    · intro i hi
      have h : i ∉ changed univ x.val (dst p).val := by simp [hc,hi]
      exact (not_ne_iff.mp (fun hn => h (mem_filter.mpr ⟨mem_univ _,hn⟩))).symm
  · intro p hp q hq he
    have hs := (mem_filter.mp hp).2.2.trans (mem_filter.mp hq).2.2.symm
    exact edge_inj (Prod.ext (congrArg Subtype.val hs) (congrArg Subtype.val he))
  · intro y hy
    obtain ⟨hne,hf⟩ := mem_erase.mp hy
    obtain ⟨he,hd⟩ := M.singleton_inversion L σ v x y hne
      ((hπ _ _).mp ((mem_filter.mp hf).2.trans hj.symm))
    obtain ⟨p,hp⟩ := edge_surj he
    have hc := edge_changed p
    rw [hp] at hc
    exact ⟨p,mem_filter.mpr ⟨mem_univ _,hc.symm.trans hd,Subtype.ext (congrArg Prod.fst hp)⟩,
      Subtype.ext (congrArg Prod.snd hp)⟩
  · intro p hp
    rw [(mem_filter.mp hp).2.2]

/-- The fast rows give the complete graph Laplacian divided by two for
any projection whose fibers fix exactly the other vertices. -/
theorem singletonFrame_of (π : ↥(Ω M.support L) → Y)
    (hπ : ∀ x y, π x = π y ↔ ∀ i, i ≠ v → x.val i = y.val i)
    (b : M.Mode L σ → ℝ) (hb : ∀ k, b k = 0 ↔ {v} ∈ M.trees L σ k) :
    SingletonFrame (M.rows L σ) b π := by
  intro f j x hx
  calc
    _ = (∑ k : M.Mode L σ with {v} ∈ M.trees L σ k,
        M.rows L σ k x * coeff (M.rows L σ) f k) := by
      rw [sum_filter]
      unfold total
      refine sum_congr rfl fun k _ => ?_
      have hc : coeff (fast (M.rows L σ) b) f k =
          if b k = 0 then coeff (M.rows L σ) f k else 0 := by
        by_cases hk : b k = 0 <;> simp [coeff,fast,hk]
      rw [hc,fast]
      simp only [← hb k]
      split
      · rfl
      · exact mul_zero _
    _ = ∑ y ∈ (fiber π j).erase x, (f x - f y) / 2 := by
      rw [M.projection_sum,M.sum_siteMoves L σ v π hπ f j x hx]
    _ = _ := by
      rw [sum_erase_eq_sub hx,sub_self,zero_div,sub_zero,← sum_div,sum_sub_distrib,
        sum_const,nsmul_eq_mul]

/-- Singleton frame for the actual multigraph deletion state space. -/
theorem singletonFrame (b : M.Mode L σ → ℝ)
    (hb : ∀ k, b k = 0 ↔ {v} ∈ M.trees L σ k) :
    SingletonFrame (M.rows L σ) b (M.project L v) :=
  M.singletonFrame_of L σ v (M.project L v) (M.project_eq L v) b hb

end
end Endpoint.Multi
