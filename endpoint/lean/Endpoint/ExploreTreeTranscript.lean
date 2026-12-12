import Endpoint.ExploreTreeScheduleUnique

/-! # Recovering a discovery log from its transcript

The replies partition the discovered atoms other than the root. A test
occurs at most once, and it is successful exactly when its reply is
nonempty. All statements apply to partial as well as completed runs.
-/

namespace Endpoint.Explore.Search.Run

open Finset

variable {A T : Type*} [DecidableEq A] [DecidableEq T] {M : Search A T}
    {τ : Schedule A T} {V : Finset A} {a : A}
    {r : Log A T} {t : Transcript A T}

theorem found_eq (h : M.Run τ V a r t) :
    r.found = insert a (t.toFinset.biUnion Prod.snd) := by
  induction h with
  | root _ => simp [start]
  | step _ _ _ ih =>
    simp only [advance, List.toFinset_cons, biUnion_insert, ih, insert_union]
    rw [union_comm]

theorem seen_eq (h : M.Run τ V a r t) :
    r.seen = t.toFinset.image Prod.fst := by
  induction h with
  | root _ => simp [start]
  | step _ _ _ ih => simp [advance, ih]

theorem success_eq (h : M.Run τ V a r t) :
    r.success = (t.toFinset.filter fun e => e.2 ≠ ∅).image Prod.fst := by
  induction h with
  | root _ => simp [start]
  | @step r t _ _ p _ ih =>
    by_cases he : M.reply V r p = ∅ <;> simp [advance, ih, he, filter_insert]

theorem tasks_nodup (h : M.Run τ V a r t) : (t.map Prod.fst).Nodup := by
  induction h with
  | root _ => exact List.nodup_nil
  | @step r t hr hne p hp ih =>
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_,ih⟩
    intro hm
    obtain ⟨e,he,hp'⟩ := List.mem_map.mp hm
    apply (show Pending r p from hp ▸ (τ a t r hne).property).2
    rw [hr.seen_eq]
    exact mem_image.mpr ⟨e,List.mem_toFinset.mpr he,hp'⟩

theorem nodup (h : M.Run τ V a r t) : t.Nodup :=
  List.Nodup.of_map Prod.fst h.tasks_nodup

theorem reply_subset (h : M.Run τ V a r t)
    {e : (A × T) × Finset A} (he : e ∈ t) : e.2 ⊆ r.found := by
  rw [h.found_eq]
  exact fun _ hx => mem_insert_of_mem (mem_biUnion.mpr ⟨e,List.mem_toFinset.mpr he,hx⟩)

omit [DecidableEq T] in
private theorem new_reply (M : Search A T) (V : Finset A) (r : Log A T) (p : A × T) :
    Disjoint r.found (M.reply V r p) :=
  disjoint_left.mpr fun _ hx hm => (mem_sdiff.mp (M.reply_sub V r p hm)).2 hx

theorem root_not_reply (h : M.Run τ V a r t) : a ∉ t.toFinset.biUnion Prod.snd := by
  induction h with
  | root _ => simp
  | @step r t hr _ p _ ih =>
    rw [List.toFinset_cons, biUnion_insert, mem_union]
    exact not_or.mpr ⟨disjoint_left.mp (new_reply M V r p) (hr.reached.included M).1,ih⟩

theorem replies_disjoint (h : M.Run τ V a r t) :
    Set.PairwiseDisjoint (t.toFinset : Set ((A × T) × Finset A)) Prod.snd := by
  induction h with
  | root _ => simp
  | @step r t hr hne p hp ih =>
    have hnew := (List.nodup_cons.mp (Run.step hr hne hp).nodup).1
    rw [List.toFinset_cons, coe_insert, Set.pairwiseDisjoint_insert_of_notMem
      (by simpa using hnew)]
    refine ⟨ih,fun e he => ?_⟩
    exact (new_reply M V r p).symm.mono_right (hr.reply_subset (List.mem_toFinset.mp he))

/-- Every additive score splits into the individual group scores and
the contribution of the root. -/
theorem sum_replies {B : Type*} [AddCommMonoid B] (h : M.Run τ V a r t) (f : A → B) :
    (∑ e ∈ t.toFinset, ∑ i ∈ e.2, f i) + f a = ∑ i ∈ r.found, f i := by
  rw [h.found_eq, sum_insert h.root_not_reply, sum_biUnion h.replies_disjoint, add_comm]

theorem reply_card_finset (h : M.Run τ V a r t) :
    (∑ e ∈ t.toFinset, e.2.card) + 1 = r.found.card := by
  rw [h.found_eq, card_insert_of_notMem h.root_not_reply, card_biUnion h.replies_disjoint]

theorem reply_card (h : M.Run τ V a r t) :
    (t.map fun e => e.2.card).sum + 1 = r.found.card := by
  induction h with
  | root _ => simp [start]
  | @step r t _ _ p _ ih =>
    simp only [List.map_cons, List.sum_cons, advance, card_union_of_disjoint (new_reply M V r p)]
    rw [add_assoc, ih, add_comm]

end Endpoint.Explore.Search.Run
