import Endpoint.External.MeetingRoute

/-! # Reverse reconstruction on the actual paths

Given the visited state and the records, the earlier states of the route are
recovered. The route is the first path followed by the second path backwards
(`route_first`, `route_second`); the common part of the first path is
recovered from the second by flipping the tracked tree sites back
(`recover_common`); the meeting point, followed by the inverse replacements,
gives `z₁` (`recover_z₁`); and `x` is recovered from `X†`, the boundary and
its old bits (`recover_x`, `decode_x`). At the meeting point the users of the
pair are the users of `z₁` off the islands and at most two donor positions
per island (`meeting_users_card`), so they are visible to the reconstruction.
-/

open Finset ColoringFiveQuarters Endpoint.External.Donor

namespace Endpoint.External.Route

universe u

variable {W : Type u} [Fintype W] [DecidableEq W] {G : SimpleGraph W} [DecidableRel G.Adj]
  {q : ℕ}

/-- The sites coloured `a` or `b`. -/
def pairUsers (a b : ℕ) (y : W → ℕ) : Finset W := univ.filter fun w => y w = a ∨ y w = b

namespace MeetingData

variable {P : BlockPartition G q} {D : MeetingData P} {owner : W → Fin P.blocks}

/-- The route begins with the first path. -/
theorem route_first {k : ℕ} (hk : k ≤ D.clearList.length + D.commonLen) :
    D.route k = D.first k := by
  rw [MeetingData.route]
  exact walkConcat_left _ _ _ hk

/-- The route ends with the second path backwards. -/
theorem route_second (h : MeetingHyp D owner) {k : ℕ} (_hk : k ≤ D.commonLen) :
    D.route (D.clearList.length + D.commonLen + k) = D.second (D.commonLen - k) := by
  have hj : D.first (D.clearList.length + D.commonLen) =
      walkReverse D.second D.commonLen 0 := by
    rw [walkReverse_zero]
    exact meet h
  rw [MeetingData.route, walkConcat_right hj]
  rfl

/-- The end of the clearing phase is the start of the common part. -/
private lemma first_junction' (D : MeetingData P) :
    seqRecolor D.clearList D.clearColor D.x D.clearList.length = D.common 0 := by
  rw [MeetingData.common, walkConcat_zero, seqRecolor_zero, cleared_eq]
  rfl

/-- After clearing, the first path is the common part. -/
theorem first_eq_common (k : ℕ) : D.first (D.clearList.length + k) = D.common k := by
  rw [MeetingData.first]
  exact walkConcat_right (first_junction' D) k

/-- The common part is recovered from the second path. -/
theorem recover_common (k : ℕ) :
    pairFlip D.a D.b (tracked D.common D.T k) (D.second k) = D.common k := by
  exact first_of_second D.a D.b D.common D.T k

/-- Junction of the singleton phase with the compressions. -/
private lemma junc1 (h : MeetingHyp D owner) :
    seqRecolor D.singleList D.singleColor D.Xc D.singleList.length =
      walkConcat D.comp D.compLen (walkConcat (seqRecolor D.h1List D.h1Color D.z)
        D.h1List.length (donate D.islandSet D.a D.b D.pair D.z₁)) 0 := by
  rw [walkConcat_zero, seqRecolor_of_length_le _ _ _ le_rfl, h.comp_start]
  rfl

/-- Junction of the compressions with the moves of `H₁`. -/
private lemma junc2 (D : MeetingData P) :
    D.comp D.compLen = walkConcat (seqRecolor D.h1List D.h1Color D.z) D.h1List.length
        (donate D.islandSet D.a D.b D.pair D.z₁) 0 := by
  rw [walkConcat_zero, seqRecolor_zero]
  rfl

/-- Junction of the moves of `H₁` with the replacements. -/
private lemma junc3 (D : MeetingData P) :
    seqRecolor D.h1List D.h1Color D.z D.h1List.length =
      donate D.islandSet D.a D.b D.pair D.z₁ 0 := by
  rw [seqRecolor_of_length_le _ _ _ le_rfl, donate_zero]
  rfl

/-- The meeting point is the end of the replacements. -/
theorem common_last (h : MeetingHyp D owner) :
    D.common D.commonLen = donate D.islandSet D.a D.b D.pair D.z₁ D.islands := by
  rw [MeetingData.commonLen, MeetingData.common, walkConcat_right (junc1 h),
    walkConcat_right (junc2 D), walkConcat_right (junc3 D)]

/-- Undoing the replacements at the meeting point gives `z₁`. -/
theorem recover_z₁ (h : MeetingHyp D owner) :
    donate D.islandSet D.a D.b D.pair (D.common D.commonLen) D.islands = D.z₁ := by
  rw [common_last h]
  exact undo_donate h.donate _

/-- `x` is recovered from `X†`, the boundary and the old bits. -/
theorem recover_x (h : MeetingHyp D owner) :
    restore D.a D.b D.T D.clearList.toFinset (oldBit D.a D.x) D.dagger = D.x := by
  exact restore_opposite h.opp

/-- Two recorded routes with the same opposite lift, pair, tree, boundary
and old bits start at the same colouring. -/
theorem decode_x {D' : MeetingData P} {owner' : W → Fin P.blocks} (h : MeetingHyp D owner)
    (h' : MeetingHyp D' owner') (ha : D'.a = D.a) (hb : D'.b = D.b) (hT : D'.T = D.T)
    (hB : D'.clearList.toFinset = D.clearList.toFinset)
    (hold : ∀ v ∈ D.clearList.toFinset, oldBit D'.a D'.x v = oldBit D.a D.x v)
    (hdag : D'.dagger = D.dagger) : D'.x = D.x := by
  have e' := recover_x h'
  have e := recover_x h
  rw [← e', ← e, hdag, hB, hT, hb]
  funext v
  by_cases hv : v ∈ D.clearList.toFinset
  · rw [restore, restore, overwrite_of_mem hv, overwrite_of_mem hv, hold v hv, ha]
  · rw [restore, restore, overwrite_of_not_mem hv, overwrite_of_not_mem hv, ha]

/-- The replacement sends a colour into the pair only from the donor pair. -/
private lemma dsw_pair_of {a b : ℕ} {e : ℕ × ℕ}
    (hd : e.1 ≠ e.2 ∧ e.1 ≠ a ∧ e.1 ≠ b ∧ e.2 ≠ a ∧ e.2 ≠ b) {c : ℕ}
    (hc : donorSwap a b e c = a ∨ donorSwap a b e c = b) : c = e.1 ∨ c = e.2 := by
  obtain ⟨x, y⟩ := e
  obtain ⟨h1, h2, h3, h4, h5⟩ := hd
  simp only at h1 h2 h3 h4 h5 hc ⊢
  simp only [donorSwap, Equiv.swap_apply_def] at hc
  split_ifs at hc <;> omega

/-- The users of the pair at the meeting point. -/
theorem meeting_users (h : MeetingHyp D owner) :
    pairUsers D.a D.b (D.common D.commonLen) ⊆
      (pairUsers D.a D.b D.z₁ \ univ.biUnion D.islandSet) ∪
        univ.biUnion (fun i => (D.islandSet i).filter
          (fun v => D.z v = (D.pair i).1 ∨ D.z v = (D.pair i).2)) := by
  intro v hv
  simp only [pairUsers, mem_filter, mem_univ, true_and] at hv
  rw [common_last h] at hv
  simp only [mem_union, mem_sdiff, pairUsers, mem_filter, mem_univ, true_and, mem_biUnion]
  by_cases hY : ∃ i, v ∈ D.islandSet i
  · obtain ⟨i, hi⟩ := hY
    right
    refine ⟨i, hi, ?_⟩
    rw [donate_of_mem h.donate.disjoint _ _ _ _ i.isLt hi, h.donate.same i v hi] at hv
    exact dsw_pair_of (h.donate.distinct i) hv
  · left
    have hY' : ∀ i : Fin D.islands, (i : ℕ) < D.islands → v ∉ D.islandSet i :=
      fun i _ hi => hY ⟨i, hi⟩
    rw [donate_of_not_mem _ _ _ _ _ hY'] at hv
    exact ⟨hv, hY⟩

/-- With Test 1 every island contributes at most two donor positions. -/
theorem meeting_users_card (h : MeetingHyp D owner)
    (h1 : ∀ i, Test1 (D.islandSet i) D.z (D.pair i)) :
    (pairUsers D.a D.b (D.common D.commonLen)).card ≤
      (pairUsers D.a D.b D.z₁).card + 2 * D.islands := by
  refine (card_le_card (meeting_users h)).trans ((card_union_le _ _).trans ?_)
  have hA : (pairUsers D.a D.b D.z₁ \ univ.biUnion D.islandSet).card ≤
      (pairUsers D.a D.b D.z₁).card := card_le_card sdiff_subset
  have hB : (univ.biUnion (fun i => (D.islandSet i).filter
      (fun v => D.z v = (D.pair i).1 ∨ D.z v = (D.pair i).2))).card ≤ 2 * D.islands := by
    refine card_biUnion_le.trans ?_
    calc ∑ i, ((D.islandSet i).filter
          (fun v => D.z v = (D.pair i).1 ∨ D.z v = (D.pair i).2)).card
        ≤ ∑ _i : Fin D.islands, 2 := by
          refine sum_le_sum fun i _ => ?_
          rw [filter_or]
          have := h1 i
          unfold Test1 at this
          exact (card_union_le _ _).trans (by omega)
      _ = 2 * D.islands := by simp [mul_comm]
  omega

end MeetingData

end Endpoint.External.Route
