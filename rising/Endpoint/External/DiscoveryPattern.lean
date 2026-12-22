import Endpoint.External.DiscoveryTested
import Endpoint.External.DiscoveryReplay

/-! # Counting discovery patterns

The pattern (`Endpoint.Explore.Event` list) records the rooted ordered
discovery tree, the boundaries of the sibling groups and the type of each
successful stage with its bin index. Its binary word (`Event.word`) has
`m` end symbols, at most `3` type bits per successful stage, the unary
group sizes (`m - 1` bits in total) and the unary bin indices, whose
lengths `ℓ + 1 ≤ s_{iℓ}` sum to at most the number of hits, i.e. at most
`W - 1`. Hence the word is shorter than `6 W` (`pattern_word`), and at fixed
`W` there are at most `64^W` patterns (`pattern_count`); this is the bound
`C_1^{W+1}` of the paper with `C_1 = 64`.
-/

open Finset

namespace Endpoint.External.Discovery

open Endpoint.External.Fine Endpoint.Explore

variable {W : Type*} [Fintype W] [DecidableEq W]

namespace Explorer

variable {G : SimpleGraph W} [DecidableRel G.Adj] {q : ℕ} (E : Explorer G q)

/-- The bin index contribution `ℓ + 1` of a successful bin (zero for other stages). -/
private def patBinIdx {N : ℕ} (r : StageRec N W) : ℕ :=
  match r.stage with
  | Stage.bin ℓ => ℓ + 1
  | _ => 0

/-- At least one hit is needed for success. -/
private theorem pat_need_pos (β : Fin E.F.N ⊕ W) (σ : Stage) : 1 ≤ E.need β σ := by
  cases σ with
  | direct => simp [need]
  | large => simp [need]
  | bin ℓ => cases β <;> simp [need]

/-- The specification of a logged stage, by membership. -/
private theorem pat_log_mem (X : W → ℕ) (j : W) {r : StageRec E.F.N W} (hr : r ∈ E.log X j) :
    r.tested ⊆ E.testSet r.parent (E.usersIn X r.parent) r.stage ∧
    r.hits = r.tested.filter (E.IsUser X) ∧
    r.children = E.order.filter (fun γ => decide (∃ v ∈ r.hits, E.blk v = γ)) ∧
    E.need r.parent r.stage ≤ r.hits.card := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
  obtain ⟨h1, h2, h3, h4⟩ := E.log_spec X j k hk
  refine ⟨?_, h2, h3, h4⟩
  rw [h1]
  exact filter_subset _ _

/-- The bin index of a successful stage is at most its number of hits. -/
private theorem pat_bin_le_hits (X : W → ℕ) (j : W) {r : StageRec E.F.N W}
    (hr : r ∈ E.log X j) : patBinIdx r ≤ r.hits.card := by
  obtain ⟨h1, h2, -, h4⟩ := E.pat_log_mem X j hr
  rcases r with ⟨parent, stage, tested, hits, children⟩
  simp only at h1 h2 h4
  cases stage with
  | direct => exact Nat.zero_le _
  | large => exact Nat.zero_le _
  | bin ℓ =>
    cases parent with
    | inl i => exact (E.bin_card i ℓ hits.card h4).2
    | inr w =>
      exfalso
      have ht : tested = ∅ := subset_empty.mp h1
      have hh : hits = ∅ := by rw [h2, ht, filter_empty]
      have hn := E.pat_need_pos (Sum.inr w) (Stage.bin ℓ)
      rw [hh, card_empty] at h4
      omega

/-- Every successful stage has a child. -/
private theorem pat_children_pos (X : W → ℕ) (j : W) {r : StageRec E.F.N W}
    (hr : r ∈ E.log X j) : 1 ≤ r.children.length := by
  obtain ⟨-, -, h3, h4⟩ := E.pat_log_mem X j hr
  have h1 := E.pat_need_pos r.parent r.stage
  obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < r.hits.card)
  have hm : E.blk v ∈ r.children := by
    rw [h3, List.mem_filter]
    exact ⟨E.complete _, decide_eq_true ⟨v, hv, rfl⟩⟩
  exact List.length_pos_of_mem hm

/-- The length of a word is the sum of the lengths of the event codes. -/
private theorem pat_word_len (p : List Event) :
    (Event.word p).length = (p.map fun e => (Event.bits e).length).sum := by
  simp [Event.word, List.length_flatMap]

/-- The word length of a grouped pattern. -/
private theorem pat_word_groups {α γ : Type*} (F : List α) (h : α → List γ) (g : γ → Event) :
    (Event.word (F.flatMap fun β => (h β).map g ++ [Event.finish])).length =
      F.length + ((F.flatMap h).map fun r => (Event.bits (g r)).length).sum := by
  induction F with
  | nil => simp [Event.word]
  | cons a F ih =>
    rw [List.flatMap_cons, Event.word_append, List.length_append, ih, List.flatMap_cons,
      List.map_append, List.sum_append, pat_word_len, List.map_append, List.sum_append]
    simp [Event.bits, Function.comp_def]
    omega

/-- The code length of one successful stage. -/
private theorem pat_bits_le (σ : Stage) (c : ℕ) (hc : 1 ≤ c) (r : StageRec E.F.N W)
    (hσ : r.stage = σ) :
    (Event.bits (Event.add σ (c - 1))).length ≤ 4 * c + patBinIdx r := by
  cases σ with
  | direct => simp [Event.bits, Event.unary]; omega
  | large => simp [Event.bits, Event.unary]; omega
  | bin ℓ =>
    simp [Event.bits, Event.unary, patBinIdx, hσ]
    omega

/-- The successful bins have indices with `Σ (ℓ + 1) ≤ W - 1`. -/
theorem bin_index_sum (X : W → ℕ) {j : W} (hj : j ∈ E.core) (hX : E.IsUser X j) :
    ((E.log X j).map fun r => match r.stage with
      | Stage.bin ℓ => ℓ + 1
      | _ => 0).sum + 1 ≤ E.Wc X j := by
  have h1 := E.hits_sum X hj
  have h3 : 0 < (E.usersIn X (E.blk j)).card :=
    card_pos.mpr ⟨j, mem_filter.mpr ⟨(E.blk_mem hj).2, hX⟩⟩
  have h2 : ((E.log X j).map patBinIdx).sum ≤ ((E.log X j).map fun r => r.hits.card).sum :=
    List.sum_le_sum fun r hr => E.pat_bin_le_hits X j hr
  have h4 : ((E.log X j).map patBinIdx).sum = ((E.log X j).map fun r => match r.stage with
      | Stage.bin ℓ => ℓ + 1
      | _ => 0).sum := rfl
  omega

/-- The binary word of the pattern is shorter than `6 W`. -/
theorem pattern_word (X : W → ℕ) {j : W} (hj : j ∈ E.core) (hX : E.IsUser X j) :
    (Event.word (E.pattern X j)).length < 6 * E.Wc X j := by
  have hw : (Event.word (E.pattern X j)).length = (E.found X j).length +
      ((E.log X j).map fun r =>
        (Event.bits (Event.add r.stage (r.children.length - 1))).length).sum := by
    rw [E.events_eq X j, pat_word_groups, ← E.log_grouped X j]
  have hs : ((E.log X j).map fun r =>
        (Event.bits (Event.add r.stage (r.children.length - 1))).length).sum ≤
      ((E.log X j).map fun r => 4 * r.children.length + patBinIdx r).sum :=
    List.sum_le_sum fun r hr => pat_bits_le E r.stage _ (E.pat_children_pos X j hr) r rfl
  rw [List.sum_map_add, List.sum_map_mul_left] at hs
  have hf := congrArg List.length (E.found_eq X j)
  rw [List.length_cons, List.length_flatMap] at hf
  have hm : E.m X j = (E.found X j).length := List.toFinset_card_of_nodup (E.found_nodup X j)
  have hml := (E.m_le X hj hX).1
  have hb : ((E.log X j).map patBinIdx).sum + 1 ≤ E.Wc X j := E.bin_index_sum X hj hX
  omega

/-- At fixed `W = k` the pattern is recovered from its `6k`-bit code. -/
theorem pattern_code (X X' : W → ℕ) {j : W} (hj : j ∈ E.core) (hX : E.IsUser X j)
    (hX' : E.IsUser X' j) {k : ℕ} (hk : E.Wc X j = k) (hk' : E.Wc X' j = k)
    (h : Event.code k (E.pattern X j) = Event.code k (E.pattern X' j)) :
    E.pattern X j = E.pattern X' j := by
  have h1 := E.pattern_word X hj hX
  have h2 := E.pattern_word X' hj hX'
  rw [hk] at h1
  rw [hk'] at h2
  exact Event.code_cancel h1 h2 h

/-- At fixed `W = k` there are at most `64^k` patterns. -/
theorem pattern_count {j : W} (hj : j ∈ E.core) (k : ℕ) :
    (((E.marked j).filter fun X => E.Wc X j = k).image fun X => E.pattern X j).card ≤ 64 ^ k := by
  calc _ ≤ (univ : Finset (Fin (6 * k) → Bool)).card := by
        refine card_le_card_of_injOn (Event.code k) (fun _ _ => mem_coe.mpr (mem_univ _)) ?_
        intro p hp p' hp' he
        obtain ⟨X, hXm, rfl⟩ := mem_image.mp (mem_coe.mp hp)
        obtain ⟨X', hXm', rfl⟩ := mem_image.mp (mem_coe.mp hp')
        obtain ⟨hX1, hX2⟩ := mem_filter.mp hXm
        obtain ⟨hX1', hX2'⟩ := mem_filter.mp hXm'
        exact E.pattern_code X X' hj (mem_filter.mp hX1).2 (mem_filter.mp hX1').2 hX2 hX2' he
    _ = 64 ^ k := by
        rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_mul]
        norm_num

end Explorer

end Endpoint.External.Discovery
