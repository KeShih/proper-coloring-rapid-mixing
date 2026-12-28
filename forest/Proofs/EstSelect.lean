import Proofs.EstMedian

/-!
# Est: the median selects a majority window

The purely combinatorial half of the median-of-batches argument of
Proposition 11.3: if more than half of the `2·halfBatches+1` batch values lie
in a window `[a, b]`, then so does `median`.  Nothing probabilistic is used —
this is the deterministic step that turns a per-batch guarantee into a
guarantee for the reported value.

* `le_of_count_lower`, `le_of_count_upper`: in a sorted list of length `2m+1`,
  the entry at position `m` is above (below) every bound met by at least `m+1`
  entries;
* `median_between`: the same statement for `Estimator.Setup.median`.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Est
open Forest Forest.Estimator

/-! ### Sorted lists. -/

/-- In a sorted list, every entry of the prefix through position `m` is at most
the entry at position `m`. -/
theorem take_le_of_sorted {L : List ℚ} (hs : L.Pairwise (· ≤ ·)) {m : ℕ} {v : ℚ}
    (hmlt : m < L.length) (hm : L[m] = v) {x : ℚ} (hx : x ∈ L.take (m + 1)) : x ≤ v := by
  obtain ⟨i, hi, hix⟩ := List.getElem_of_mem hx
  rw [List.length_take] at hi
  have hiL : i < L.length := by omega
  have him : i ≤ m := by omega
  rw [List.getElem_take] at hix
  rcases lt_or_eq_of_le him with hlt | heq
  · have := (List.pairwise_iff_getElem.mp hs) i m hiL hmlt hlt
    rw [hm] at this
    rw [← hix]
    exact this
  · rw [← hix, ← hm]
    simp [heq]

/-- In a sorted list, every entry of the suffix from position `m` is at least
the entry at position `m`. -/
theorem drop_ge_of_sorted {L : List ℚ} (hs : L.Pairwise (· ≤ ·)) {m : ℕ} {v : ℚ}
    (hmlt : m < L.length) (hm : L[m] = v) {x : ℚ} (hx : x ∈ L.drop m) : v ≤ x := by
  obtain ⟨i, hi, hix⟩ := List.getElem_of_mem hx
  rw [List.length_drop] at hi
  have hiL : m + i < L.length := by omega
  rw [List.getElem_drop] at hix
  rcases Nat.eq_zero_or_pos i with h0 | hpos
  · subst h0
    exact le_of_eq (hm.symm.trans hix)
  · have hlt : m < m + i := by omega
    have := (List.pairwise_iff_getElem.mp hs) m (m + i) hmlt hiL hlt
    rw [hm] at this
    rw [← hix]
    exact this

/-- If at least `m+1` entries of a sorted list of length `2m+1` are at least
`a`, then so is the entry at position `m`. -/
theorem le_of_count_lower {L : List ℚ} (hs : L.Pairwise (· ≤ ·)) {m : ℕ} {v a : ℚ}
    (hlen : L.length = 2 * m + 1) (hmlt : m < L.length) (hm : L[m] = v)
    (hcount : m + 1 ≤ (L.filter (fun x => decide (a ≤ x))).length) : a ≤ v := by
  by_contra hlt
  rw [not_le] at hlt
  have h1 : (L.take (m + 1)).filter (fun x => decide (a ≤ x)) = [] := by
    refine List.filter_eq_nil_iff.mpr ?_
    intro x hx
    have hxv := take_le_of_sorted hs hmlt hm hx
    simp only [decide_eq_true_eq]
    linarith
  have h2 : L.take (m + 1) ++ L.drop (m + 1) = L := List.take_append_drop _ _
  have h3 : (L.filter (fun x => decide (a ≤ x))).length
      = ((L.drop (m + 1)).filter (fun x => decide (a ≤ x))).length := by
    conv_lhs => rw [← h2]
    rw [List.filter_append, List.length_append, h1]
    simp
  have h4 : ((L.drop (m + 1)).filter (fun x => decide (a ≤ x))).length
      ≤ (L.drop (m + 1)).length := List.length_filter_le _ _
  have h5 : (L.drop (m + 1)).length = m := by rw [List.length_drop, hlen]; omega
  omega

/-- If at least `m+1` entries of a sorted list of length `2m+1` are at most
`b`, then so is the entry at position `m`. -/
theorem le_of_count_upper {L : List ℚ} (hs : L.Pairwise (· ≤ ·)) {m : ℕ} {v b : ℚ}
    (hlen : L.length = 2 * m + 1) (hmlt : m < L.length) (hm : L[m] = v)
    (hcount : m + 1 ≤ (L.filter (fun x => decide (x ≤ b))).length) : v ≤ b := by
  by_contra hlt
  rw [not_le] at hlt
  have h1 : (L.drop m).filter (fun x => decide (x ≤ b)) = [] := by
    refine List.filter_eq_nil_iff.mpr ?_
    intro x hx
    have hxv := drop_ge_of_sorted hs hmlt hm hx
    simp only [decide_eq_true_eq]
    linarith
  have h2 : L.take m ++ L.drop m = L := List.take_append_drop _ _
  have h3 : (L.filter (fun x => decide (x ≤ b))).length
      = ((L.take m).filter (fun x => decide (x ≤ b))).length := by
    conv_lhs => rw [← h2]
    rw [List.filter_append, List.length_append, h1]
    simp
  have h4 : ((L.take m).filter (fun x => decide (x ≤ b))).length ≤ (L.take m).length :=
    List.length_filter_le _ _
  have h5 : (L.take m).length = m := by rw [List.length_take, hlen]; omega
  omega

/-! ### The estimator's median. -/

/-- The list of batch values read off one tape. -/
def batchValues (s : Estimator.Setup) (w : Bit.Bits) : List ℚ :=
  (List.range (2 * s.halfBatches + 1)).map fun i => s.batchValue (w.drop (i * s.cap))

theorem batchValues_length (s : Estimator.Setup) (w : Bit.Bits) :
    (batchValues s w).length = 2 * s.halfBatches + 1 := by
  unfold batchValues
  simp

theorem median_eq_getElem (s : Estimator.Setup) (w : Bit.Bits) :
    s.median w = ((batchValues s w).mergeSort (fun a b => decide (a ≤ b)))[s.halfBatches]'(by
      have h := batchValues_length s w
      have hp := (List.mergeSort_perm (batchValues s w) (fun a b => decide (a ≤ b))).length_eq
      omega) := by
  simp only [Estimator.Setup.median, batchValues]
  rw [List.getElem?_eq_getElem]
  · simp
  · have h := batchValues_length s w
    have hp := (List.mergeSort_perm (batchValues s w) (fun a b => decide (a ≤ b))).length_eq
    unfold batchValues at h hp
    omega

/-- **Majority selection.**  If more than half of the batch values of a tape
lie in `[a, b]`, then the reported median does. -/
theorem median_between (s : Estimator.Setup) (w : Bit.Bits) (a b : ℚ)
    (hlo : s.halfBatches + 1
      ≤ ((batchValues s w).filter (fun x => decide (a ≤ x))).length)
    (hhi : s.halfBatches + 1
      ≤ ((batchValues s w).filter (fun x => decide (x ≤ b))).length) :
    a ≤ s.median w ∧ s.median w ≤ b := by
  set L := (batchValues s w).mergeSort (fun a b => decide (a ≤ b)) with hL
  have hperm : (batchValues s w).Perm L := (List.mergeSort_perm _ _).symm
  have hlen : L.length = 2 * s.halfBatches + 1 := by
    rw [← batchValues_length s w]
    exact hperm.length_eq.symm
  have hmlt : s.halfBatches < L.length := by omega
  have hs : L.Pairwise (· ≤ ·) := by
    rw [hL]
    exact List.pairwise_mergeSort' _ _
  have hlo' : s.halfBatches + 1 ≤ (L.filter (fun x => decide (a ≤ x))).length := by
    rw [← (hperm.filter (fun x => decide (a ≤ x))).length_eq]
    exact hlo
  have hhi' : s.halfBatches + 1 ≤ (L.filter (fun x => decide (x ≤ b))).length := by
    rw [← (hperm.filter (fun x => decide (x ≤ b))).length_eq]
    exact hhi
  have hmed : s.median w = L[s.halfBatches]'hmlt := by
    rw [median_eq_getElem s w]
  refine ⟨?_, ?_⟩
  · rw [hmed]
    exact le_of_count_lower hs hlen hmlt rfl hlo'
  · rw [hmed]
    exact le_of_count_upper hs hlen hmlt rfl hhi'

end Forest.Est
