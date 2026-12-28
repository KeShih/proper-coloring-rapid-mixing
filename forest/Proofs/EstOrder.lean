import Proofs.EstTight

/-!
# Est: the breadth-first order on a hard component

Lemma 11.2 computes the one-blank count `P_C` as a product over the vertices of
`C` ordered **by nonincreasing distance from the blank**, the factor at `i`
being its number of later neighbours.  This file builds that order and isolates
the only property the counting argument uses:

* `hardOrder s r` enumerates the hard reachability class `cls s r` without
  repetition, by nonincreasing `lvl` (the hard-graph distance from `r`);
* `hardOrder_last`: `r` is its final entry;
* `hardOrder_escape`: every entry other than the last has a hard neighbour
  **strictly later** in the list.

`hardOrder_escape` is what makes the greedy extension towards `r` work: when the
vertices are coloured in this order, each vertex still has an uncoloured hard
neighbour, so a tight list always has a free colour left.

Distances are built from the balls `ball s r k` instead of a walk length, which
keeps everything inside `Finset` and avoids a graph-theoretic import.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Est
open Forest Forest.Estimator

/-! ## Balls in the hard graph -/

/-- The set of vertices reachable from `r` by at most `k` hard edges. -/
def ball (s : Estimator.Setup) (r : Fin s.g.n) : ℕ → Finset (Fin s.g.n)
  | 0 => {r}
  | k + 1 => ball s r k ∪ (ball s r k).biUnion (hardNbr s)

theorem ball_zero (s : Estimator.Setup) (r : Fin s.g.n) : ball s r 0 = {r} := rfl

theorem ball_succ (s : Estimator.Setup) (r : Fin s.g.n) (k : ℕ) :
    ball s r (k + 1) = ball s r k ∪ (ball s r k).biUnion (hardNbr s) := rfl

theorem mem_ball_zero (s : Estimator.Setup) (r : Fin s.g.n) : r ∈ ball s r 0 := by
  rw [ball_zero]; exact Finset.mem_singleton_self r

theorem ball_subset_succ (s : Estimator.Setup) (r : Fin s.g.n) (k : ℕ) :
    ball s r k ⊆ ball s r (k + 1) := by
  rw [ball_succ]; exact Finset.subset_union_left

theorem ball_mono (s : Estimator.Setup) (r : Fin s.g.n) {k l : ℕ} (h : k ≤ l) :
    ball s r k ⊆ ball s r l := by
  induction l with
  | zero => rw [Nat.le_zero.mp h]
  | succ m ih =>
    rcases Nat.lt_or_ge k (m + 1) with hk | hk
    · exact (ih (Nat.lt_succ_iff.mp hk)).trans (ball_subset_succ s r m)
    · rw [Nat.le_antisymm h hk]

/-- Every ball sits inside the hard reachability class. -/
theorem ball_subset_cls (s : Estimator.Setup) (r : Fin s.g.n) (k : ℕ) :
    ball s r k ⊆ cls s r := by
  induction k with
  | zero =>
    intro v hv
    rw [ball_zero, Finset.mem_singleton] at hv
    subst hv
    exact mem_cls_self s _
  | succ m ih =>
    intro v hv
    rw [ball_succ, Finset.mem_union] at hv
    rcases hv with hv | hv
    · exact ih hv
    · obtain ⟨u, hu, hvu⟩ := Finset.mem_biUnion.mp hv
      have h1 : Relation.ReflTransGen (adjacent s.hardEdges) r u := mem_cls.mp (ih hu)
      exact mem_cls.mpr (h1.tail (mem_hardNbr.mp hvu))

/-- Conversely every member of the class lies in some ball. -/
theorem exists_mem_ball (s : Estimator.Setup) {r v : Fin s.g.n} (h : v ∈ cls s r) :
    ∃ k, v ∈ ball s r k := by
  have h' : Relation.ReflTransGen (adjacent s.hardEdges) r v := mem_cls.mp h
  clear h
  induction h' with
  | refl => exact ⟨0, mem_ball_zero s r⟩
  | @tail b c _ hbc ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k + 1, ?_⟩
    rw [ball_succ, Finset.mem_union]
    exact Or.inr (Finset.mem_biUnion.mpr ⟨b, hk, mem_hardNbr.mpr hbc⟩)

/-! ## Levels -/

/-- The hard-graph distance from `r`, and `0` off the component of `r`. -/
def lvl (s : Estimator.Setup) (r v : Fin s.g.n) : ℕ :=
  if h : ∃ k, v ∈ ball s r k then Nat.find h else 0

theorem lvl_mem (s : Estimator.Setup) {r v : Fin s.g.n} (h : v ∈ cls s r) :
    v ∈ ball s r (lvl s r v) := by
  have he := exists_mem_ball s h
  rw [lvl, dif_pos he]
  exact Nat.find_spec he

theorem lvl_le (s : Estimator.Setup) {r v : Fin s.g.n} {k : ℕ} (hk : v ∈ ball s r k) :
    lvl s r v ≤ k := by
  have he : ∃ k, v ∈ ball s r k := ⟨k, hk⟩
  rw [lvl, dif_pos he]
  exact Nat.find_le hk

theorem not_mem_ball_lt (s : Estimator.Setup) {r v : Fin s.g.n} {k : ℕ}
    (hk : k < lvl s r v) : v ∉ ball s r k := fun h => absurd (lvl_le s h) (by omega)

theorem lvl_self (s : Estimator.Setup) (r : Fin s.g.n) : lvl s r r = 0 :=
  Nat.le_zero.mp (lvl_le s (mem_ball_zero s r))

theorem eq_of_lvl_eq_zero (s : Estimator.Setup) {r v : Fin s.g.n} (h : v ∈ cls s r)
    (h0 : lvl s r v = 0) : v = r := by
  have := lvl_mem s h
  rw [h0, ball_zero, Finset.mem_singleton] at this
  exact this

/-- **One step towards the blank.**  Any vertex of the component other than `r`
has a hard neighbour one level closer to `r`. -/
theorem exists_hardNbr_lvl_lt (s : Estimator.Setup) {r v : Fin s.g.n}
    (hv : v ∈ cls s r) (hne : v ≠ r) :
    ∃ u ∈ hardNbr s v, lvl s r u < lvl s r v := by
  have h0 : lvl s r v ≠ 0 := fun h => hne (eq_of_lvl_eq_zero s hv h)
  obtain ⟨m, hm⟩ : ∃ m, lvl s r v = m + 1 := ⟨lvl s r v - 1, by omega⟩
  have hmem := lvl_mem s hv
  rw [hm, ball_succ, Finset.mem_union] at hmem
  rcases hmem with hmem | hmem
  · exact absurd hmem (not_mem_ball_lt s (by omega))
  · obtain ⟨u, hu, hvu⟩ := Finset.mem_biUnion.mp hmem
    refine ⟨u, mem_hardNbr.mpr (hard_adj_symm s (mem_hardNbr.mp hvu)), ?_⟩
    have := lvl_le s hu
    omega

/-! ## The order -/

/-- The vertices of the hard component of `r`, by nonincreasing distance from
`r`.  The blank `r` is last. -/
def hardOrder (s : Estimator.Setup) (r : Fin s.g.n) : List (Fin s.g.n) :=
  ((cls s r).sort (· ≤ ·)).mergeSort (fun a b => decide (lvl s r b ≤ lvl s r a))

theorem hardOrder_perm (s : Estimator.Setup) (r : Fin s.g.n) :
    List.Perm (hardOrder s r) ((cls s r).sort (· ≤ ·)) :=
  List.mergeSort_perm _ _

theorem mem_hardOrder (s : Estimator.Setup) {r v : Fin s.g.n} :
    v ∈ hardOrder s r ↔ v ∈ cls s r := by
  rw [(hardOrder_perm s r).mem_iff, Finset.mem_sort]

theorem hardOrder_nodup (s : Estimator.Setup) (r : Fin s.g.n) : (hardOrder s r).Nodup :=
  (hardOrder_perm s r).nodup_iff.mpr (Finset.sort_nodup _ _)

theorem hardOrder_length (s : Estimator.Setup) (r : Fin s.g.n) :
    (hardOrder s r).length = (cls s r).card := by
  rw [(hardOrder_perm s r).length_eq, Finset.length_sort]

theorem hardOrder_pairwise (s : Estimator.Setup) (r : Fin s.g.n) :
    (hardOrder s r).Pairwise (fun a b => lvl s r b ≤ lvl s r a) := by
  have htrans : ∀ a b c : Fin s.g.n,
      (decide (lvl s r b ≤ lvl s r a)) = true → (decide (lvl s r c ≤ lvl s r b)) = true →
        (decide (lvl s r c ≤ lvl s r a)) = true := by
    intro a b c h1 h2
    simp only [decide_eq_true_eq] at h1 h2 ⊢
    omega
  have htotal : ∀ a b : Fin s.g.n,
      ((decide (lvl s r b ≤ lvl s r a)) || (decide (lvl s r a ≤ lvl s r b))) = true := by
    intro a b
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega
  have h := List.pairwise_mergeSort htrans htotal ((cls s r).sort (· ≤ ·))
  refine h.imp ?_
  intro a b hab
  simpa using hab

/-- Levels are nonincreasing along the list. -/
theorem hardOrder_lvl_le (s : Estimator.Setup) (r : Fin s.g.n) {i j : ℕ}
    (hi : i < (hardOrder s r).length) (hj : j < (hardOrder s r).length) (hij : i < j) :
    lvl s r (hardOrder s r)[j] ≤ lvl s r (hardOrder s r)[i] :=
  List.pairwise_iff_getElem.mp (hardOrder_pairwise s r) i j hi hj hij

theorem hardOrder_mem_cls (s : Estimator.Setup) (r : Fin s.g.n) {i : ℕ}
    (hi : i < (hardOrder s r).length) : (hardOrder s r)[i] ∈ cls s r :=
  (mem_hardOrder s).mp (List.getElem_mem hi)

theorem hardOrder_length_pos (s : Estimator.Setup) (r : Fin s.g.n) :
    0 < (hardOrder s r).length := by
  rw [hardOrder_length]
  exact Finset.card_pos.mpr ⟨r, mem_cls_self s r⟩

/-- **The blank comes last.** -/
theorem hardOrder_last (s : Estimator.Setup) (r : Fin s.g.n) :
    (hardOrder s r)[(hardOrder s r).length - 1]'(by
      have := hardOrder_length_pos s r; omega) = r := by
  have hpos := hardOrder_length_pos s r
  obtain ⟨i, hi, hri⟩ := List.getElem_of_mem ((mem_hardOrder s).mpr (mem_cls_self s r))
  have hlast : i = (hardOrder s r).length - 1 := by
    by_contra hne
    have hlt : i < (hardOrder s r).length - 1 := by omega
    have hjlt : (hardOrder s r).length - 1 < (hardOrder s r).length := by omega
    have hle := hardOrder_lvl_le s r hi hjlt hlt
    rw [hri, lvl_self] at hle
    have h0 : lvl s r (hardOrder s r)[(hardOrder s r).length - 1] = 0 := Nat.le_zero.mp hle
    have heq : (hardOrder s r)[(hardOrder s r).length - 1] = r :=
      eq_of_lvl_eq_zero s (hardOrder_mem_cls s r hjlt) h0
    have : (hardOrder s r)[i] = (hardOrder s r)[(hardOrder s r).length - 1] := by
      rw [hri, heq]
    exact absurd ((hardOrder_nodup s r).getElem_inj_iff.mp this) (by omega)
  subst hlast
  exact hri

/-- **Every entry but the last has a hard neighbour further along the list.**
This is the only property of the order used by the counting argument. -/
theorem hardOrder_escape (s : Estimator.Setup) (r : Fin s.g.n) {i : ℕ}
    (hi : i < (hardOrder s r).length) (hne : (hardOrder s r)[i] ≠ r) :
    ∃ j, ∃ hj : j < (hardOrder s r).length, i < j ∧
      adjacent s.hardEdges (hardOrder s r)[i] (hardOrder s r)[j] := by
  obtain ⟨u, hu, hlt⟩ :=
    exists_hardNbr_lvl_lt s (hardOrder_mem_cls s r hi) hne
  have humem : u ∈ hardOrder s r :=
    (mem_hardOrder s).mpr (ball_subset_cls s r _ (lvl_mem s (by
      have : u ∈ hardNbr s (hardOrder s r)[i] := hu
      have hadj : adjacent s.hardEdges (hardOrder s r)[i] u := mem_hardNbr.mp this
      have hri : Relation.ReflTransGen (adjacent s.hardEdges) r (hardOrder s r)[i] :=
        mem_cls.mp (hardOrder_mem_cls s r hi)
      exact mem_cls.mpr (hri.tail hadj))))
  obtain ⟨j, hj, hju⟩ := List.getElem_of_mem humem
  refine ⟨j, hj, ?_, ?_⟩
  · rcases Nat.lt_trichotomy i j with h | h | h
    · exact h
    · subst h
      rw [hju] at hlt
      omega
    · have hle := hardOrder_lvl_le s r hj hi h
      rw [hju] at hle
      omega
  · rw [hju]
    exact mem_hardNbr.mp hu

/-! ## Prefixes and the factors of the product formula -/

/-- The `i`-th vertex of the order, with a harmless default. -/
def vtx (s : Estimator.Setup) (r : Fin s.g.n) (i : ℕ) : Fin s.g.n :=
  (hardOrder s r).getD i r

theorem vtx_eq (s : Estimator.Setup) (r : Fin s.g.n) {i : ℕ}
    (hi : i < (hardOrder s r).length) : vtx s r i = (hardOrder s r)[i] := by
  rw [vtx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

/-- The vertices strictly before position `i`. -/
def prefixSet (s : Estimator.Setup) (r : Fin s.g.n) (i : ℕ) : Finset (Fin s.g.n) :=
  ((hardOrder s r).take i).toFinset

theorem mem_prefixSet_iff (s : Estimator.Setup) (r : Fin s.g.n) (i : ℕ) (v : Fin s.g.n) :
    v ∈ prefixSet s r i ↔ v ∈ (hardOrder s r).take i := List.mem_toFinset

theorem prefixSet_zero (s : Estimator.Setup) (r : Fin s.g.n) : prefixSet s r 0 = ∅ := by
  simp [prefixSet]

/-- Nothing at position `i` or later has appeared yet. -/
theorem notMem_prefixSet (s : Estimator.Setup) (r : Fin s.g.n) {i j : ℕ}
    (hj : j < (hardOrder s r).length) (hij : i ≤ j) :
    (hardOrder s r)[j] ∉ prefixSet s r i := by
  intro hmem
  obtain ⟨m, hm, hmv⟩ := List.getElem_of_mem ((mem_prefixSet_iff s r i _).mp hmem)
  rw [List.length_take] at hm
  rw [List.getElem_take] at hmv
  have : m = j := (hardOrder_nodup s r).getElem_inj_iff.mp hmv
  omega

/-- Position `i` is added to the prefix at the next step. -/
theorem prefixSet_succ (s : Estimator.Setup) (r : Fin s.g.n) {i : ℕ}
    (hi : i < (hardOrder s r).length) :
    prefixSet s r (i + 1) = insert (hardOrder s r)[i] (prefixSet s r i) := by
  have hlist : (hardOrder s r).take (i + 1)
      = (hardOrder s r).take i ++ [(hardOrder s r)[i]] := List.take_succ_eq_append_getElem hi
  ext v
  rw [mem_prefixSet_iff, hlist, List.mem_append, Finset.mem_insert,
    mem_prefixSet_iff, List.mem_singleton]
  tauto

theorem hardOrder_toFinset (s : Estimator.Setup) (r : Fin s.g.n) :
    (hardOrder s r).toFinset = cls s r := by
  ext v
  rw [List.mem_toFinset, mem_hardOrder]

/-- A component is the reachability class of each of its members. -/
theorem cls_eq_of_mem (s : Estimator.Setup) {C : Finset (Fin s.g.n)}
    (hC : C ∈ components Finset.univ s.hardEdges) {r : Fin s.g.n} (hr : r ∈ C) :
    C = cls s r := by
  obtain ⟨i, rfl⟩ := exists_cls_of_mem_components s hC
  exact cls_eq_of_reach s (mem_cls.mp hr)

/-- The prefix just before the last position is the component with the blank
removed: exactly the index set of `partialCount`. -/
theorem prefixSet_last (s : Estimator.Setup) {C : Finset (Fin s.g.n)}
    (hC : C ∈ components Finset.univ s.hardEdges) {r : Fin s.g.n} (hr : r ∈ C) :
    prefixSet s r ((hardOrder s r).length - 1) = C.erase r := by
  have hpos := hardOrder_length_pos s r
  have hlt : (hardOrder s r).length - 1 < (hardOrder s r).length := by omega
  have hsplit : (hardOrder s r).take ((hardOrder s r).length - 1) ++ [r]
      = (hardOrder s r) := by
    have h := List.take_succ_eq_append_getElem hlt
    rw [hardOrder_last s r] at h
    have he : (hardOrder s r).length - 1 + 1 = (hardOrder s r).length := by omega
    rw [he, List.take_of_length_le (le_refl _)] at h
    exact h.symm
  have hcls : C = cls s r := cls_eq_of_mem s hC hr
  have hrNot : r ∉ prefixSet s r ((hardOrder s r).length - 1) := by
    have h := notMem_prefixSet s r hlt (le_refl _)
    rwa [hardOrder_last s r] at h
  ext v
  rw [Finset.mem_erase]
  constructor
  · intro hv
    refine ⟨?_, ?_⟩
    · rintro rfl
      exact hrNot hv
    · have h1 : v ∈ (hardOrder s r).take ((hardOrder s r).length - 1) ++ [r] :=
        List.mem_append_left _ ((mem_prefixSet_iff s r _ _).mp hv)
      rw [hsplit, mem_hardOrder, ← hcls] at h1
      exact h1
  · rintro ⟨hne, hvC⟩
    have h1 : v ∈ (hardOrder s r).take ((hardOrder s r).length - 1) ++ [r] := by
      rw [hsplit, mem_hardOrder, ← hcls]
      exact hvC
    rcases List.mem_append.mp h1 with h2 | h2
    · exact (mem_prefixSet_iff s r _ _).mpr h2
    · exact absurd (List.mem_singleton.mp h2) hne

/-- The hard neighbours of the `i`-th vertex that are still uncoloured, i.e.
the later neighbours `t_i` of Lemma 11.2. -/
def laterNbr (s : Estimator.Setup) (r : Fin s.g.n) (i : ℕ) : Finset (Fin s.g.n) :=
  hardNbr s (vtx s r i) \ prefixSet s r i

/-- The factor `t_i` of the product formula. -/
def later (s : Estimator.Setup) (r : Fin s.g.n) (i : ℕ) : ℕ := (laterNbr s r i).card

/-- Escape in the form the product formula needs: `t_i ≥ 1` away from the blank. -/
theorem one_le_later (s : Estimator.Setup) (r : Fin s.g.n) {i : ℕ}
    (hi : i < (hardOrder s r).length) (hne : (hardOrder s r)[i] ≠ r) :
    1 ≤ later s r i := by
  obtain ⟨j, hj, hij, hadj⟩ := hardOrder_escape s r hi hne
  refine Finset.card_pos.mpr ⟨(hardOrder s r)[j], ?_⟩
  refine Finset.mem_sdiff.mpr ⟨?_, notMem_prefixSet s r hj (le_of_lt hij)⟩
  rw [vtx_eq s r hi]
  exact mem_hardNbr.mpr hadj

/-- The later neighbours together with the earlier ones exhaust the hard
neighbourhood, so `t_i = d(i) - |earlier neighbours|`. -/
theorem later_add_earlier (s : Estimator.Setup) (r : Fin s.g.n) (i : ℕ) :
    later s r i + (hardNbr s (vtx s r i) ∩ prefixSet s r i).card
      = hardDeg s (vtx s r i) := by
  rw [later, laterNbr, hardDeg_eq, Finset.card_sdiff_add_card_inter]

end Forest.Est
