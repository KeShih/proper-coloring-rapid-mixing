import Endpoint.External.CompressionDefs

/-! # The retention inequality `eq:retain`

Deleting the users outside a retained support one at a time, each deletion
starts with at least `128` prescribed users, so `ExactRelease` applies
(for users of `b` with the names exchanged). For the retained support `R(Z)`
this is `eq:retain`.
-/

open Finset ColoringFiveQuarters Endpoint.Release

namespace Endpoint.External.Compression

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
  {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset C}

theorem exact_comm (a b : C) (A B : Finset V) : exact G L b a B A = exact G L a b A B := by
  unfold exact
  ext x
  simp only [mem_filter]
  tauto

private lemma factor_nonneg {K : ℝ} (hK : 0 ≤ K) (v : V) : 0 ≤ K / (nondeg G v + 1) := by
  positivity

theorem releaseFactor_nonneg {K : ℝ} (hK : 0 ≤ K) (S : Finset V) : 0 ≤ releaseFactor G K S := by
  unfold releaseFactor
  exact prod_nonneg fun v _ => factor_nonneg hK v

private lemma retain_one_side {a b : C} {K : ℝ} (hK : 0 ≤ K) (ha : ExactRelease G L a b K)
    (A' B : Finset V) (h127 : 127 ≤ A'.card + B.card) :
    ∀ S : Finset V, Disjoint S A' →
      ((exact G L a b (A' ∪ S) B).card : ℝ) ≤ (exact G L a b A' B).card * releaseFactor G K S := by
  intro S
  induction S using Finset.induction_on with
  | empty => intro _; simp [releaseFactor]
  | @insert v S hv ih =>
    intro hdisj
    have hvA' : v ∉ A' := by
      intro h
      exact Finset.disjoint_left.mp hdisj (mem_insert_self v S) h
    have hdisj' : Disjoint S A' := Finset.disjoint_of_subset_left (subset_insert v S) hdisj
    have hvAS : v ∉ A' ∪ S := by simp [hvA', hv]
    have heq : A' ∪ insert v S = insert v (A' ∪ S) := by
      ext w; simp
    have hcard : 128 ≤ (insert v (A' ∪ S)).card + B.card := by
      rw [card_insert_of_notMem hvAS]
      have := card_le_card (subset_union_left (s₁ := A') (s₂ := S))
      omega
    have h1 := ha (insert v (A' ∪ S)) B v (mem_insert_self _ _) hcard
    rw [erase_insert hvAS] at h1
    rw [heq]
    have h2 := ih hdisj'
    have hf := factor_nonneg (G := G) hK v
    calc ((exact G L a b (insert v (A' ∪ S)) B).card : ℝ)
        ≤ K / (nondeg G v + 1) * (exact G L a b (A' ∪ S) B).card := h1
      _ ≤ K / (nondeg G v + 1) * ((exact G L a b A' B).card * releaseFactor G K S) :=
          mul_le_mul_of_nonneg_left h2 hf
      _ = (exact G L a b A' B).card * releaseFactor G K (insert v S) := by
          unfold releaseFactor
          rw [prod_insert hv]
          ring

private lemma retain_side {a b : C} {K : ℝ} (hK : 0 ≤ K) (ha : ExactRelease G L a b K)
    {A A' : Finset V} (B : Finset V) (hA : A' ⊆ A) (h127 : 127 ≤ A'.card + B.card) :
    ((exact G L a b A B).card : ℝ) ≤ (exact G L a b A' B).card * releaseFactor G K (A \ A') := by
  have h := retain_one_side hK ha A' B h127 (A \ A') sdiff_disjoint
  rwa [union_sdiff_of_subset hA] at h

/-- Retention for any retained subsupport with at least `127` users. -/
theorem retain_subset {a b : C} {K : ℝ} (hK : 0 ≤ K) (ha : ExactRelease G L a b K)
    (hb : ExactRelease G L b a K) {A B A' B' : Finset V} (hA : A' ⊆ A) (hB : B' ⊆ B)
    (h127 : 127 ≤ A'.card + B'.card) :
    ((exact G L a b A B).card : ℝ) ≤
      (exact G L a b A' B').card * releaseFactor G K (A \ A') * releaseFactor G K (B \ B') := by
  have hBc := card_le_card hB
  have h1 := retain_side hK ha B hA (by omega)
  have h2 := retain_side hK hb A' hB (by omega)
  rw [exact_comm (G := G) (L := L) a b A' B, exact_comm (G := G) (L := L) a b A' B'] at h2
  have hfA := releaseFactor_nonneg (G := G) hK (A \ A')
  have hfB := releaseFactor_nonneg (G := G) hK (B \ B')
  calc ((exact G L a b A B).card : ℝ)
      ≤ (exact G L a b A' B).card * releaseFactor G K (A \ A') := h1
    _ ≤ ((exact G L a b A' B').card * releaseFactor G K (B \ B')) * releaseFactor G K (A \ A') :=
        mul_le_mul_of_nonneg_right h2 hfA
    _ = _ := by ring

section Retained

variable [LinearOrder V]

private lemma classMin_spec (S : Finset V) (h : S.Nonempty) :
    classMin G S h ∈ S ∧ ∀ v ∈ S, rowKey G (classMin G S h) ≤ rowKey G v :=
  Classical.choose_spec (S.exists_min_image (rowKey G) h)

theorem classMin_mem (S : Finset V) (h : S.Nonempty) : classMin G S h ∈ S := by
  exact (classMin_spec S h).1

theorem classMin_le (S : Finset V) (h : S.Nonempty) {v : V} (hv : v ∈ S) :
    rowKey G (classMin G S h) ≤ rowKey G v := by
  exact (classMin_spec S h).2 v hv

theorem retainedA_subset (A B : Finset V) : retainedA G A B ⊆ A := by
  unfold retainedA
  exact inter_subset_left

theorem retainedB_subset (A B : Finset V) : retainedB G A B ⊆ B := by
  unfold retainedB
  exact inter_subset_left

private lemma minima_subset (A B : Finset V) : minima G A B ⊆ A ∪ B := by
  unfold minima
  apply union_subset_union
  · split_ifs with h
    · exact singleton_subset_iff.mpr (classMin_mem A h)
    · exact empty_subset _
  · split_ifs with h
    · exact singleton_subset_iff.mpr (classMin_mem B h)
    · exact empty_subset _

private lemma minima_card_le (A B : Finset V) : (minima G A B).card ≤ 2 := by
  unfold minima
  refine (card_union_le _ _).trans ?_
  have h1 : (if h : A.Nonempty then ({classMin G A h} : Finset V) else ∅).card ≤ 1 := by
    split_ifs <;> simp
  have h2 : (if h : B.Nonempty then ({classMin G B h} : Finset V) else ∅).card ≤ 1 := by
    split_ifs <;> simp
  omega

private lemma retainedSet_subset (A B : Finset V) : retainedSet G A B ⊆ A ∪ B := by
  unfold retainedSet
  apply union_subset (minima_subset A B)
  intro v hv
  rw [List.mem_toFinset] at hv
  have hv' := List.mem_of_mem_take hv
  rw [mem_sort] at hv'
  exact (mem_sdiff.mp hv').1

private lemma retainedSet_card (A B : Finset V) :
    (retainedSet G A B).card = min 127 (A ∪ B).card := by
  unfold retainedSet
  rw [card_union_of_disjoint]
  · rw [List.toFinset_card_of_nodup]
    · rw [List.length_take, length_sort, card_sdiff_of_subset (minima_subset A B)]
      have h1 := minima_card_le (G := G) A B
      have h2 := card_le_card (minima_subset (G := G) A B)
      omega
    · exact (List.take_sublist _ _).nodup (sort_nodup _ _)
  · rw [disjoint_right]
    intro v hv hm
    rw [List.mem_toFinset] at hv
    have hv' := List.mem_of_mem_take hv
    rw [mem_sort] at hv'
    exact (mem_sdiff.mp hv').2 hm

/-- `R(Z)` has `min(127, |Z|)` users. -/
theorem retained_card {A B : Finset V} (hAB : Disjoint A B) :
    (retainedA G A B).card + (retainedB G A B).card = min 127 (A.card + B.card) := by
  unfold retainedA retainedB
  rw [← card_union_of_disjoint (Disjoint.mono inter_subset_left inter_subset_left hAB),
    ← union_inter_distrib_right, inter_eq_right.mpr (retainedSet_subset A B),
    retainedSet_card, card_union_of_disjoint hAB]

/-- The class minima are retained. -/
theorem minA_retained {A : Finset V} (B : Finset V) (h : A.Nonempty) :
    classMin G A h ∈ retainedA G A B := by
  unfold retainedA retainedSet minima
  refine mem_inter.mpr ⟨classMin_mem A h, ?_⟩
  apply mem_union_left
  apply mem_union_left
  simp [h]

theorem minB_retained (A : Finset V) {B : Finset V} (h : B.Nonempty) :
    classMin G B h ∈ retainedB G A B := by
  unfold retainedB retainedSet minima
  refine mem_inter.mpr ⟨classMin_mem B h, ?_⟩
  apply mem_union_left
  apply mem_union_right
  simp [h]

/-- Equation `eq:retain`. -/
theorem retain {a b : C} {K : ℝ} (hK : 0 ≤ K) (ha : ExactRelease G L a b K)
    (hb : ExactRelease G L b a K) {A B : Finset V} (hAB : Disjoint A B) :
    ((exact G L a b A B).card : ℝ) ≤
      (exact G L a b (retainedA G A B) (retainedB G A B)).card *
        releaseFactor G K (A \ retainedA G A B) * releaseFactor G K (B \ retainedB G A B) := by
  have hc := retained_card (G := G) hAB
  by_cases h : 127 ≤ A.card + B.card
  · exact retain_subset hK ha hb (retainedA_subset A B) (retainedB_subset A B) (by omega)
  · have hA := card_le_card (retainedA_subset (G := G) A B)
    have hB := card_le_card (retainedB_subset (G := G) A B)
    have eA : retainedA G A B = A :=
      eq_of_subset_of_card_le (retainedA_subset A B) (by omega)
    have eB : retainedB G A B = B :=
      eq_of_subset_of_card_le (retainedB_subset A B) (by omega)
    rw [eA, eB, sdiff_self, sdiff_self]
    simp [releaseFactor]

end Retained

end Endpoint.External.Compression
