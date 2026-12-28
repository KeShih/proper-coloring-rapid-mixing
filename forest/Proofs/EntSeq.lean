import Optimal.Cut

/-! The cost for a bounded palette. We count the ways to grow a set inside the
free sites by `k` successive adjacent sites. Each growth sequence uses `k`
sites, and is lost when any one of them is pinned. -/
set_option autoImplicit false
open Finset
noncomputable section
namespace Forest.Ent
open Optimal

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Free sites outside `T` that are adjacent to `T`. -/
def rim (s T : Finset V) : Finset V := s.filter fun i => i ∉ T ∧ ∃ t ∈ T, G.Adj t i

/-- Number of sequences of `k` distinct new sites of `s`, each adjacent to the
set grown so far from `T`. -/
def grow (s : Finset V) : ℕ → Finset V → ℕ
  | 0, _ => 1
  | k + 1, T => ∑ u ∈ rim G s T, grow s k (insert u T)

lemma rim_mono {s t : Finset V} (h : s ⊆ t) (T : Finset V) : rim G s T ⊆ rim G t T :=
  filter_subset_filter _ h

lemma grow_mono {s t : Finset V} (h : s ⊆ t) (k : ℕ) (T : Finset V) :
    grow G s k T ≤ grow G t k T := by
  induction k generalizing T with
  | zero => exact le_rfl
  | succ k ih =>
    exact (sum_le_sum fun u _ => ih (insert u T)).trans
      (sum_le_sum_of_subset (rim_mono G h T))

lemma card_rim_le (s T : Finset V) : (rim G s T).card ≤ T.card * G.maxDegree := by
  refine (card_le_card (t := T.biUnion fun t => G.neighborFinset t) ?_).trans
    (card_biUnion_le_card_mul _ _ _ fun t _ => ?_)
  · intro i hi
    obtain ⟨_, _, t, ht, hti⟩ := mem_filter.mp hi
    exact mem_biUnion.mpr ⟨t, ht, (G.mem_neighborFinset t i).mpr hti⟩
  · rw [G.card_neighborFinset_eq_degree]
    exact G.degree_le_maxDegree t

lemma grow_le (s : Finset V) (k : ℕ) (T : Finset V) :
    grow G s k T ≤ ((T.card + k) * G.maxDegree) ^ k := by
  induction k generalizing T with
  | zero => simp [grow]
  | succ k ih =>
    have h (u : V) : grow G s k (insert u T) ≤ ((T.card + (k + 1)) * G.maxDegree) ^ k := by
      refine (ih _).trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ ?_) k)
      have := card_insert_le u T
      omega
    calc
      _ ≤ (rim G s T).card * ((T.card + (k + 1)) * G.maxDegree) ^ k := by
        rw [← smul_eq_mul]
        exact sum_le_card_nsmul _ _ _ fun u _ => h u
      _ ≤ (T.card + (k + 1)) * G.maxDegree * ((T.card + (k + 1)) * G.maxDegree) ^ k :=
        Nat.mul_le_mul_right _ ((card_rim_le G s T).trans (Nat.mul_le_mul_right _ (by omega)))
      _ = _ := (pow_succ' _ _).symm

/-- Growth never gets stuck in a connected set with enough sites. -/
lemma grow_pos {s : Finset V} (hs : NoCut G s) (k : ℕ) {T : Finset V} (hT : T ⊆ s)
    (hne : T.Nonempty) (hk : T.card + k ≤ s.card) : 1 ≤ grow G s k T := by
  induction k generalizing T with
  | zero => exact le_rfl
  | succ k ih =>
    obtain ⟨i, hi, u, hu, hiu⟩ := hs T hT hne
      (sdiff_nonempty_of_card_lt_card (by omega))
    obtain ⟨hus, huT⟩ := mem_sdiff.mp hu
    have hmem : u ∈ rim G s T := mem_filter.mpr ⟨hus, huT, i, hi, hiu⟩
    refine (ih (insert_subset hus hT) (insert_nonempty _ _) ?_).trans
      (single_le_sum (f := fun u => grow G s k (insert u T)) (fun _ _ => Nat.zero_le _) hmem)
    rw [card_insert_of_notMem huT]
    omega

/-- Averaged over deletions outside `T`, a sequence of `k` new sites loses the
weight of all its sites. -/
lemma grow_drop {s : Finset V} {r : V → ℝ} {c : ℝ} (hr : ∀ i ∈ s, c ≤ r i) (k : ℕ)
    (T : Finset V) : ∑ i ∈ s \ T, r i * (grow G (s.erase i) k T : ℝ) ≤
      ((∑ i ∈ s \ T, r i) - c * k) * (grow G s k T : ℝ) := by
  induction k generalizing T with
  | zero => simp [grow]
  | succ k ih =>
    have hrim (i : V) : rim G (s.erase i) T = (rim G s T).erase i := by
      unfold rim
      rw [filter_erase]
    calc
      _ = ∑ i ∈ s \ T, ∑ u ∈ (rim G s T).erase i,
          r i * (grow G (s.erase i) k (insert u T) : ℝ) := by
        refine sum_congr rfl fun i _ => ?_
        rw [grow, hrim, Nat.cast_sum, mul_sum]
      _ = ∑ u ∈ rim G s T, ∑ i ∈ (s \ T).erase u,
          r i * (grow G (s.erase i) k (insert u T) : ℝ) := by
        refine sum_comm' fun i u => ?_
        simp only [mem_erase]
        tauto
      _ ≤ ∑ u ∈ rim G s T, ((∑ i ∈ s \ T, r i) - c * (k + 1 : ℕ)) *
          (grow G s k (insert u T) : ℝ) := by
        refine sum_le_sum fun u hu => ?_
        obtain ⟨hus, huT, -⟩ := mem_filter.mp hu
        have hset : (s \ T).erase u = s \ insert u T := by
          ext i; simp only [mem_erase, mem_sdiff, mem_insert]; tauto
        rw [hset]
        refine (ih _).trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
        rw [← hset, ← sum_erase_add (s \ T) r (mem_sdiff.mpr ⟨hus, huT⟩)]
        push_cast
        linarith [hr u hus]
      _ = _ := by rw [← mul_sum, grow, Nat.cast_sum]

/-- The cost `A(1 + N_j)`. -/
def seqCost (k : ℕ) (A : ℝ) (s : Finset V) (j : V) : ℝ := A * (1 + (grow G s k {j} : ℝ))

lemma seqCost_mono (k : ℕ) {A : ℝ} (hA : 0 ≤ A) {s t : Finset V} (h : s ⊆ t) (j : V) :
    seqCost G k A s j ≤ seqCost G k A t j :=
  mul_le_mul_of_nonneg_left (add_le_add_right (Nat.cast_le.mpr (grow_mono G h k {j})) 1) hA

lemma le_seqCost (k : ℕ) {A : ℝ} (hA : 0 ≤ A) (s : Finset V) (j : V) :
    A ≤ seqCost G k A s j :=
  le_mul_of_one_le_right hA (le_add_of_nonneg_right (Nat.cast_nonneg _))

lemma seqCost_le (k : ℕ) {A : ℝ} (hA : 0 ≤ A) (s : Finset V) (j : V) :
    seqCost G k A s j ≤ A * (1 + (((1 + k) * G.maxDegree : ℕ) : ℝ) ^ k) := by
  refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ 1) hA
  have := grow_le G s k {j}
  rw [card_singleton] at this
  exact_mod_cast this

/-- The deletion rule for `seqCost` on connected sets of more than `k` sites. -/
theorem seqCost_step {k : ℕ} {c A : ℝ} {s : Finset V} {r : V → ℝ} (hc : 0 < c)
    (hk : 2 ≤ c * k) (hA : 0 ≤ A) (hn : NoCut G s) (hs : k < s.card)
    (hr : ∀ i ∈ s, c ≤ r i) :
    1 < ∑ i ∈ s, r i ∧ ∀ j ∈ s, ∑ i ∈ s.erase j, r i * seqCost G k A (s.erase i) j ≤
      ((∑ i ∈ s, r i) - 1) * seqCost G k A s j := by
  have hR : c * s.card ≤ ∑ i ∈ s, r i := by
    calc
      _ = ∑ _i ∈ s, c := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ _ := sum_le_sum hr
  constructor
  · have : c * k ≤ c * s.card := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hs.le) hc.le
    linarith
  intro j hj
  have h1 : (1:ℝ) ≤ grow G s k {j} := by
    exact_mod_cast grow_pos G hn k (singleton_subset_iff.mpr hj) (singleton_nonempty j)
      (by rw [card_singleton]; omega)
  have hdrop := grow_drop G hr k {j}
  rw [sdiff_singleton_eq_erase] at hdrop
  have hsum := sum_erase_add s r hj
  have hrj : 0 ≤ r j := hc.le.trans (hr j hj)
  have he : ∑ i ∈ s.erase j, r i * seqCost G k A (s.erase i) j =
      A * ((∑ i ∈ s.erase j, r i) + ∑ i ∈ s.erase j, r i * (grow G (s.erase i) k {j} : ℝ)) := by
    rw [mul_add, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold seqCost
    ring
  rw [he, ← hsum, seqCost, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ hA
  set N : ℝ := (grow G s k {j} : ℝ)
  have h2 : 2 * N ≤ c * k * N := mul_le_mul_of_nonneg_right hk (by linarith)
  nlinarith [mul_nonneg hrj (show 0 ≤ N by linarith)]

end Forest.Ent
