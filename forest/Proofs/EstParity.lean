import Mathlib.Data.Nat.BitIndices
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Est

/-!
# A linear test for a blank (equation `eq:parity` of §10)

Pure arithmetic behind the parity test of `sec:repair`.  A blank at `v` with list `L_v` is
blocked exactly when the tokens at its `d_v ≤ ℓ_v` neighbours, encoded as powers of two,
sum to `∑_{a ∈ L_v} 2 ^ a`.  The manuscript's justification is counted in bits: the
right-hand side has `ℓ_v` ones in binary, the left-hand side adds `d_v` powers of two, and
every carry can only decrease the number of ones, so equality forces the required
bijection.

The bit count is `pc` (popcount), realised as the length of `Nat.bitIndices`.  Nothing
about graphs or colourings appears here.
-/

/-- The number of ones in the binary expansion. -/
def pc (n : ℕ) : ℕ := (Nat.bitIndices n).length

@[simp] theorem pc_zero : pc 0 = 0 := by simp [pc]

@[simp] theorem pc_two_mul (j : ℕ) : pc (2 * j) = pc j := by
  simp [pc]

@[simp] theorem pc_two_mul_add_one (j : ℕ) : pc (2 * j + 1) = pc j + 1 := by
  simp [pc]

@[simp] theorem pc_two_pow (a : ℕ) : pc (2 ^ a) = 1 := by
  simp [pc]

/-- Every natural number is of the form `2 * j` or `2 * j + 1`. -/
theorem two_mul_or_two_mul_add_one (m : ℕ) :
    (∃ j, m = 2 * j) ∨ (∃ j, m = 2 * j + 1) := by
  have h : m % 2 = 0 ∨ m % 2 = 1 := by omega
  rcases h with h | h
  · exact Or.inl ⟨m / 2, by omega⟩
  · exact Or.inr ⟨m / 2, by omega⟩

/-- Adding one raises the bit count by at most one. -/
theorem pc_one_add_le (m : ℕ) : pc (1 + m) ≤ pc m + 1 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases two_mul_or_two_mul_add_one m with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · have h1 : pc (1 + 2 * j) = pc j + 1 := by
        rw [show 1 + 2 * j = 2 * j + 1 by omega, pc_two_mul_add_one]
      have h2 : pc (2 * j) = pc j := pc_two_mul j
      omega
    · have h1 : pc (1 + (2 * j + 1)) = pc (1 + j) := by
        rw [show 1 + (2 * j + 1) = 2 * (1 + j) by omega, pc_two_mul]
      have h2 : pc (2 * j + 1) = pc j + 1 := pc_two_mul_add_one j
      have h3 : pc (1 + j) ≤ pc j + 1 := ih j (by omega)
      omega

/-- **A carry never raises the count.**  Adding a single power of two raises the number of
binary ones by at most one. -/
theorem pc_two_pow_add_le (a m : ℕ) : pc (2 ^ a + m) ≤ pc m + 1 := by
  induction a generalizing m with
  | zero => simpa using pc_one_add_le m
  | succ a ih =>
    rcases two_mul_or_two_mul_add_one m with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · have h1 : pc (2 ^ (a + 1) + 2 * j) = pc (2 ^ a + j) := by
        rw [show 2 ^ (a + 1) + 2 * j = 2 * (2 ^ a + j) by rw [pow_succ]; omega, pc_two_mul]
      have h2 : pc (2 * j) = pc j := pc_two_mul j
      have h3 := ih j
      omega
    · have h1 : pc (2 ^ (a + 1) + (2 * j + 1)) = pc (2 ^ a + j) + 1 := by
        rw [show 2 ^ (a + 1) + (2 * j + 1) = 2 * (2 ^ a + j) + 1 by rw [pow_succ]; omega,
          pc_two_mul_add_one]
      have h2 : pc (2 * j + 1) = pc j + 1 := pc_two_mul_add_one j
      have h3 := ih j
      omega

/-- **A representation of length `k` forces `pc ≤ k`.** -/
theorem pc_sum_le (l : List ℕ) : pc ((l.map fun a => 2 ^ a).sum) ≤ l.length := by
  induction l with
  | nil => simp [pc]
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    exact le_trans (pc_two_pow_add_le a _) (by omega)

/-- The `Finset` form of `pc_sum_le`: a sum of `#N` powers of two has at most `#N` ones. -/
theorem pc_sum_le_card {ι : Type*} (N : Finset ι) (t : ι → ℕ) :
    pc (∑ j ∈ N, 2 ^ t j) ≤ N.card := by
  induction N using Finset.cons_induction with
  | empty => simp [pc]
  | cons a s ha ih =>
    rw [Finset.sum_cons ha, Finset.card_cons ha]
    exact le_trans (pc_two_pow_add_le (t a) _) (by omega)

/-! ### Binary uniqueness

`Finset.sort` is not available from the two imports above, so the sorted list of elements of
a `Finset ℕ` is built here from `List.insertionSort` applied to `Finset.toList`. -/

/-- The strictly increasing list of elements of a finite set of naturals. -/
def srt (A : Finset ℕ) : List ℕ := List.insertionSort (· ≤ ·) A.toList

theorem srt_perm (A : Finset ℕ) : (srt A).Perm A.toList := List.perm_insertionSort _ _

theorem mem_srt {a : ℕ} {A : Finset ℕ} : a ∈ srt A ↔ a ∈ A := by
  rw [srt, List.mem_insertionSort, Finset.mem_toList]

theorem srt_nodup (A : Finset ℕ) : (srt A).Nodup :=
  (srt_perm A).nodup_iff.2 (Finset.nodup_toList A)

theorem srt_sortedLT (A : Finset ℕ) : (srt A).SortedLT :=
  (List.pairwise_insertionSort (α := ℕ) (· ≤ ·) A.toList).sortedLE.sortedLT_of_nodup
    (srt_nodup A)

theorem length_srt (A : Finset ℕ) : (srt A).length = A.card := by
  rw [srt, List.length_insertionSort, Finset.length_toList]

theorem srt_toFinset (A : Finset ℕ) : (srt A).toFinset = A :=
  Finset.ext fun a => by rw [List.mem_toFinset, mem_srt]

/-- A `Finset` sum is the sum over the list of its elements. -/
theorem sum_eq_toList_sum (A : Finset ℕ) (f : ℕ → ℕ) :
    ∑ a ∈ A, f a = (A.toList.map f).sum := by
  rw [Finset.sum_eq_multiset_sum, ← Finset.coe_toList A]
  rfl

/-- A `Finset` sum is the sum over the sorted list of its elements. -/
theorem sum_eq_srt_sum (A : Finset ℕ) (f : ℕ → ℕ) :
    ∑ a ∈ A, f a = ((srt A).map f).sum := by
  rw [sum_eq_toList_sum A f]
  exact (List.Perm.sum_eq ((srt_perm A).map f)).symm

/-- The set bits of `∑ a ∈ A, 2 ^ a` are exactly the elements of `A`, in increasing order. -/
theorem bitIndices_sum_two_pow (A : Finset ℕ) :
    (∑ a ∈ A, 2 ^ a).bitIndices = srt A := by
  rw [sum_eq_srt_sum A fun a => 2 ^ a]
  exact Nat.bitIndices_sum_map_two_pow (srt_sortedLT A)

/-- **Binary uniqueness, count form.** -/
theorem pc_sum_finset (A : Finset ℕ) : pc (∑ a ∈ A, 2 ^ a) = A.card := by
  rw [pc, bitIndices_sum_two_pow A, length_srt]

/-- **Binary uniqueness, injectivity form.** -/
theorem sum_two_pow_injective {A B : Finset ℕ} (h : ∑ a ∈ A, 2 ^ a = ∑ b ∈ B, 2 ^ b) :
    A = B := by
  have hsrt : srt A = srt B := by
    rw [← bitIndices_sum_two_pow A, ← bitIndices_sum_two_pow B, h]
  calc A = (srt A).toFinset := (srt_toFinset A).symm
    _ = (srt B).toFinset := by rw [hsrt]
    _ = B := srt_toFinset B

/-- **The parity test** (equation `eq:parity`).  If at most `#L_v` tokens `t j`, encoded as
powers of two, sum to `∑ a ∈ L_v, 2 ^ a`, then the tokens are pairwise distinct and exhaust
`L_v`. -/
theorem injOn_and_image_of_sum_two_pow {ι : Type*} (N : Finset ι) (t : ι → ℕ) (Lv : Finset ℕ)
    (hcard : N.card ≤ Lv.card) (hsum : ∑ j ∈ N, 2 ^ t j = ∑ a ∈ Lv, 2 ^ a) :
    Set.InjOn t N ∧ N.image t = Lv := by
  have hle : pc (∑ j ∈ N, 2 ^ t j) ≤ N.card := pc_sum_le_card N t
  have heq : pc (∑ j ∈ N, 2 ^ t j) = Lv.card := by
    rw [hsum]; exact pc_sum_finset Lv
  have hcard' : N.card = Lv.card := le_antisymm hcard (by omega)
  have hinj : Set.InjOn t N := by
    intro i hi i' hi' hti
    by_contra hne
    have hiN : i ∈ N := Finset.mem_coe.1 hi
    have hi'N : i' ∈ N := Finset.mem_coe.1 hi'
    have hi'e : i' ∈ N.erase i := Finset.mem_erase.2 ⟨fun h => hne h.symm, hi'N⟩
    set u : ι → ℕ := fun j => if j = i' then t j + 1 else t j with hudef
    have hui' : u i' = t i' + 1 := by simp [hudef]
    have hu : ∑ j ∈ N.erase i, 2 ^ u j
        = 2 ^ (t i' + 1) + ∑ j ∈ (N.erase i).erase i', 2 ^ t j := by
      rw [← Finset.add_sum_erase (N.erase i) (fun j => 2 ^ u j) hi'e, hui']
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hji : j ≠ i' := (Finset.mem_erase.1 hj).1
      simp [hudef, hji]
    have ht : ∑ j ∈ N, 2 ^ t j
        = 2 ^ t i + (2 ^ t i' + ∑ j ∈ (N.erase i).erase i', 2 ^ t j) := by
      rw [← Finset.add_sum_erase N (fun j => 2 ^ t j) hiN,
        ← Finset.add_sum_erase (N.erase i) (fun j => 2 ^ t j) hi'e]
    have hpow : 2 ^ (t i' + 1) = 2 ^ t i + 2 ^ t i' := by
      rw [pow_succ, hti]; omega
    have hkey : ∑ j ∈ N.erase i, 2 ^ u j = ∑ j ∈ N, 2 ^ t j := by
      rw [hu, ht, hpow]; omega
    have hbound : pc (∑ j ∈ N, 2 ^ t j) ≤ (N.erase i).card := by
      rw [← hkey]; exact pc_sum_le_card (N.erase i) u
    rw [Finset.card_erase_of_mem hiN] at hbound
    have hN1 : 1 ≤ N.card := Finset.card_pos.2 ⟨i, hiN⟩
    omega
  refine ⟨hinj, ?_⟩
  have himg : ∑ a ∈ N.image t, 2 ^ a = ∑ a ∈ Lv, 2 ^ a := by
    rw [Finset.sum_image hinj, hsum]
  exact sum_two_pow_injective himg

end Forest.Est
