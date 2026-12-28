import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Finset.Max

/-!
# Linear-algebra core of Lemma 10.1 (a family of walks)

* `exists_graded_spanning`: from a finite family of vectors `row i` (indexed by `S`, graded by
  `len`) lying in a finite-dimensional subspace `W`, one can select `T ⊆ S` with
  `T.card ≤ finrank W` such that, for every level `ℓ`, the selected vectors of grade `≤ ℓ` span
  every vector of grade `≤ ℓ`.  The selection is the greedy one, processing indices in
  nondecreasing grade (realised here by induction on `S`, always adding an element of maximal
  grade last).
* `rowSpace C r`: the rows supported on `C`, vanishing at `r`, with a free right-hand side;
  `finrank_rowSpace_le` bounds its dimension by `C.card` when `r ∈ C`.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Est

/-! ## Part 1: graded greedy selection -/

/-- Core of the greedy selection: the selected set has cardinality at most the dimension of
its own span, and is graded-spanning. -/
theorem rk_graded_core {V : Type*} [AddCommGroup V] [Module ℚ V]
    {ι : Type*} [DecidableEq ι] (S : Finset ι) (len : ι → ℕ) (row : ι → V) :
    ∃ T ⊆ S, T.card ≤ Module.finrank ℚ (Submodule.span ℚ (row '' (↑T : Set ι))) ∧
      ∀ ℓ : ℕ, ∀ i ∈ S, len i ≤ ℓ →
        row i ∈ Submodule.span ℚ (row '' (↑(T.filter (fun j => len j ≤ ℓ)) : Set ι)) := by
  induction S using Finset.induction_on_max_value (f := len) with
  | empty =>
    refine ⟨∅, Finset.Subset.refl _, by simp, ?_⟩
    intro ℓ i hi
    exact absurd hi (Finset.notMem_empty i)
  | insert a s has hmax ih =>
    obtain ⟨T, hTs, hcard, hspan⟩ := ih
    by_cases ha : row a ∈ Submodule.span ℚ (row '' (↑T : Set ι))
    · -- `row a` is already spanned: keep `T`.
      refine ⟨T, hTs.trans (Finset.subset_insert _ _), hcard, ?_⟩
      intro ℓ i hi hiℓ
      rcases Finset.mem_insert.1 hi with hia | hi'
      · subst hia
        have hfilt : T.filter (fun j => len j ≤ ℓ) = T := by
          apply Finset.filter_true_of_mem
          intro j hj
          exact (hmax j (hTs hj)).trans hiℓ
        rw [hfilt]
        exact ha
      · exact hspan ℓ i hi' hiℓ
    · -- `row a` is new: add `a`.
      have haT : a ∉ T := fun h => ha (Submodule.subset_span (Set.mem_image_of_mem row h))
      refine ⟨insert a T, Finset.insert_subset_insert a hTs, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem haT]
        have hle : Submodule.span ℚ (row '' (↑T : Set ι)) ≤
            Submodule.span ℚ (row '' (↑(insert a T) : Set ι)) := by
          apply Submodule.span_mono
          apply Set.image_mono
          intro j hj
          exact Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_coe.1 hj))
        have hlt : Submodule.span ℚ (row '' (↑T : Set ι)) <
            Submodule.span ℚ (row '' (↑(insert a T) : Set ι)) := by
          refine lt_of_le_of_ne hle ?_
          intro heq
          apply ha
          rw [heq]
          exact Submodule.subset_span
            ⟨a, Finset.mem_coe.2 (Finset.mem_insert_self a T), rfl⟩
        have : FiniteDimensional ℚ (Submodule.span ℚ (row '' (↑(insert a T) : Set ι))) :=
          FiniteDimensional.span_of_finite ℚ ((insert a T).finite_toSet.image row)
        have := Submodule.finrank_lt_finrank_of_lt hlt
        omega
      · intro ℓ i hi hiℓ
        have hmono : Submodule.span ℚ (row '' (↑(T.filter (fun j => len j ≤ ℓ)) : Set ι)) ≤
            Submodule.span ℚ
              (row '' (↑((insert a T).filter (fun j => len j ≤ ℓ)) : Set ι)) := by
          apply Submodule.span_mono
          apply Set.image_mono
          intro j hj
          rw [Finset.mem_coe, Finset.mem_filter] at hj ⊢
          exact ⟨Finset.mem_insert_of_mem hj.1, hj.2⟩
        rcases Finset.mem_insert.1 hi with hia | hi'
        · subst hia
          apply Submodule.subset_span
          refine ⟨i, ?_, rfl⟩
          rw [Finset.mem_coe, Finset.mem_filter]
          exact ⟨Finset.mem_insert_self i T, hiℓ⟩
        · exact hmono (hspan ℓ i hi' hiℓ)

theorem exists_graded_spanning {V : Type*} [AddCommGroup V] [Module ℚ V]
    {ι : Type*} [DecidableEq ι] (S : Finset ι) (len : ι → ℕ) (row : ι → V)
    (W : Submodule ℚ V) [FiniteDimensional ℚ W] (hmem : ∀ i ∈ S, row i ∈ W) :
    ∃ T ⊆ S, T.card ≤ Module.finrank ℚ W ∧
      ∀ ℓ : ℕ, ∀ i ∈ S, len i ≤ ℓ →
        row i ∈ Submodule.span ℚ (row '' (↑(T.filter (fun j => len j ≤ ℓ)) : Set ι)) := by
  obtain ⟨T, hTS, hcard, hspan⟩ := rk_graded_core S len row
  refine ⟨T, hTS, hcard.trans ?_, hspan⟩
  apply Submodule.finrank_mono
  rw [Submodule.span_le]
  rintro _ ⟨j, hj, rfl⟩
  exact hmem j (hTS (Finset.mem_coe.1 hj))

/-! ## Part 2: the row space of a component -/

/-- Rows supported on `C` and vanishing at `r`, plus a free right-hand side. -/
def rowSpace {n : ℕ} (C : Finset (Fin n)) (r : Fin n) : Submodule ℚ ((Fin n → ℚ) × ℚ) where
  carrier := {p | p.1 r = 0 ∧ ∀ i, i ∉ C → p.1 i = 0}
  add_mem' := by
    rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    refine ⟨?_, fun i hi => ?_⟩
    · simp only [Prod.fst_add, Pi.add_apply, ha1, hb1, add_zero]
    · simp only [Prod.fst_add, Pi.add_apply, ha2 i hi, hb2 i hi, add_zero]
  zero_mem' := ⟨rfl, fun _ _ => rfl⟩
  smul_mem' := by
    rintro c a ⟨ha1, ha2⟩
    refine ⟨?_, fun i hi => ?_⟩
    · simp only [Prod.smul_fst, Pi.smul_apply, ha1, smul_zero]
    · simp only [Prod.smul_fst, Pi.smul_apply, ha2 i hi, smul_zero]

theorem mem_rowSpace {n : ℕ} {C : Finset (Fin n)} {r : Fin n} {p : (Fin n → ℚ) × ℚ} :
    p ∈ rowSpace C r ↔ p.1 r = 0 ∧ ∀ i, i ∉ C → p.1 i = 0 :=
  Iff.rfl

/-- `rowSpace C r` is finite-dimensional by instance search (ambient space is). -/
example {n : ℕ} (C : Finset (Fin n)) (r : Fin n) : FiniteDimensional ℚ (rowSpace C r) :=
  inferInstance

/-- Restriction of a row to the coordinates in `C.erase r`, keeping the right-hand side. -/
def rk_restrict {n : ℕ} (C : Finset (Fin n)) (r : Fin n) :
    rowSpace C r →ₗ[ℚ] ((↥(C.erase r)) → ℚ) × ℚ where
  toFun p := (fun i => (p : (Fin n → ℚ) × ℚ).1 i, (p : (Fin n → ℚ) × ℚ).2)
  map_add' := by
    intro p q
    rfl
  map_smul' := by
    intro c p
    rfl

theorem rk_restrict_injective {n : ℕ} (C : Finset (Fin n)) (r : Fin n) :
    Function.Injective (rk_restrict C r) := by
  intro p q hpq
  have h1 : ∀ i : ↥(C.erase r), (p : (Fin n → ℚ) × ℚ).1 i = (q : (Fin n → ℚ) × ℚ).1 i :=
    fun i => congrFun (congrArg (fun x : ((↥(C.erase r)) → ℚ) × ℚ => x.1) hpq) i
  have h2 : (p : (Fin n → ℚ) × ℚ).2 = (q : (Fin n → ℚ) × ℚ).2 :=
    congrArg (fun x : ((↥(C.erase r)) → ℚ) × ℚ => x.2) hpq
  have hp := mem_rowSpace.1 p.2
  have hq := mem_rowSpace.1 q.2
  apply Subtype.ext
  apply Prod.ext
  · funext i
    by_cases hir : i = r
    · subst hir
      rw [hp.1, hq.1]
    · by_cases hiC : i ∈ C
      · exact h1 ⟨i, Finset.mem_erase.2 ⟨hir, hiC⟩⟩
      · rw [hp.2 i hiC, hq.2 i hiC]
  · exact h2

theorem finrank_rowSpace_le {n : ℕ} {C : Finset (Fin n)} {r : Fin n} (hr : r ∈ C) :
    Module.finrank ℚ (rowSpace C r) ≤ C.card := by
  have h := LinearMap.finrank_le_finrank_of_injective (rk_restrict_injective C r)
  rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_self,
    Fintype.card_coe, Finset.card_erase_of_mem hr] at h
  have hpos := Finset.card_pos.2 ⟨r, hr⟩
  omega

theorem exists_graded_spanning_rowSpace {n : ℕ} {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (len : ι → ℕ) (row : ι → (Fin n → ℚ) × ℚ) {C : Finset (Fin n)} {r : Fin n} (hr : r ∈ C)
    (hmem : ∀ i ∈ S, row i ∈ rowSpace C r) :
    ∃ T ⊆ S, T.card ≤ C.card ∧
      ∀ ℓ : ℕ, ∀ i ∈ S, len i ≤ ℓ →
        row i ∈ Submodule.span ℚ (row '' (↑(T.filter (fun j => len j ≤ ℓ)) : Set ι)) := by
  obtain ⟨T, hTS, hcard, hspan⟩ := exists_graded_spanning S len row (rowSpace C r) hmem
  exact ⟨T, hTS, hcard.trans (finrank_rowSpace_le hr), hspan⟩

end Forest.Est
