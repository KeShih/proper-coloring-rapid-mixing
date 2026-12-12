import Endpoint.SpareTailSlotRaw

/-! # The exponential cost of prescribing one slot -/

open Finset ColoringFiveQuarters
open scoped Classical

noncomputable section

namespace Endpoint.History.Frame

open Reports ReportLaw Erasure

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  {c : ℝ}

/-- All positive tests of a report, including those on virtual slots. -/
def positiveSlots : Event V C → Finset V
  | some (.inr (.inr (_, _, P, _))) => P
  | _ => ∅

omit [Fintype C] [Fintype V] [DecidableEq C] in
theorem mem_positiveSlots (y : Index V C) (v : V) :
    v ∈ positiveSlots (some y) ↔ pins y v := by
  rcases y with _ | j | ⟨a,b,P,N⟩
  · simp [positiveSlots,pins,tests]
  · by_cases h : v = j <;> simp [positiveSlots,pins,tests,h]
  · by_cases h : v ∈ P
    · simp [positiveSlots,pins,tests,named,h]
    by_cases k : v ∈ N <;> simp [positiveSlots,pins,tests,named,h,k]

variable (s : Finset V) (x : V → Option C) (v : V)

private def entry (a : C) (b : Bool) (P N : Finset V) : ℝ :=
  mass s x (.inr (.inr (a,b,P,N))) *
    (if v ∈ P then Real.exp (c * P.card) else 0)

private lemma entry_spec {a : C} {b : Bool} {P N : Finset V}
    (h : entry (c := c) s x v a b P N ≠ 0) :
    x v = some a ∧ v ∈ P ∧ P ⊆ holders s x a ∧ N ⊆ nonholders s x a ∧
      sizeOK b P.card ∧
      entry (c := c) s x v a b P N = coeff b s.card P.card N.card * Real.exp (c * P.card) := by
  unfold entry mass at h
  have hv : v ∈ P := by by_contra hn; simp [hn] at h
  rw [if_pos hv] at h
  simp only [weight] at h
  by_cases ht : ∀ z, (tests (.inr (.inr (a,b,P,N))) z).check (x z) = true
  · rw [if_pos ht] at h
    by_cases hs : sizeOK b P.card ∧ P ⊆ s ∧ N ⊆ s ∧ Disjoint P N
    · obtain ⟨hk,hp,hn,hd⟩ := hs
      have hh : P ⊆ holders s x a := by
        intro z hz
        exact mem_filter.mpr ⟨hp hz,by simpa [tests,named,hz,Test.check] using ht z⟩
      refine ⟨(mem_filter.mp (hh hv)).2,hv,hh,?_,hk,?_⟩
      · intro z hz
        refine mem_filter.mpr ⟨hn hz,?_⟩
        have hnp := disjoint_left.mp hd.symm hz
        simpa [tests,named,hnp,hz,Test.check] using ht z
      · simp only [entry,mass,if_pos ht,weight,if_pos hv,
          if_pos (show sizeOK b P.card ∧ P ⊆ s ∧ N ⊆ s ∧ Disjoint P N from ⟨hk,hp,hn,hd⟩)]
    · simp [hs] at h
  · simp [ht] at h

private lemma entry_bound (a : C) (b : Bool) (R : Finset (Finset V))
    (hr : ∀ P, v ∈ P → P ⊆ holders s x a → sizeOK b P.card → P ∈ R) :
    (∑ P, ∑ N, entry (c := c) s x v a b P N) ≤
      ∑ P ∈ R, ∑ N ∈ (nonholders s x a).powerset,
        coeff b s.card P.card N.card * Real.exp (c * P.card) := by
  have hp : (∑ P, ∑ N, entry (c := c) s x v a b P N) =
      ∑ P ∈ R, ∑ N ∈ (nonholders s x a).powerset, entry (c := c) s x v a b P N := by
    rw [sum_subset (subset_univ R) (f := fun P => ∑ N ∈ (nonholders s x a).powerset,
      entry (c := c) s x v a b P N) (by
        intro P _ hP
        refine sum_eq_zero fun N _ => ?_
        by_contra he
        obtain ⟨_,hv,hh,_,hk,_⟩ := entry_spec s x v he
        exact hP (hr _ hv hh hk))]
    refine sum_congr rfl fun P _ => Eq.symm (sum_subset (subset_univ _) ?_)
    intro N _ hN
    by_contra he
    exact hN (mem_powerset.mpr (entry_spec s x v he).2.2.2.1)
  rw [hp]
  refine sum_le_sum fun P _ => sum_le_sum fun N _ => ?_
  by_cases h : entry (c := c) s x v a b P N = 0
  · rw [h]
    refine mul_nonneg ?_ (Real.exp_pos _).le
    unfold coeff
    split
    · exact pairWeight_nonneg _ _
    · exact exactWeight_nonneg _ _ _
  · exact (entry_spec s x v h).2.2.2.2.2.le

private lemma color_bound (a : C) (hc : Real.exp c ≤ 3/2) :
    (∑ b, ∑ P, ∑ N, entry (c := c) s x v a b P N) ≤ 7 := by
  let H := holders s x a
  let B := nonholders s x a
  have hcard : H.card + B.card = s.card := partition_card s x a
  have he : (∑ P, ∑ N, entry (c := c) s x v a false P N) ≤ 2 := by
    refine (entry_bound s x v a false H.powerset (fun _ _ hh _ =>
      mem_powerset.mpr hh)).trans ?_
    simpa only [H,B,coeff,Bool.false_eq_true,if_false,partition_card] using weighted_exact hc H B
  have hp : (∑ P, ∑ N, entry (c := c) s x v a true P N) ≤ 2 * (3/2)^2 := by
    let R := (H.powersetCard 2).filter fun P => v ∈ P
    refine (entry_bound s x v a true R (fun _ hv hh h =>
      mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hh,h⟩,hv⟩)).trans ?_
    have hh := mul_le_mul_of_nonneg_right (incident_pair H B v)
      (sq_nonneg (3/2 : ℝ))
    rw [hcard] at hh
    simp only [sum_mul] at hh
    refine le_trans ?_ hh
    refine sum_le_sum fun P hP => sum_le_sum fun N _ => ?_
    have hpc := (mem_powersetCard.mp (mem_filter.mp hP).1).2
    rw [hpc,mul_comm c,Real.exp_nat_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos c).le hc _)
      (pairWeight_nonneg _ _)
  rw [Fintype.sum_bool]
  linarith

private lemma mass_moment (hc : Real.exp c ≤ 3/2) :
    (∑ y : Index V C, mass s x y * (if v ∈ positiveSlots (some y) then
      Real.exp (c * (positiveSlots (some y)).card) else 0)) ≤ 7 := by
  simp only [Index,Fintype.sum_sum_type,Fintype.sum_prod_type,
    positiveSlots,notMem_empty,if_false,mul_zero,sum_const_zero,zero_add]
  change (∑ a, ∑ b, ∑ P, ∑ N, entry (c := c) s x v a b P N) ≤ 7
  have hz (a : C) (h : x v ≠ some a) :
      (∑ b, ∑ P, ∑ N, entry (c := c) s x v a b P N) = 0 := by
    refine sum_eq_zero fun b _ => sum_eq_zero fun P _ => sum_eq_zero fun N _ => ?_
    by_contra hn
    exact h (entry_spec s x v hn).1
  cases h : x v with
  | none =>
    rw [sum_eq_zero (fun a _ => hz a (by simp [h]))]
    norm_num
  | some a =>
    rw [sum_eq_single_of_mem a (mem_univ _) (fun b _ hba => hz b (by simp [h,Ne.symm hba]))]
    exact color_bound s x v a hc

/-- Conditional on the coloring, the exponential cost of all positive
tests in a report prescribing a given slot is inversely proportional to
the number of available colors at the center. -/
theorem slot_moment (A : Frame V C) (i v : V) (σ : V → C) (hc : Real.exp c ≤ 3/2) :
    (∑ e : Event V C, A.prob i e σ * (if v ∈ positiveSlots e then
      Real.exp (c * (positiveSlots e).card) else 0)) ≤
      7 / (availCard A.graph A.palette σ i : ℝ) := by
  rw [Fintype.sum_option]
  by_cases hi : A.live i
  · simp only [prob,if_pos hi,zero_mul,zero_add,likelihood,chance_eq,div_mul_eq_mul_div,
      ← Finset.sum_div]
    exact div_le_div_of_nonneg_right (mass_moment _ _ v hc) (Nat.cast_nonneg _)
  · simp [prob,hi,positiveSlots]
    positivity

end Endpoint.History.Frame
