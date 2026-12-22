import NoSpare.Averaged

/-! # The averaged forest energy is dominated by single tree flips

In each flag instance the forest energy is charged to the winning trees,
which are tree inversions of the instance. A tree inversion of the full
space lies in exactly the instances flagging the blanks of both ends.
-/

open Finset ColoringFiveQuarters Endpoint Endpoint.Pinning Endpoint.Forest
open scoped Classical

namespace NoSpare.Flags

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A : V → Finset ℕ} {p : ℕ}

noncomputable section

/-- Averaging a sum over the inversions of the flag instances, for public lists
below the blank labels. -/
theorem sum_flag_inversions_of (hA : ∀ v, A v ⊆ range p) (a : ℝ)
    (H : (V → ℕ) × (V → ℕ) → ℝ) :
    ∑ B : Finset V, flagProb a B * ∑ e ∈ inversions G (flagList A p B) univ (blank p), H e =
      ∑ x ∈ Ω G (fullList A p), ∑ y ∈ Ω G (fullList A p),
        if TreeFlip G univ x y then edgeWt p a x y * H (x, y) else 0 := by
  set X := Ω G (fullList A p) with hX
  have hinv (B : Finset V) : ∑ e ∈ inversions G (flagList A p B) univ (blank p), H e =
      ∑ x ∈ X, ∑ y ∈ X,
        if TreeFlip G univ x y ∧ blanks p x ∪ blanks p y ⊆ B then H (x, y) else 0 := by
    have hset : inversions G (flagList A p B) univ (blank p) = (X ×ˢ X).filter
        (fun e => TreeFlip G univ e.1 e.2 ∧ blanks p e.1 ∪ blanks p e.2 ⊆ B) := by
      ext ⟨x, y⟩
      simp only [mem_inversions, mem_filter, mem_product, pinned, mem_univ, not_true_eq_false,
        IsEmpty.forall_iff, implies_true, and_true, union_subset_iff]
      rw [mem_flag_iff G hA, mem_flag_iff G hA]
      tauto
    rw [hset, sum_filter, sum_product]
  simp_rw [hinv, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  by_cases hT : TreeFlip G univ x y
  · simp only [hT, true_and, if_true]
    rw [edgeWt, ← sum_flagProb_sup a (blanks p x ∪ blanks p y), sum_mul]
    refine sum_congr rfl fun B _ => ?_
    split_ifs <;> ring
  · simp [hT]

/-- Averaging a sum over the inversions of the flag instances. Public labels
must lie below the blanks, otherwise every flag instance could coincide. -/
theorem sum_flag_inversions (hA : ∀ v, A v ⊆ range p) (a : ℝ)
    (H : (V → ℕ) × (V → ℕ) → ℝ) :
    ∑ B : Finset V, flagProb a B * ∑ e ∈ inversions G (flagList A p B) univ (blank p), H e =
      ∑ x ∈ Ω G (fullList A p), ∑ y ∈ Ω G (fullList A p),
        if TreeFlip G univ x y then edgeWt p a x y * H (x, y) else 0 :=
  sum_flag_inversions_of hA a H

/-- Masses at least `ρ` give the comparison with weighted tree flips. -/
theorem compare (hA : ∀ v, A v ⊆ range p) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    {ρ : ℝ} (hρ : 0 < ρ) {w : V → ℝ} (hw : ∀ i, ρ ≤ w i) {c : FMode G A p → Finset V}
    (hc : Wins (ftrees G A p) (fun d => ∑ i ∈ d, w i) c) (F : (V → ℕ) → ℝ) :
    4 * ρ * Qf G A p w a F ≤
      ∑ x ∈ Ω G (fullList A p), ∑ y ∈ Ω G (fullList A p),
        (if TreeFlip G univ x y then edgeWt p a x y else 0) * (F x - F y) ^ 2 := by
  have hwpos (i : V) : 0 < w i := hρ.trans_le (hw i)
  have hP (B : Finset V) : 0 ≤ flagProb a B := flagProb_nonneg ha.le ha1 B
  have hB (B : Finset V) :
      4 * ρ * ∑ κ, (if req G A p κ ⊆ B then (fcoef G A p κ F) ^ 2 / fmass G A p w κ else 0) ≤
        ∑ e ∈ inversions G (flagList A p B) univ (blank p), (F e.1 - F e.2) ^ 2 := by
    have h1 := flag_energy hA B hwpos hc F
    have h2 : ∑ e ∈ inversions G (flagList A p B) univ (blank p),
        (F e.1 - F e.2) ^ 2 / ∑ i ∈ changed univ e.1 e.2, w i ≤
        (∑ e ∈ inversions G (flagList A p B) univ (blank p), (F e.1 - F e.2) ^ 2) / ρ := by
      rw [sum_div]
      refine sum_le_sum fun e he => ?_
      have hT := (mem_inversions.mp he).2
      obtain ⟨⟨i, hi⟩⟩ := hT.1.connected.nonempty
      have hρw : ρ ≤ ∑ j ∈ changed univ e.1 e.2, w j :=
        (hw i).trans (single_le_sum (fun j _ => (hwpos j).le) (mem_coe.mp hi))
      exact div_le_div_of_nonneg_left (sq_nonneg _) hρ hρw
    calc 4 * ρ * ∑ κ, (if req G A p κ ⊆ B then (fcoef G A p κ F) ^ 2 / fmass G A p w κ else 0)
        = ρ * (4 * ∑ κ, (if req G A p κ ⊆ B then
            (fcoef G A p κ F) ^ 2 / fmass G A p w κ else 0)) := by ring
      _ ≤ ρ * ((∑ e ∈ inversions G (flagList A p B) univ (blank p), (F e.1 - F e.2) ^ 2) / ρ) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) hρ.le
      _ = _ := mul_div_cancel₀ _ hρ.ne'
  have hsum := sum_le_sum fun B (_ : B ∈ (univ : Finset (Finset V))) =>
    mul_le_mul_of_nonneg_left (hB B) (hP B)
  have hL : ∑ B : Finset V, flagProb a B * (4 * ρ * ∑ κ, (if req G A p κ ⊆ B then
      (fcoef G A p κ F) ^ 2 / fmass G A p w κ else 0)) = 4 * ρ * Qf G A p w a F := by
    rw [Qf, mul_sum]
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun κ _ => ?_
    have (B : Finset V) : flagProb a B * (4 * ρ * (if req G A p κ ⊆ B then
        (fcoef G A p κ F) ^ 2 / fmass G A p w κ else 0)) =
        (if req G A p κ ⊆ B then flagProb a B else 0) *
          (4 * ρ * ((fcoef G A p κ F) ^ 2 / fmass G A p w κ)) := by
      split_ifs <;> ring
    simp_rw [this]
    rw [← sum_mul, sum_flagProb_sup]
    ring
  rw [hL, sum_flag_inversions_of hA a (fun e => (F e.1 - F e.2) ^ 2)] at hsum
  refine hsum.trans_eq (sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_)
  split_ifs <;> simp

end
end NoSpare.Flags

