import Endpoint.JointReportParent

/-! # A nonzero mask weight can test only sampled positions -/

open Finset

namespace Endpoint.Thinning

open ReportLaw

variable {V C : Type*} [DecidableEq V] {s Q P N : Finset V} {r : ℝ} {v : V}

private lemma missed_sample (hs : v ∈ s) (hv : v ∉ Q) (hm : v ∈ P ∪ N) (a p : ℝ) :
    sample s r Q P N a p = 0 := by
  unfold sample
  exact mul_eq_zero_of_right _ (prod_eq_zero (mem_sdiff.mpr ⟨hs,hv⟩) (if_pos hm))

private lemma missed_pair (hs : v ∈ s) (hv : v ∉ Q) (hm : v ∈ P ∪ N) (b : ℝ) :
    pair s r Q P N b = 0 := by
  simp [pair, missed_sample hs hv hm]

private lemma named_any_of_missed (c : C) (hp : P ⊆ s) (hn : N ⊆ s)
    (hz : v ∈ s → v ∈ P ∪ N → False) : named c P N v = .any := by
  have hP : v ∉ P := fun h => hz (hp h) (mem_union_left _ h)
  have hN : v ∉ N := fun h => hz (hn h) (mem_union_right _ h)
  simp [named, hP, hN]

variable [Fintype C] {y : Index V C}

theorem fullWeight_any (hy : fullWeight s r Q y ≠ 0) {v : V} (hv : v ∉ Q) :
    tests y v = .any := by
  rcases y with _ | j | ⟨c,b,P,N⟩
  · rfl
  · have hne : v ≠ j := by
      rintro rfl
      apply hy
      rw [fullWeight]
      split
      · rename_i hs
        exact missed_sample hs hv (by simp) _ _
      · rfl
    simp [tests, hne]
  · rw [fullWeight] at hy
    split at hy
    · rename_i hu
      refine named_any_of_missed c hu.2.1 hu.2.2.1 ?_
      intro hs hm
      apply hy
      split
      · exact missed_pair hs hv hm _
      · rw [exactRecord, missed_sample hs hv hm, zero_mul]
    · exact (hy rfl).elim

theorem restrictedWeight_any {realSlots : Finset V}
    (hy : restrictedWeight s r realSlots Q y ≠ 0) {v : V} (hv : v ∉ Q) :
    tests y v = .any := by
  rw [restrictedWeight] at hy
  split at hy
  · rcases y with _ | _ | ⟨c,_ | _,P,N⟩
    · rfl
    · exact (hy rfl).elim
    · exact (hy rfl).elim
    rw [uncapped] at hy
    split at hy
    · rename_i hu
      exact named_any_of_missed c hu.2.1 hu.2.2.1 (fun hs hm => hy (missed_pair hs hv hm _))
    · exact (hy rfl).elim
  · exact (hy rfl).elim

end Endpoint.Thinning
