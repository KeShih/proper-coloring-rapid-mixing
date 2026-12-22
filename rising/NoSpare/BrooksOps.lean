import NoSpare.Basic
import ColoringFiveQuarters.Consequences

/-! # Legal local and component changes for the bounded Brooks repair -/

open Finset ColoringFiveQuarters

namespace NoSpare.Brooks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q : ℕ} {x : V → ℕ} {v w u : V} {c : ℕ}

/-- A two-public-color swap preserves the private blanks exactly. -/
theorem flip_ok (hx : x ∈ Ω G (ordFull q)) (hv : x v < q) (hc : c < q) :
    kempeFlip G x v c ∈ Ω G (ordFull q) ∧ blanks q (kempeFlip G x v c) = blanks q x := by
  have hp := (mem_Ω_iff ..).mp hx
  have hbig : x ∈ Ω G (unifList (q + Fintype.card V)) := by
    refine (mem_Ω_iff ..).mpr ⟨fun i => mem_range.mpr ?_, hp.2⟩
    rcases mem_ordFull.mp (hp.1 i) with hi | hi
    · rw [hi, blank]
      exact Nat.add_lt_add_left (Fintype.equivFin V i).isLt _
    · exact lt_of_lt_of_le hi (Nat.le_add_right _ _)
  have hproper := ((mem_Ω_iff ..).mp
    (kempeFlip_mem_Ω hbig v (mem_range.mpr (hc.trans_le (Nat.le_add_right _ _))))).2
  have hpublic (i) (hi : i ∈ kempeCluster G x v c) : kempeFlip G x v c i < q := by
    rw [kempeFlip, if_pos hi]
    split <;> assumption
  constructor
  · refine (mem_Ω_iff ..).mpr ⟨fun i => ?_, hproper⟩
    by_cases hi : i ∈ kempeCluster G x v c
    · exact mem_ordFull.mpr (Or.inr (hpublic i hi))
    · rw [kempeFlip, if_neg hi]
      exact hp.1 i
  · ext i
    rw [mem_blanks, mem_blanks]
    by_cases hi : i ∈ kempeCluster G x v c
    · have hxi : x i < q := (kempeCluster_color G x v c hi).elim
        (fun e => e.symm ▸ hv) (fun e => e.symm ▸ hc)
      exact iff_of_false (ne_of_lt ((hpublic i hi).trans_le (blank_ge q i)))
        (ne_of_lt (hxi.trans_le (blank_ge q i)))
    · rw [kempeFlip, if_neg hi]

/-- Recoloring or filling a site removes just its possible blank. -/
theorem change_ok (hx : x ∈ Ω G (ordFull q)) (hc : c < q)
    (hf : ∀ u, G.Adj v u → x u ≠ c) :
    Function.update x v c ∈ Ω G (ordFull q) ∧
      blanks q (Function.update x v c) = (blanks q x).erase v := by
  have hp := (mem_Ω_iff ..).mp hx
  constructor
  · refine (mem_Ω_iff ..).mpr ⟨fun i => ?_, fun i j hij => ?_⟩
    · by_cases hi : i = v
      · subst i
        rw [Function.update_self]
        exact mem_ordFull.mpr (Or.inr hc)
      · rw [Function.update_of_ne hi]
        exact hp.1 i
    · by_cases hi : i = v
      · subst i
        rw [Function.update_self, Function.update_of_ne hij.ne.symm]
        exact (hf j hij).symm
      · rw [Function.update_of_ne hi]
        by_cases hj : j = v
        · subst j
          rw [Function.update_self]
          exact hf i hij.symm
        · rw [Function.update_of_ne hj]
          exact hp.2 i j hij
  · ext i
    by_cases hi : i = v
    · subst i
      simp [ne_of_lt (hc.trans_le (blank_ge q v))]
    · simp [hi]

omit [DecidableRel G.Adj] in
/-- If the terminals are in distinct components, the swap at the first
frees its old color at their common neighbor. -/
theorem no_pair_reach_core (hw : x w = c) (hu : G.Adj u v) (huw : G.Adj u w)
    (hinj : ∀ i j, G.Adj u i → G.Adj u j → x i = x j → i = j)
    (hr : ¬ (kempeGraph G x (x v) c).Reachable v w) :
    ∀ i, G.Adj u i → kempeFlip G x v c i ≠ x v := by
  have hn : w ∉ kempeCluster G x v c := fun h => hr ((mem_kempeCluster_iff ..).mp h)
  have hcv : c ≠ x v := by
    intro he
    have h := hinj w v huw hu (hw.trans he)
    exact hn (h.symm ▸ self_mem_kempeCluster G x v c)
  intro i hi
  by_cases hm : i ∈ kempeCluster G x v c
  · have hxi := (kempeCluster_color G x v c hm).resolve_right (fun h =>
      hn ((hinj i w hi huw (h.trans hw.symm)) ▸ hm))
    rw [kempeFlip, if_pos hm, if_pos hxi]
    exact hcv
  · rw [kempeFlip, if_neg hm]
    intro h
    have hi' := hinj i v hi hu h
    subst i
    exact hm (self_mem_kempeCluster G x v c)

theorem no_pair_reach (_hx : x ∈ Ω G (ordFull q)) (_hv : x v < q)
    (_hc : c < q) (hw : x w = c) (hu : G.Adj u v) (huw : G.Adj u w)
    (hinj : ∀ i j, G.Adj u i → G.Adj u j → x i = x j → i = j)
    (hr : ¬ (kempeGraph G x (x v) c).Reachable v w) :
    ∀ i, G.Adj u i → kempeFlip G x v c i ≠ x v :=
  no_pair_reach_core hw hu huw hinj hr

end NoSpare.Brooks
