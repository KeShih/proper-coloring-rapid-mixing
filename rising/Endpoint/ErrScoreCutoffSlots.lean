import Endpoint.ErrScoreCutoff
import Endpoint.ErrScoreLiftSupport

/-! # Reading the cutoff on two compatible parent assignments -/

open Finset ColoringFiveQuarters Endpoint.Pinning
open scoped Classical

namespace Endpoint.History.Frame

open ReportLaw

variable {V C S W : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    [Fintype S] [DecidableEq S] [Fintype W] {t : ℕ}

omit [Fintype S] [DecidableEq S] in
lemma next_mem_of_orderTree (A : Frame V C) (d : C) (j : S ↪ V)
    (h : Record S V C t) (i : Free h) (e : Event V C) {x z : V → C}
    (hz : z ∈ A.orderTrees d j (snoc h i e) x) :
    z ∈ ((A.endFrame d j h).next (j i.val) d e).space := by
  rw [← endFrame_snoc]
  exact ((A.mem_orderTrees d j).mp hz).2.1

namespace Draws

variable {A : Frame V C} {d : C} {j : S ↪ V} {good : Record S V C t → Prop}
    (P : A.Draws d j good W) (f : (V → C) → ℝ)

local notation "I" => (A.Chosen d j good)
local notation "B" => (A.endFrame d j)

omit [Fintype S] [DecidableEq S] in
lemma fits_mass_pos (w : I) (y : Index V C) (x : V → C) (σ : ↥(B w.val.1).space)
    (hs : P.fits f w y x σ) :
    0 < A.mass d (schedule j (snoc w.val.1 w.val.2 (some y)))
      (snoc w.val.1 w.val.2 (some y)).2 := by
  rw [mass_snoc]
  refine mul_pos w.property.2.1 ?_
  let b := B w.val.1
  let i := j w.val.2.val
  have hp : b.prob i (some y) σ.val ≠ 0 := by
    simp only [prob, if_pos (show b.live i from w.property.2.2)]
    exact hs.1
  unfold eventMass finE
  apply div_pos
  · exact sum_pos' (fun τ _ => b.prob_nonneg i _ τ)
      ⟨σ.val, σ.property, (b.prob_nonneg i _ _).lt_of_ne hp.symm⟩
  · exact Nat.cast_pos.mpr (card_pos.mpr ⟨σ.val,σ.property⟩)

omit [Fintype S] [DecidableEq S] in
/-- A virtual slot cannot change. For an untested real slot the two
compatible assignments agree with the two child labels. -/
theorem cutoff_slot_bound (w : I) (y : Index V C) (x z : V → C)
    (σ τ : ↥(B w.val.1).space) (hs : P.fits f w y x σ) (ht : P.fits f w y z τ) :
    (((readDomain w).filter fun v => tests y v = .any ∧
      A.readSlots d j w σ.val v ≠ A.readSlots d j w τ.val v).card : ℝ) ≤
    (A.orderForest d j t).k (snoc w.val.1 w.val.2 (some y)) (Fin.last t) x z := by
  let D := (readDomain w).filter fun v => tests y v = .any ∧
      A.readSlots d j w σ.val v ≠ A.readSlots d j w τ.val v
  let h := snoc w.val.1 w.val.2 (some y)
  let r := Fin.last t
  let L := (A.orderForest d j t).charge h r
  have hmass := P.fits_mass_pos f w y x σ hs
  have hprod := A.cov_product_ne_zero d (schedule j w.val.1) w.val.1.2 w.property.2.1.ne'
  have hslot (v : V) (hv : v ∈ D) : v ∈ changed univ x z ∧ L v = 1 := by
    obtain ⟨htest, hd⟩ := (mem_filter.mp hv).2
    have ha : (B w.val.1).graph.Adj (j w.val.2.val) v := by
      by_contra hh
      simp [readSlots, slots, hh] at hd
    have hne : σ.val v ≠ τ.val v := by
      intro he
      apply hd
      simp [readSlots, slots, he]
    have ha' := ((A.finish_adj d hprod _ _).mp ha).1
    refine ⟨mem_filter.mpr ⟨mem_univ v, fun hx => hne ?_⟩, ?_⟩
    · rw [hs.2 v ha htest, ht.2 v ha htest, hx]
    · simp only [L, orderForest, h, if_pos hmass]
      rw [charge, schedule_snoc]
      simp [r, snoc, credit, ha', htest]
  calc
    (D.card : ℝ) = ∑ v ∈ D, L v := by
      rw [sum_congr rfl (fun v hv => (hslot v hv).2),sum_const,nsmul_eq_mul,mul_one]
    _ ≤ ∑ v ∈ changed univ x z, L v :=
      sum_le_sum_of_subset_of_nonneg (fun v hv => (hslot v hv).1)
        (fun v _ _ => (A.orderForest d j t).nonneg h r v)

end Draws
end Endpoint.History.Frame
