import Endpoint.HistoryLossStep

/-! # Variance decomposition under the ordered history law -/

open Finset ColoringFiveQuarters
open scoped Classical
noncomputable section

namespace Endpoint.History.Frame

variable {V C S : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  [Fintype S] {t : ℕ} (A : Frame V C) (d : C) (j : S ↪ V) (F : (V → C) → ℝ)

def ordered (t : ℕ) (g : Frame V C → ((V → C) → ℝ) → ℝ) :=
  ∑ h : Record S V C t, A.ord d j h * g (A.endFrame d j h) (A.endMean d j F h)

def overSites (t : ℕ) (g : Frame V C → ((V → C) → ℝ) → V → ℝ) :=
  ∑ h : Record S V C t, ∑ i : Free h,
    A.ord d j h * g (A.endFrame d j h) (A.endMean d j F h) (j i.val)

def varianceSeq (t : ℕ) := A.ordered d j F t spread
def secondSeq (t : ℕ) := A.ordered d j F t moment
def reportSum (t : ℕ) := A.overSites d j F t (fun B => B.reportLoss d)

theorem overSites_current (ht : t < Fintype.card S)
    (g : Frame V C → ((V → C) → ℝ) → ℝ) :
    A.overSites d j F t (fun B G _ => g B G) =
      ((Fintype.card S : ℝ) - t) * A.ordered d j F t g := by
  unfold overSites ordered
  rw [mul_sum]
  apply sum_congr rfl
  intro h _
  rw [sum_const,card_univ,free_card,nsmul_eq_mul,Nat.cast_sub ht.le]

theorem overSites_next (ht : t < Fintype.card S)
    (g : Frame V C → ((V → C) → ℝ) → ℝ) :
    A.overSites d j F t (fun B G i => ∑ e, B.eventMass i e *
      g (B.next i d e) (B.update i e G)) =
      ((Fintype.card S : ℝ) - t) * A.ordered d j F (t+1) g := by
  unfold overSites ordered
  rw [sum_snoc]
  simp only [mul_sum]
  apply sum_congr rfl
  intro h _
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro e _
  rw [endFrame_snoc,endMean_snoc,← mul_assoc,← A.ord_snoc d j h i e ht,mul_assoc]

lemma overSites_sub (t : ℕ) (g k : Frame V C → ((V → C) → ℝ) → V → ℝ) :
    A.overSites d j F t (fun B G i => g B G i - k B G i) =
      A.overSites d j F t g - A.overSites d j F t k := by
  simp only [overSites,mul_sub,sum_sub_distrib]

theorem projection_sum (ht : t < Fintype.card S) :
    A.overSites d j F t (fun B => B.projectionLoss d) =
      ((Fintype.card S : ℝ) - t) * (A.secondSeq d j F t - A.secondSeq d j F (t+1)) := by
  unfold projectionLoss secondSeq
  rw [overSites_sub,overSites_current _ _ _ _ ht moment,overSites_next _ _ _ _ ht moment,mul_sub]

theorem variance_decomposition (ht : t < Fintype.card S) :
    A.varianceSeq d j F t - A.varianceSeq d j F (t+1) =
      A.reportSum d j F t / ((Fintype.card S : ℝ) - t) +
        (A.secondSeq d j F t - A.secondSeq d j F (t+1)) := by
  have h : (Fintype.card S : ℝ) - t ≠ 0 := (sub_pos.mpr (by exact_mod_cast ht)).ne'
  have he : ((Fintype.card S : ℝ) - t) *
      (A.varianceSeq d j F t - A.varianceSeq d j F (t+1)) =
      A.reportSum d j F t + A.overSites d j F t (fun B => B.projectionLoss d) := by
    unfold varianceSeq reportSum
    rw [mul_sub, ← A.overSites_current d j F ht spread, ← A.overSites_next d j F ht spread,
      ← overSites_sub]
    simp only [overSites,step_decomposition,mul_add,sum_add_distrib]
  rw [projection_sum _ _ _ _ ht] at he
  apply mul_left_cancel₀ h
  rw [mul_add,mul_div_cancel₀ _ h,he]

def selectedSum (good : Record S V C t → Prop) :=
  ∑ h : Record S V C t, ∑ i : Free h,
    (if good h then A.ord d j h else 0) *
      (A.endFrame d j h).reportLoss d (A.endMean d j F h) (j i.val)

lemma report_split (good : Record S V C t → Prop) :
    A.reportSum d j F t =
      A.selectedSum d j F good + A.selectedSum d j F (fun h => ¬ good h) := by
  unfold selectedSum reportSum overSites
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro h _
  by_cases hg : good h <;> simp [hg]

theorem split_decomposition (ht : t < Fintype.card S) (good : Record S V C t → Prop) :
    A.varianceSeq d j F t - A.varianceSeq d j F (t+1) =
      A.selectedSum d j F good / ((Fintype.card S : ℝ) - t) +
        (A.secondSeq d j F t - A.secondSeq d j F (t+1)) +
        A.selectedSum d j F (fun h => ¬ good h) / ((Fintype.card S : ℝ) - t) := by
  rw [A.variance_decomposition d j F ht, A.report_split d j F good, add_div]
  ring

end Endpoint.History.Frame
