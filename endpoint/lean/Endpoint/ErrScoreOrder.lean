import Endpoint.ErrScoreAverage
import Endpoint.HistoryCov

/-! # Applying ordered averaging to the two auxiliary scores -/

open Finset ColoringFiveQuarters Endpoint.Order
open scoped Classical
noncomputable section

namespace Endpoint.History.Frame

open ReportLaw Masks
universe u

variable {V S : Type u} {C : Type} [Fintype V] [DecidableEq V]
  [Fintype C] [DecidableEq C] [Fintype S] [DecidableEq S]
  {t : ℕ} {A : Frame V C} {d : C} {j : S ↪ V} {f : (V → C) → ℝ}
  {bad : (V → C) → Prop} [DecidablePred bad] {E : ℝ}

structure OrderBudget (A : Frame V C) (j : S ↪ V) (f : (V → C) → ℝ)
    (bad : (V → C) → Prop) [DecidablePred bad] (t : ℕ) (E : ℝ) where
  q : ℕ
  a : ℝ
  b : ℝ
  decay : ℝ
  ht : t < Fintype.card S
  fixed : A.FixedPins
  margin : ∀ i, (A.original i).card + 2 ≤ Fintype.card C
  deg : ∀ v, A.graph.degree v ≤ q
  ha : 0 < a
  short : ((t+1 : ℕ) : ℝ) ≤ Real.exp (-2 / a) * Fintype.card S
  hb : 2 ≤ b
  hab : 2 * (a * q) ≤ b
  hbad : ∀ y ∈ A.space, ∀ i, i ∈ Set.range j →
    (availCard A.graph A.palette y i : ℝ) < a * q + b → bad y
  norm : finNormSq A.space f = 1
  hdec : decay ≤ 1
  error : finInner A.space f (Lop A.graph A.palette f) + finE A.space (exception bad f) +
    Fintype.card V * Real.exp (-decay * q) ≤ E

namespace OrderBudget

variable (R : A.OrderBudget j f bad t E)

omit [DecidableEq S] in
include R in
lemma bad_le : finE A.space (exception bad f) ≤ E := by
  have he : 0 ≤ finInner A.space f (Lop A.graph A.palette f) := by
    rw [space,finInner_Lop_eq_sum_normSq]
    exact sum_nonneg fun _ _ => finNormSq_nonneg _ _
  exact ((le_add_of_nonneg_left he).trans (le_add_of_nonneg_right (by positivity))).trans R.error

omit [DecidableEq S] in
include R in
lemma nonneg : 0 ≤ E :=
  (finE_nonneg _ fun x _ => exception_nonneg bad f x).trans R.bad_le

include R in
lemma next_nonneg (d : C) : 0 ≤ A.varianceSeq d j f (t+1) := by
  rw [← A.marked_Vnext d j R.ht f]
  exact sum_nonneg fun h _ =>
    mul_nonneg ((A.markedPairing d j R.ht).nonneg h) (Insertion.Law.variance_nonneg _ _)

local notation "M" => (A.markedPairing d j R.ht)

theorem squared (H : {p : Record S V C (t+1) // A.marked d j p} → (V → C) → ℝ)
    (hs : ∀ p x y, (∀ i, 0 < A.charge j p.val (Fin.last t) i → x i = y i) → H p x = H p y)
    {K G : ℝ} (hk : 0 ≤ K) (hg : 0 ≤ G)
    (hL : (A.orderForest d j t).L M H ≤ K * G) (hQ : (M).Q H ≤ K * G) :
    ((M).bracket ((A.markedChannel d j t).F f) H (Fin.last t)) ^ 2 ≤
      16 * K * (Fintype.card S : ℝ) *
        (A.varianceSeq d j f (t+1) / (t + 1 : ℝ) + E) * G := by
  have hu := A.order_bound d j double_energy.remaining R.fixed R.margin R.ht H hs f bad
    R.deg R.ha R.short R.hb R.hab R.hbad
  dsimp only at hu
  rw [A.marked_Vnext d j R.ht f] at hu
  have hd := A.projection_budget f bad R.norm R.hdec (K := 2) le_rfl R.error
  rw [moment_eq, Nat.cast_ofNat] at hd
  have hq : 0 ≤ (M).Q H := sum_nonneg fun p _ =>
    mul_nonneg ((M).mass_nonneg p) (Insertion.Law.second_nonneg _ _)
  have hm : 0 ≤ (Fintype.card S : ℝ) - t :=
    sub_nonneg.mpr (Nat.cast_le.mpr R.ht.le)
  refine order_square hm (sub_le_self _ (by positivity)) (by positivity)
    (R.next_nonneg d) R.nonneg hk hg hL hQ (hu.trans ?_)
  exact add_le_add le_rfl (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by positivity)) hq))

end OrderBudget

end Endpoint.History.Frame
end
