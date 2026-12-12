import Endpoint.ForestTheorem
import Endpoint.OrderApplication
import Endpoint.HistoryLossBounds
import Endpoint.HistoryCovNext

/-! # Variance retention for the ordered reveal experiment -/

open Finset ColoringFiveQuarters Endpoint.Order
open scoped Classical
noncomputable section

namespace Endpoint.History.Frame

universe u

variable {V : Type u} {C : Type} {S : Type u} [Fintype V] [DecidableEq V]
  [Fintype C] [DecidableEq C] [Fintype S] [DecidableEq S]
  {t : ℕ} (A : Frame V C) (d : C) (j : S ↪ V)
  (f : (V → C) → ℝ)

/-- The score estimates must refer to the very same parent and child laws. -/
structure ScoreBounds (ht : t < Fintype.card S) (a E : ℝ) (q K : ℕ) where
  H : {p : Record S V C (t+1) // A.marked d j p} → (V → C) → ℝ
  local_score : ∀ p x y, (∀ i, 0 < A.charge j p.val (Fin.last t) i → x i = y i) →
    H p x = H p y
  Index : Type u
  X : Type u
  Y : Type u
  [indexFin : Fintype Index]
  [xFin : Fintype X]
  [yFin : Fintype Y]
  ν : Index → ℝ
  nonneg : ∀ w, 0 ≤ ν w
  parents : Index → Masks.Parent X Y
  loss : Masks.avg ν (fun w => (parents w).loss) =
    A.selectedSum d j f (fun h : Record S V C t => Small A.graph j (a * q) (selected h.1))
  covariance : Masks.avg ν (fun w => (parents w).covariance) =
    (A.markedPairing d j ht).bracket ((A.markedChannel d j t).F f) H (Fin.last t)
  cost_Q : (A.markedPairing d j ht).Q H ≤ Masks.avg ν (fun w => (parents w).cost)
  cost : Masks.avg ν (fun w => (parents w).cost) ≤ K * Masks.avg ν (fun w => (parents w).loss)
  cost_L : (A.orderForest d j t).L (A.markedPairing d j ht) H ≤
    K * Masks.avg ν (fun w => (parents w).loss)
  exceptional : Masks.avg ν (fun w => (parents w).error) ≤
    K * (Fintype.card S : ℝ) * (A.varianceSeq d j f (t+1) / (t + 1 : ℝ) + E)

attribute [local instance] ScoreBounds.indexFin ScoreBounds.xFin ScoreBounds.yFin

theorem one_step_data (bad : (V → C) → Prop) [DecidablePred bad]
    (hp : A.FixedPins) (hmargin : ∀ i, (A.original i).card + 2 ≤ Fintype.card C)
    {a b E decay : ℝ} {q K R : ℕ} (ht : t < Fintype.card S)
    (hhalf : 2 * t ≤ Fintype.card S) (hq : ∀ v, A.graph.degree v ≤ q) (ha : 0 < a)
    (hshort : ((t+1 : ℕ) : ℝ) ≤ Real.exp (-2 / a) * Fintype.card S)
    (hb : 2 ≤ b) (hab : 2 * (a * q) ≤ b)
    (hbad : ∀ y ∈ A.space, ∀ i, i ∈ Set.range j →
      (availCard A.graph A.palette y i : ℝ) < a * q + b → bad y)
    (hn : finNormSq A.space f = 1) (hd : 0 < decay) (hdec : decay ≤ 1)
    (hK : 2 ≤ K) (hR : stepConstant K ≤ R)
    (hE : finInner A.space f (Lop A.graph A.palette f) + finE A.space (exception bad f) +
      Fintype.card V * Real.exp (-decay * q) ≤ E)
    (s : A.ScoreBounds d j f ht a E q K) :
    ∃ r : OneStepData.{u} (A.varianceSeq d j f) t R (Fintype.card V) E,
      r.m = Fintype.card S ∧ r.q = q ∧
      r.energy = finInner A.space f (Lop A.graph A.palette f) ∧
      r.bad = finE A.space (exception bad f) ∧ r.decay = decay := by
  obtain ⟨hproj, homit, hsplit⟩ := A.one_step_losses d j f bad ht hq ha hshort hb hab hbad
    hn hdec hK hE
  let B := A.markedChannel d j t
  let good := fun h : Record S V C t => Small A.graph j (a * q) (selected h.1)
  refine ⟨{
    m := Fintype.card S
    m_pos := by omega
    m_le := Fintype.card_le_of_embedding j
    half := hhalf
    K := K
    coefficient := hR
    q := q
    decay := decay
    decay_pos := hd
    energy := finInner A.space f (Lop A.graph A.palette f)
    bad := finE A.space (exception bad f)
    energy_nonneg := ?_
    bad_nonneg := finE_nonneg _ (fun y _ => exception_nonneg bad f y)
    budget := hE
    Mark := {p : Record S V C (t+1) // A.marked d j p}
    Child := Record S V C (t+1)
    State := V → C
    Vertex := V
    Tree := V → C
    A := A.markedPairing d j ht
    G := A.orderForest d j t
    F := B.F f
    D := B.reference f (a * q)
    H := s.H
    ratio := rfl
    next_eq := A.marked_Vnext d j ht f
    common := B.reference_common f (a * q) ht
    distance := ?_
    preserves := A.order_preserves d j ht
    insensitive := A.order_local d j ht s.H s.local_score
    curvature := A.order_tree d j double_energy.remaining hp hmargin ht
    History := s.Index
    Assignment := s.X
    Report := s.Y
    ν := s.ν
    ν_nonneg := s.nonneg
    parents := s.parents
    covariance_eq := s.covariance
    cost_Q := s.cost_Q
    cost_weighted := s.cost
    cost_L := s.cost_L
    exceptional := s.exceptional
    projection := A.secondSeq d j f t - A.secondSeq d j f (t+1)
    omitted := A.selectedSum d j f (fun h => ¬ good h) / ((Fintype.card S : ℝ) - t)
    projection_le := hproj
    omitted_le := homit
    decomposition := ?_
  }, rfl, rfl, rfl, rfl, rfl⟩
  · rw [space, finInner_Lop_eq_sum_normSq]
    exact sum_nonneg fun _ _ => finNormSq_nonneg _ _
  · have h := A.projection_budget f bad hn hdec hK hE
    rw [moment_eq] at h
    exact (B.distance_all f ht bad hq ha hshort hb hab hbad).trans h
  · rw [s.loss]
    exact hsplit

end Endpoint.History.Frame
