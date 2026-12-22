import Endpoint.OrderCurvature
import Endpoint.OrderMarked
import Endpoint.RootLists

/-! # The order bound on the erasure experiment -/

open Finset ColoringFiveQuarters Endpoint.Pinning Endpoint.Insertion
open scoped Classical

namespace Endpoint.History.Frame

universe u

variable {V : Type u} {C S : Type*} [Fintype V] [DecidableEq V]
  [Fintype C] [DecidableEq C] [Fintype S] [DecidableEq S]
  {t : ℕ} (A : Frame V C) (d : C) (j : S ↪ V)

omit [DecidableEq S] in
theorem order_tree (h : Palette.RemainingEnergy.{u})
    (hp : A.FixedPins) (hq : ∀ i, (A.original i).card + 2 ≤ Fintype.card C)
    (ht : t < Fintype.card S) :
    (A.orderForest d j t).Curvature (A.markedPairing d j ht) := by
  apply A.order_curvature d j ht hp
  intro p
  let B := A.finish d (schedule j p) p.2
  let emb : C ↪ ℕ := (Fintype.equivFin C).toEmbedding.trans
    ⟨Fin.val, Fin.val_injective⟩
  apply rootTreeBound_of_map B.graph B.palette emb
  apply h.rootTreeBound
  intro i
  rw [card_map]
  exact A.finish_lists d hp hq (schedule j p) p.2 i

/-- The only score hypothesis is coordinate locality. The forest,
its preservation and the child variance bound are constructed here. -/
theorem order_bound (h : Palette.RemainingEnergy.{u})
    (hp : A.FixedPins) (hmargin : ∀ i, (A.original i).card + 2 ≤ Fintype.card C)
    (ht : t < Fintype.card S)
    (H : {p : Record S V C (t+1) // A.marked d j p} → (V → C) → ℝ)
    (hs : ∀ p x y, (∀ i, 0 < A.charge j p.val (Fin.last t) i → x i = y i) → H p x = H p y)
    (f : (V → C) → ℝ) (bad : (V → C) → Prop) [DecidablePred bad]
    {a b : ℝ} {q : ℕ} (hq : ∀ v, A.graph.degree v ≤ q) (ha : 0 < a)
    (hshort : ((t+1 : ℕ) : ℝ) ≤ Real.exp (-2 / a) * Fintype.card S)
    (hb : 2 ≤ b) (hab : 2 * (a * q) ≤ b)
    (hbad : ∀ y ∈ A.space, ∀ i, i ∈ Set.range j →
      (availCard A.graph A.palette y i : ℝ) < a * q + b → bad y) :
    let F := (A.markedChannel d j t).F f
    let M := A.markedPairing d j ht
    |M.bracket F H (Fin.last t)| ≤
      √(((Fintype.card S : ℝ) - t) * M.Vnext F / (2 * (t + 1 : ℝ)) *
        (A.orderForest d j t).L M H) +
      √(4 * ((Fintype.card S : ℝ) - t) *
        (2 * finInner A.space f (Lop A.graph A.palette f) + finE A.space (Order.exception bad f) +
          Fintype.card V * Real.exp (-(q : ℝ)) * finNormSq A.space f) * M.Q H) :=
  A.marked_covariance d j ht (A.orderForest d j t) H f bad hq ha hshort hb hab hbad
    (A.order_preserves d j ht) (A.order_local d j ht H hs) (A.order_tree d j h hp hmargin ht)

end Endpoint.History.Frame
