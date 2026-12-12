import Endpoint.HistoryLaw
import Endpoint.OrderForest
import Endpoint.TreeColors

/-! # The tree comparison for a conditional child law -/

open Finset ColoringFiveQuarters Endpoint.Pinning Endpoint.Insertion
open scoped Classical

namespace Endpoint.History

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)

theorem padded_variance {X : Type*} [Fintype X] [DecidableEq X]
    (x₀ : X) (s : Finset X) (hs : s.Nonempty) (f : X → ℝ) :
    (padded x₀ s).variance f = finVar s f := by
  unfold Law.variance Law.second Law.centered finVar finNormSq finInner
  simp only [padded_mean x₀ s hs, sq]

theorem padded_empty {X : Type*} [Fintype X] [DecidableEq X]
    (x₀ : X) (f : X → ℝ) : (padded x₀ ∅).variance f = 0 := by
  simp [Law.variance, Law.centered, Law.second, Law.mean, padded]

theorem child_curvature (x₀ : V → C) (a : (V → C) → (V → C) → ℝ)
    (E : (V → C) → Finset (V → C))
    (he : ∀ x y, y ∈ E x ↔ x ∈ Ω G L ∧ y ∈ Ω G L ∧ TreeFlip G univ x y)
    (hpos : ∀ x y, y ∈ E x → 0 < a x y)
    (hle : ∀ x y, y ∈ E x → a x y ≤
      ∑ i ∈ changed univ x y, (((L i).card : ℝ) - G.degree i))
    (ht : RootTreeBound G L) (f : (V → C) → ℝ) :
    (padded x₀ (Ω G L)).variance f ≤ (1 / 2 : ℝ) * (padded x₀ (Ω G L)).mean
      (fun x => ∑ y ∈ E x, (f y - f x)^2 / a x y) := by
  rcases (Ω G L).eq_empty_or_nonempty with h | hs
  · have he' (x) : E x = ∅ := by ext; simp [he, h]
    simp [h, padded_empty, he', Law.mean]
  obtain ⟨σ, hσ⟩ := hs
  have hpin : pinned G L univ σ = Ω G L := by simp [pinned]
  have hs' : (Ω G L).Nonempty := ⟨σ,hσ⟩
  have ht' := ht σ hσ f
  rw [padded_variance _ _ hs', padded_mean _ _ hs']
  apply ht'.trans
  unfold finE
  rw [show ∀ x y : ℝ, 1 / 2 * (x / y) = x / (2 * y) by intros; ring]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  unfold inversions
  rw [hpin, sum_filter, sum_product]
  refine sum_le_sum fun x hx => ?_
  have hE : E x = (Ω G L).filter (TreeFlip G univ x) := by ext; simp [he, hx]
  rw [hE, sum_filter]
  refine sum_le_sum fun y hy => ?_
  dsimp only
  by_cases hf : TreeFlip G univ x y
  · rw [if_pos hf, if_pos hf, sub_sq_comm]
    have hy' := (he x y).mpr ⟨hx,hy,hf⟩
    refine div_le_div_of_nonneg_left (sq_nonneg _) (hpos x y hy') ?_
    exact hle x y hy'
  · simp [hf]

namespace Frame

variable {S : Type*} [Fintype S] {t : ℕ} (A : Frame V C) (d : C) (j : S ↪ V)

lemma original_next (i : V) (e : Event V C) : (A.next i d e).original = A.original := by
  cases e with
  | none => rfl
  | some z => rw [next]; split <;> rfl

lemma original_finish (a : Fin t → V) (y : Trace V C t) :
    (A.finish d a y).original = A.original := by
  induction t generalizing A with
  | zero => rfl
  | succ n ih => rw [finish, ih, original_next]

theorem finish_lists (hp : A.FixedPins)
    (hq : ∀ i, (A.original i).card + 2 ≤ Fintype.card C)
    (a : Fin t → V) (y : Trace V C t) (i : V) :
    let B := A.finish d a y
    (B.palette i).card ≤ 1 ∨ B.graph.degree i + 2 ≤ (B.palette i).card := by
  intro B
  by_cases hi : B.live i
  · right
    have h := card_sdiff_add_card_eq_card (B.sub i)
    rw [SimpleGraph.card_neighborFinset_eq_degree] at h
    have hk : (B.original i).card + 2 ≤ Fintype.card C := by
      rw [show B.original = A.original from A.original_finish d a y]
      exact hq i
    rw [B.legal i hi, Reports.legal_count _ _ (by omega)]
    omega
  · exact Or.inl (card_le_one.mpr (A.fixed_finish d hp a y i hi))

theorem order_curvature (ht : t < Fintype.card S) (hp : A.FixedPins)
    (h : ∀ h : Record S V C (t+1), let B := A.finish d (schedule j h) h.2
          RootTreeBound B.graph B.palette) :
    (A.orderForest d j t).Curvature (A.markedPairing d j ht) := by
  intro p f
  let B := A.finish d (schedule j p) p.2
  exact child_curvature B.graph B.palette (fun _ => d) ((A.orderForest d j t).sigma p)
    (A.orderTrees d j p) (fun _ _ => A.mem_orderTrees d j)
    (fun _ _ hxy => (A.order_sigma d j hp hxy).1)
    (fun _ _ hxy => (A.order_sigma d j hp hxy).2) (h p) f

/-- The score may be any function of the coordinates charged by the
last report. Agreement on those coordinates suffices for locality. -/
theorem order_local (ht : t < Fintype.card S)
    (H : {p : Record S V C (t+1) // A.marked d j p} → (V → C) → ℝ)
    (h : ∀ p x y, (∀ i, 0 < A.charge j p.val (Fin.last t) i → x i = y i) →
      H p x = H p y) :
    (A.orderForest d j t).LocalScore (A.markedPairing d j ht) H := by
  intro p x y _ hz
  have hzero : ∑ v ∈ changed univ x y, A.charge j p.val (Fin.last t) v = 0 :=
    (A.order_k d j p.val p.property (Fin.last t) x y).symm.trans hz
  apply (h p x y ?_).symm
  intro i hi
  by_contra hn
  have hm : i ∈ changed univ x y := mem_filter.mpr ⟨mem_univ _, hn⟩
  exact hi.not_ge ((single_le_sum (fun v _ => A.charge_nonneg j p.val (Fin.last t) v)
    hm).trans_eq hzero)

end Frame

end Endpoint.History
