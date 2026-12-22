import Endpoint.PaletteFloorIncomingEnergy
import Endpoint.PaletteFloorRepeatCount

/-! # Summing costs of incoming island contacts -/

open Finset ColoringFiveQuarters Endpoint.External
open scoped Classical

namespace Endpoint.PaletteFloor.Inbound
noncomputable section

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
  {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}
  {Y : I → Finset V} {S : Finset V} {κ r : ℝ} {f : (V → ℕ) → ℝ}


def bill (G : SimpleGraph V) [DecidableRel G.Adj] (Y : I → Finset V)
    (F : (i : I) → ↥(Y i) → V → ℝ) : ℝ :=
  ∑ i, ∑ l : ↥(Y i), ∑ v ∈ G.neighborFinset l.val \ Y i, F i l v

theorem bill_mono {F H : (i : I) → ↥(Y i) → V → ℝ}
    (h : ∀ i l, ∀ v ∈ G.neighborFinset l.val \ Y i, F i l v ≤ H i l v) :
    bill G Y F ≤ bill G Y H :=
  sum_le_sum fun i _ => sum_le_sum fun l _ => sum_le_sum (h i l)

theorem bill_add (F H : (i : I) → ↥(Y i) → V → ℝ) :
    bill G Y (fun i l v => F i l v + H i l v) = bill G Y F + bill G Y H := by
  simp only [bill, sum_add_distrib]

theorem bill_smul (a : ℝ) (F : (i : I) → ↥(Y i) → V → ℝ) :
    bill G Y (fun i l v => a * F i l v) = a * bill G Y F := by
  simp only [bill, mul_sum]

theorem bill_mean (F : (i : I) → ↥(Y i) → V → (V → ℕ) → ℝ) :
    bill G Y (fun i l v => meanSquare G q f (F i l v)) =
      meanSquare G q f (fun x => bill G Y fun i l v => F i l v x) := by
  simp only [bill, meanSquare, mul_sum, finE_sum]

theorem bill_flip (hY : Pairwise fun i j => Disjoint (Y i) (Y j))
    (F : V → V → ℝ) (hF : ∀ v l, 0 ≤ F v l) :
    bill G Y (fun _ l v => F v l.val) ≤ ∑ v, ∑ l ∈ G.neighborFinset v, F v l := by
  have hdis : (↑(univ : Finset I) : Set I).PairwiseDisjoint Y := fun _ _ _ _ h => hY h
  calc
    _ ≤ ∑ i, ∑ l ∈ Y i, ∑ v ∈ G.neighborFinset l, F v l := by
      refine sum_le_sum fun i _ => ?_
      rw [sum_subtype (Y i) (fun _ => Iff.rfl)]
      exact sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg sdiff_subset
        fun _ _ _ => hF _ _
    _ ≤ ∑ l, ∑ v ∈ G.neighborFinset l, F v l := by
      rw [← sum_biUnion hdis]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
        sum_nonneg fun _ _ => hF _ _
    _ = _ := by
      have hn (v : V) : G.neighborFinset v = univ.filter (fun w => G.Adj v w) := by
        ext; simp
      simp_rw [hn, sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun v _ => sum_congr rfl fun l _ => ?_
      by_cases h : G.Adj l v
      · simp [h, h.symm]
      · simp [h, show ¬ G.Adj v l from fun e => h e.symm]

theorem bill_site (hY : Pairwise fun i j => Disjoint (Y i) (Y j))
    (hd : ∀ v, G.degree v ≤ q) (F : V → ℝ) (hF : ∀ v, 0 ≤ F v) :
    bill G Y (fun _ l _ => F l.val) ≤ (q : ℝ) * ∑ l, F l :=
  (bill_flip hY (fun _ l => F l) (fun _ => hF)).trans (by
    simpa using
      (repeat_energy (Y := fun _ : Unit => univ) (S := univ)
        (fun _ _ h => (h (Subsingleton.elim _ _)).elim) hd F hF))

theorem bill_block (P : BlockPartition G q) (e : I ↪ Fin P.blocks)
    (he : ∀ i, Y i = P.part (e i)) (hdeg : ∀ v, G.degree v ≤ q)
    (hsize : ∀ i, (Y i).card ≤ 2*q) (f : (V → ℕ) → ℝ) :
    bill G Y (fun i _ _ => blockVar G (range q) (Y i) f) ≤
      2 * (q : ℝ)^2 * blockError P f := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (island_vars_le P e he f) (by positivity :
    (0 : ℝ) ≤ 2 * (q : ℝ)^2))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hb : 0 ≤ blockVar G (range q) (Y i) f :=
    finE_nonneg _ fun _ _ => finVar_nonneg _ _
  have hx (l : ↥(Y i)) : (G.neighborFinset l.val \ Y i).card ≤ q :=
    (card_le_card sdiff_subset).trans ((G.card_neighborFinset_eq_degree _).le.trans (hdeg _))
  simp only [sum_const, nsmul_eq_mul, ← sum_mul]
  apply mul_le_mul_of_nonneg_right _ hb
  refine le_trans (sum_le_sum fun l _ => Nat.cast_le.mpr (hx l)) ?_
  rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
  have hi : ((Y i).card : ℝ) ≤ 2*q := by exact_mod_cast hsize i
  nlinarith [mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg q)]

def rate (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (Y : I → Finset V)
    (S : Finset V) (κ r : ℝ) (v : V) (x : V → ℕ) :=
  omega G (range q) Y S κ r x v

local notation "m" => (rate G q Y S κ r)

theorem bill_count (hY : Pairwise fun i j => Disjoint (Y i) (Y j))
    (hm : ∀ v x, 0 ≤ m v x)
    (T : (V → ℕ) → V → Finset V) :
    bill G Y (fun _ l v =>
      meanSquare G q f (fun x => if l.val ∈ T x v then m v x else 0)) ≤
      ∑ v, meanSquare G q f (fun x => m v x * (T x v).card) := by
  rw [bill_mean, meanSquare_sum]
  refine meanSquare_mono _ fun x => ?_
  refine (bill_flip hY (fun v l => if l ∈ T x v then m v x else 0)
    (fun v l => by split; exact hm v x; exact le_rfl)).trans ?_
  refine sum_le_sum fun v _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    (card_le_card fun l hl => (mem_filter.mp hl).2)) (hm _ _)

theorem bill_rows (hq : 0 < q) (E : (i : I) → ↥(Y i) → (V → ℕ) → Prop)
    [∀ i l, DecidablePred (E i l)] :
    bill G Y (fun i l v => meanSquare G q f (fun x => if E i l x then m v x else 0)) =
      (q : ℝ) * meanSquare G q f (fun x => ∑ i, ∑ l : ↥(Y i),
        if E i l x then incomingMass G (range q) Y S κ r x i l.val else 0) := by
  rw [bill_mean, ← meanSquare_smul]
  apply congrArg (meanSquare G q f)
  funext x
  simp only [bill, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
  by_cases h : E i l x
  · simp only [h, if_true, incomingMass, incoming, card_range, mul_div_cancel₀ _
      (by exact_mod_cast hq.ne' : (q : ℝ) ≠ 0)]
    rfl
  · simp [h]


end
end Endpoint.PaletteFloor.Inbound
