import BalancedRatio

/-!
# Summing the activities at radius 31/30

Twentieth powers clear the fractional power in the path estimate.
-/

open Finset
noncomputable section
namespace Rising.Polymer

def growth : ℝ := (31/30)^2
def disk : ℝ := 101/100
def decay : ℝ := (4/5)/growth

theorem growth_pos : 0 < growth := by norm_num [growth]
theorem decay_pos : 0 < decay := by norm_num [decay,growth]

theorem per_edge : disk^20 ≤ ((7/10)*decay)^20 * 2^19 := by
  norm_num [disk,decay,growth]

theorem geom_bound (n : ℕ) :
    (∑ j ∈ range n, (7/10 : ℝ)*(4/5 : ℝ)^(j+31)) ≤ 1/100 := by
  have h : (∑ j ∈ range n, (7/10 : ℝ)*(4/5 : ℝ)^(j+31)) =
      (7/2 : ℝ)*((4/5)^31-(4/5)^(n+31)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih, Nat.succ_add,pow_succ _ (n+31)]
      ring
  rw [h]
  have hh : (0:ℝ) ≤ (4/5 : ℝ)^(n+31) := by positivity
  linarith only [hh]

namespace Gas

variable {V P : Type*} {G : Gas V P} {p : P} {m : ℕ}

theorem long_price (hm : 31 ≤ m) (hv : (G.supp p).card ≤ m)
    (hw : ‖G.w p‖^20 * ((2:ℝ)^19)^m ≤ (disk^20)^m) :
    G.price (7/10) p ≤ 7/10 * decay^m := by
  have hd := decay_pos
  have ha : ‖G.w p‖ ≤ ((7/10)*decay)^m := by
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by decide : 20 ≠ 0)).mp
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < ((2:ℝ)^19)^m)
    apply hw.trans
    rw [pow_right_comm _ m 20,← mul_pow]
    exact pow_le_pow_left₀ (by unfold disk; positivity) per_edge _
  rw [price, div_le_iff₀ (by positivity)]
  have hv' : (G.supp p).card-1+1 ≤ m := by omega
  rw [mul_pow] at ha
  calc
    ‖G.w p‖ ≤ (7/10 : ℝ)^m * decay^m := ha
    _ ≤ (7/10 : ℝ)^((G.supp p).card-1+1) * decay^m := by
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hv') (by positivity)
    _ = _ := by rw [pow_succ]; ring

theorem cycle_price (hm : 3 ≤ m) (hv : (G.supp p).card = m)
    (hw : ‖G.w p‖ * (2:ℝ)^(m-1) ≤ disk^m) :
    G.price (99/100) p ≤ 27/100 := by
  have hr : 0 < disk := by norm_num [disk]
  rw [price,hv,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < (2:ℝ)^(m-1))
  apply hw.trans
  have he : disk^m = disk * disk^(m-1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  rw [he,mul_assoc,← mul_pow,← div_le_iff₀ (by positivity),mul_div_assoc,← div_pow]
  have hb : (2:ℕ) ≤ m-1 := by omega
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ?_ ?_ hb) hr.le).trans ?_
  · norm_num [disk]
  · norm_num [disk]
  · norm_num [disk]


theorem long_sum (S : Finset P) (edges : P → ℕ)
    (sizes : ∀ p ∈ S, 31 ≤ edges p ∧ (G.supp p).card ≤ edges p)
    (weight : ∀ p ∈ S, ‖G.w p‖^20 * ((2:ℝ)^19)^(edges p) ≤ (disk^20)^(edges p))
    (count : ∀ m, ((S.filter fun p => edges p = m).card : ℝ) ≤ growth ^ m) :
    ∑ p ∈ S, G.price (7/10) p ≤ 1/100 := by
  let t (p : P) := edges p - 31
  have ht : ∀ p ∈ S, t p ∈ range (S.sup t + 1) := fun _ hp =>
    mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := t) hp))
  rw [← sum_fiberwise_of_maps_to ht]
  refine le_trans (sum_le_sum fun j _ => ?_) (geom_bound _)
  have he : (S.filter fun p => t p = j) = S.filter fun p => edges p = j+31 := by
    ext p
    simp only [mem_filter]
    by_cases hp : p ∈ S
    · have hm := (sizes p hp).1
      simp only [hp,true_and,t]
      omega
    · simp [hp]
  rw [he]
  calc
    _ ≤ ∑ _p ∈ S.filter (fun p => edges p = j+31), (7/10 : ℝ)*decay^(j+31) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      rw [← he]
      exact long_price (sizes p hp).1 (sizes p hp).2 (weight p hp)
    _ ≤ growth^(j+31) * ((7/10 : ℝ)*decay^(j+31)) := by
      rw [sum_const,nsmul_eq_mul]
      have hd := decay_pos
      exact mul_le_mul_of_nonneg_right (count _) (by positivity)
    _ = _ := by
      rw [mul_left_comm,← mul_pow]
      have he' : growth * decay = 4/5 := by norm_num [decay,growth]
      rw [he']

variable [DecidableEq V]

structure Bounds (G : Gas V P) (edges : P → ℕ) : Prop where
  base : G.Z ∅ = 1
  expand : ∀ A, ∀ i ∈ A, G.Z A = G.Z (A.erase i) +
    (∑ p ∈ G.through A i G.long, G.term A p) +
    ∑ p ∈ G.through A i G.short, G.term A p
  unique : ∀ p ∈ G.short, ∀ r ∈ G.short, ∀ j ∈ G.supp p, j ∈ G.supp r → p = r
  sizes : ∀ p ∈ G.long, 31 ≤ edges p ∧ (G.supp p).card ≤ edges p
  weight : ∀ p ∈ G.long, ‖G.w p‖^20 * ((2:ℝ)^19)^(edges p) ≤ (disk^20)^(edges p)
  count : ∀ A i m, (((G.through A i G.long).filter fun p => edges p = m).card : ℝ) ≤ growth ^ m
  cycle : ∀ p ∈ G.short, 3 ≤ edges p ∧ (G.supp p).card = edges p ∧
    ‖G.w p‖ * (2:ℝ)^(edges p-1) ≤ disk^(edges p)

variable {edges : P → ℕ}

theorem Bounds.rules (h : G.Bounds edges) : G.Rules := by
  refine ⟨h.base,h.expand,h.unique,?_,?_⟩
  · exact fun A i => long_sum _ edges (fun p hp => h.sizes p (mem_filter.mp hp).1)
      (fun p hp => h.weight p (mem_filter.mp hp).1) (h.count A i)
  · intro p hp
    obtain ⟨hm,hv,hw⟩ := h.cycle p hp
    exact cycle_price hm hv hw

theorem Bounds.zero_free (h : G.Bounds edges) (A : Finset V) :
    G.Z A ≠ 0 ∧ ∀ T ⊆ A, (7/10 : ℝ)^T.card * ‖G.Z (A \ T)‖ ≤ ‖G.Z A‖ :=
  ⟨h.rules.zero_free A,fun _ ht => h.rules.deletion ht⟩

end Gas
end Rising.Polymer
end

