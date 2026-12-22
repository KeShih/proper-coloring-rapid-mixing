import Mathlib

/-!
# Two deletion ratios for a polymer partition function

A short polymer is incompatible with every other short polymer that
contains one of its vertices. Once the first vertex has been deleted,
the remaining vertices of that polymer enjoy the stronger ratio bound.
Long polymers enter through a local sum of absolute activities.
-/

open Finset
noncomputable section
namespace Rising.Polymer

variable {V P : Type*} [DecidableEq V]

/-- Delete a whole set one vertex at a time, using the available lower
bound only at those sites that are actually removed. -/
theorem delete_set {Z : Finset V → ℂ} {A T : Finset V} {c : ℝ}
    (hc : 0 ≤ c) (ht : T ⊆ A)
    (h : ∀ B ⊆ A, ∀ j ∈ T, j ∈ B → c * ‖Z (B.erase j)‖ ≤ ‖Z B‖) :
    c ^ T.card * ‖Z (A \ T)‖ ≤ ‖Z A‖ := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    have hjA : j ∈ A := ht (mem_insert_self _ _)
    have hs : S ⊆ A := (subset_insert _ _).trans ht
    have H := ih hs (fun B hb i hi => h B hb i (mem_insert_of_mem hi))
    have h' := h (A \ S) sdiff_subset j (mem_insert_self _ _) (mem_sdiff.mpr ⟨hjA,hj⟩)
    rw [sdiff_insert,card_insert_of_notMem hj,pow_succ,mul_assoc]
    exact (mul_le_mul_of_nonneg_left h' (pow_nonneg hc _)).trans H

structure Gas (V P : Type*) where
  supp : P → Finset V
  w : P → ℂ
  short : Finset P
  long : Finset P
  Z : Finset V → ℂ

namespace Gas

variable (G : Gas V P)

def through (A : Finset V) (i : V) (S : Finset P) : Finset P :=
  S.filter fun p => i ∈ G.supp p ∧ G.supp p ⊆ A

def term (A : Finset V) (p : P) := G.w p * G.Z (A \ G.supp p)

def price (c : ℝ) (p : P) := ‖G.w p‖ / c ^ ((G.supp p).card - 1)

structure Rules : Prop where
  base : G.Z ∅ = 1
  expand : ∀ A, ∀ i ∈ A,
    G.Z A = G.Z (A.erase i) +
      (∑ p ∈ G.through A i G.long, G.term A p) +
      ∑ p ∈ G.through A i G.short, G.term A p
  unique : ∀ p ∈ G.short, ∀ r ∈ G.short, ∀ j ∈ G.supp p, j ∈ G.supp r → p = r
  local_sum : ∀ A i, ∑ p ∈ G.through A i G.long, G.price (7/10) p ≤ 1/100
  local_cycle : ∀ p ∈ G.short, G.price (99/100) p ≤ 27/100

def Good (A : Finset V) := G.Z A ≠ 0 ∧ ∀ i ∈ A,
  7/10 * ‖G.Z (A.erase i)‖ ≤ ‖G.Z A‖ ∧
  (G.through A i G.short = ∅ → 99/100 * ‖G.Z (A.erase i)‖ ≤ ‖G.Z A‖)

variable {G} {A : Finset V} {p : P} {i : V}

theorem term_bound {c : ℝ} (hc : 0 < c)
    (hi : i ∈ G.supp p) (hs : G.supp p ⊆ A)
    (h : ∀ B ⊆ A.erase i, ∀ j ∈ (G.supp p).erase i, j ∈ B →
      c * ‖G.Z (B.erase j)‖ ≤ ‖G.Z B‖) :
    ‖G.term A p‖ ≤ G.price c p * ‖G.Z (A.erase i)‖ := by
  have he : A.erase i \ (G.supp p).erase i = A \ G.supp p := by
    ext j
    by_cases hji : j = i
    · subst j; simp [hi]
    · simp [hji]
  have hb := delete_set hc.le (erase_subset_erase i hs) h
  rw [he,card_erase_of_mem hi] at hb
  rw [term,norm_mul,price,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  rw [mul_assoc,mul_comm ‖G.Z (A \ G.supp p)‖]
  exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)

theorem Rules.short_free (h : G.Rules) (hp : p ∈ G.short) (hi : i ∈ G.supp p)
    {B : Finset V} (hb : B ⊆ A.erase i) {j : V} (hj : j ∈ G.supp p) :
    G.through B j G.short = ∅ := by
  apply eq_empty_of_forall_notMem
  intro q hq
  obtain ⟨hq,hj',hs⟩ := mem_filter.mp hq
  obtain rfl := h.unique p hp q hq j hj hj'
  exact notMem_erase i A (hb (hs hi))

theorem Rules.long_bound (h : G.Rules) (ih : ∀ B ⊂ A, G.Good B) (hi : i ∈ A) :
    ‖∑ p ∈ G.through A i G.long, G.term A p‖ ≤ 1/100 * ‖G.Z (A.erase i)‖ := by
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h.local_sum A i) (norm_nonneg _))
  rw [sum_mul]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨_,hpi,hs⟩ := mem_filter.mp hp
  exact term_bound (by norm_num) hpi hs fun B hb j _ hj =>
    ((ih B (Finset.ssubset_of_subset_of_ssubset hb (erase_ssubset hi))).2 j hj).1

theorem Rules.short_bound (h : G.Rules) (ih : ∀ B ⊂ A, G.Good B) (hi : i ∈ A) :
    ‖∑ p ∈ G.through A i G.short, G.term A p‖ ≤ 27/100 * ‖G.Z (A.erase i)‖ := by
  classical
  rcases (G.through A i G.short).eq_empty_or_nonempty with he | ⟨p,hp⟩
  · rw [he,sum_empty,norm_zero]; positivity
  have hm := hp
  obtain ⟨hp,hpi,hs⟩ := mem_filter.mp hp
  rw [sum_eq_single_of_mem p hm (fun q hq hn => by
    obtain ⟨hq,hqi,_⟩ := mem_filter.mp hq
    exact (hn (h.unique q hq p hp i hqi hpi)).elim)]
  refine le_trans (term_bound (by norm_num : (0:ℝ) < 99/100) hpi hs ?_)
    (mul_le_mul_of_nonneg_right (h.local_cycle p hp) (norm_nonneg _))
  intro B hb j hj hjB
  have hB := ih B (Finset.ssubset_of_subset_of_ssubset hb (erase_ssubset hi))
  exact (hB.2 j hjB).2 (h.short_free hp hpi hb (mem_of_mem_erase hj))

theorem Rules.ratios (h : G.Rules) (A : Finset V) : G.Good A := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    have aux (i : V) (hi : i ∈ A) : 7/10 * ‖G.Z (A.erase i)‖ ≤ ‖G.Z A‖ ∧
        (G.through A i G.short = ∅ → 99/100 * ‖G.Z (A.erase i)‖ ≤ ‖G.Z A‖) := by
      have hl := h.long_bound ih hi
      have hs := h.short_bound ih hi
      have ht (x y : ℂ) : ‖x‖ - ‖x+y‖ ≤ ‖y‖ := by
        simpa using norm_sub_norm_le x (x+y)
      have h1 := ht (G.Z (A.erase i)) (∑ p ∈ G.through A i G.long, G.term A p)
      have h2 := ht (G.Z (A.erase i) + ∑ p ∈ G.through A i G.long, G.term A p)
        (∑ p ∈ G.through A i G.short, G.term A p)
      rw [h.expand A i hi]
      constructor
      · linarith only [hl,hs,h1,h2,norm_nonneg (G.Z (A.erase i))]
      · intro he
        rw [he,sum_empty,add_zero]
        linarith only [hl,h1]
    refine ⟨?_,aux⟩
    rcases A.eq_empty_or_nonempty with he | ⟨i,hi⟩
    · rw [he,h.base]; exact one_ne_zero
    have hb := norm_pos_iff.mpr (ih _ (erase_ssubset hi)).1
    exact norm_pos_iff.mp ((mul_pos (by norm_num) hb).trans_le (aux i hi).1)

theorem Rules.zero_free (h : G.Rules) (A : Finset V) : G.Z A ≠ 0 := (h.ratios A).1

theorem Rules.deletion (h : G.Rules) {T : Finset V} (ht : T ⊆ A) :
    (7/10 : ℝ) ^ T.card * ‖G.Z (A \ T)‖ ≤ ‖G.Z A‖ :=
  delete_set (by norm_num) ht (fun B _ j _ hj => ((h.ratios B).2 j hj).1)

end Gas
end Rising.Polymer
end

