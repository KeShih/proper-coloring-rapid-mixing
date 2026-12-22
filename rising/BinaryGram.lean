import Mathlib

/-!
# A binary table of rank two

The weighted Gram matrix has positive determinant. When the two rows
have overlapping support, two paths with independently complemented
endpoints realize a strictly antiferromagnetic Ising interaction.
A single disequality at the wide end preserves rank and creates overlap.
-/

open Finset
noncomputable section
namespace Rising.BinaryGram

variable {X : Type*} [Fintype X]

def gram (h x y : X → ℝ) := ∑ i, h i * x i * y i

def spread (h x : X → ℝ) (i : X) := (∑ j, h j * x j) - h i * x i

def independent (x y : X → ℝ) : Prop := ∀ r : ℝ, ∃ i, x i ≠ r * y i

omit [Fintype X] in
theorem separate {x y : X → ℝ} (h : independent x y) (r : ℝ)
    (he : ∀ i, x i = r * y i) : False := by
  obtain ⟨i,hi⟩ := h r
  exact hi (he i)

theorem from_minor {x y : X → ℝ} {i j : X} (hne : x i * y j ≠ x j * y i) :
    independent x y := by
  intro r
  by_contra! H
  exact hne (by rw [H i, H j]; ring)

theorem spread_injective {h x y : X → ℝ} (hh : ∀ i, 0 < h i)
    (hs : 1 < Fintype.card X) (hi : independent x y) :
    independent (spread h x) (spread h y) := by
  intro r
  by_contra! H
  let d := (∑ i, h i*x i)-r*(∑ i, h i*y i)
  have eq (i : X) : h i*x i-r*(h i*y i) = d := by
    have hm := H i
    unfold spread at hm
    unfold d
    linarith only [hm]
  have hz : d = (Fintype.card X : ℝ) * d := by
    calc
      _ = ∑ i, (h i*x i - r*(h i*y i)) := by
        rw [sum_sub_distrib,← mul_sum]
      _ = ∑ _i : X, d := sum_congr rfl fun i _ => eq i
      _ = _ := by simp
  have hd : d = 0 := by
    have hc : (1:ℝ) < (Fintype.card X:ℝ) := by exact_mod_cast hs
    have hx : ((Fintype.card X : ℝ) - 1)*d = 0 := by linarith only [hz]
    exact (mul_eq_zero.mp hx).resolve_left (sub_ne_zero.mpr hc.ne')
  apply separate hi r
  intro i
  apply mul_left_cancel₀ (hh i).ne'
  rw [mul_left_comm]
  exact sub_eq_zero.mp ((eq i).trans hd)

theorem spread_nonneg {h x : X → ℝ} (hh : ∀ i, 0 < h i) (hx : ∀ i, 0 ≤ x i)
    (i : X) : 0 ≤ spread h x i :=
  sub_nonneg.mpr (single_le_sum (f := fun k => h k*x k)
    (fun k _ => mul_nonneg (hh k).le (hx k)) (mem_univ _))

theorem spread_pos {h x : X → ℝ} (hh : ∀ i, 0 < h i) (hx : ∀ i, 0 ≤ x i)
    {i j : X} (hij : i ≠ j) (hj : 0 < x j) : 0 < spread h x i := by
  classical
  unfold spread
  rw [← sum_erase_eq_sub (mem_univ i)]
  exact sum_pos' (fun k _ => mul_nonneg (hh k).le (hx k))
    ⟨j,mem_erase.mpr ⟨Ne.symm hij,mem_univ _⟩,mul_pos (hh j) hj⟩

theorem overlap {h x y : X → ℝ} (hh : ∀ i, 0 < h i)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (xp : ∃ i, 0 < x i) (yp : ∃ i, 0 < y i) (hs : 3 ≤ Fintype.card X) :
    ∃ i, 0 < spread h x i ∧ 0 < spread h y i := by
  classical
  obtain ⟨i,hi⟩ := xp
  obtain ⟨j,hj⟩ := yp
  have hc : ({i,j} : Finset X).card < (univ : Finset X).card := by
    rw [card_univ]
    have hb := card_insert_le i ({j} : Finset X)
    rw [card_singleton] at hb
    omega
  obtain ⟨k,_,hk⟩ := exists_mem_notMem_of_card_lt_card hc
  simp only [mem_insert,mem_singleton,not_or] at hk
  exact ⟨k,spread_pos hh hx hk.1 hi,spread_pos hh hy hk.2 hj⟩

theorem gram_symm (h x y : X → ℝ) : gram h x y = gram h y x :=
  sum_congr rfl fun _ _ => by ring

theorem gram_positive {h x y : X → ℝ} (hh : ∀ i, 0 < h i)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (joint : ∃ i, 0 < x i ∧ 0 < y i) : 0 < gram h x y := by
  obtain ⟨i,hi,hj⟩ := joint
  exact sum_pos' (fun k _ => mul_nonneg (mul_nonneg (hh k).le (hx k)) (hy k))
    ⟨i,mem_univ _,mul_pos (mul_pos (hh i) hi) hj⟩

theorem gram_det {h x y : X → ℝ} (hh : ∀ i, 0 < h i)
    (hi : independent x y) (hy : 0 < gram h y y) :
    gram h x y ^ 2 < gram h x x * gram h y y := by
  let r := gram h x y / gram h y y
  obtain ⟨j,hj⟩ := hi r
  have hp : 0 < ∑ i, h i * (x i - r * y i)^2 :=
    sum_pos' (fun i _ => mul_nonneg (hh i).le (sq_nonneg _))
      ⟨j,mem_univ j,mul_pos (hh j) (sq_pos_of_ne_zero (sub_ne_zero.mpr hj))⟩
  have identity : ∑ i, h i * (x i - r*y i)^2 =
      gram h x x - 2*r*gram h x y + r^2*gram h y y := by
    unfold gram
    rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have eq : r * gram h y y = gram h x y := div_mul_cancel₀ _ hy.ne'
  have hp' : 0 < gram h x x - r^2 * gram h y y := by
    rw [identity,← eq] at hp
    linarith only [hp]
  rw [← eq]
  have hn := mul_pos hp' hy
  linarith only [hn]

theorem effective {h x y : X → ℝ} (hh : ∀ i, 0 < h i)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hi : independent x y) (joint : ∃ i, 0 < x i ∧ 0 < y i) :
    0 < gram h x y ^ 2 ∧ gram h x y ^ 2 < gram h x x * gram h y y := by
  have hxy := gram_positive hh hx hy joint
  obtain ⟨i,_,hyi⟩ := joint
  exact ⟨sq_pos_of_pos hxy,gram_det hh hi (gram_positive hh hy hy ⟨i,hyi,hyi⟩)⟩

def val (x y : X → ℝ) (bit : Bool) := if bit then y else x

theorem parallel (h x y : X → ℝ) (u v : Bool) :
    gram h (val x y u) (val x y (!v)) * gram h (val x y (!u)) (val x y v) =
      if u = v then gram h x y ^ 2 else gram h x x * gram h y y := by
  cases u <;> cases v <;> simp [val,gram_symm h y x,pow_two,mul_comm]

theorem pressure {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ d : ℕ, 3 ≤ d ∧ 1 < ((d:ℝ)-1)*(b-a)/(b+a) := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((b+a)/(b-a))
  refine ⟨n+3,by omega,?_⟩
  apply (lt_div_iff₀ (by linarith only [ha,hab] : 0 < b+a)).2
  have ht := (div_lt_iff₀ (sub_pos.mpr hab)).mp hn
  push_cast
  linarith only [ht,hab]

theorem wrapped_leaf (h x : X → ℝ) {i j : X} (he : h i = h j) :
    spread h (spread h x) i - spread h (spread h x) j = h i^2 * (x i - x j) := by
  unfold spread
  rw [he]
  ring

end Rising.BinaryGram
end
