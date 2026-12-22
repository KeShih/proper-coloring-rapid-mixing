import Mathlib

/-!
# A finite-dimensional estimate for the rank truncation

All inner products use the given site probabilities. Zero-probability
coordinates are harmless for these inequalities. The dimension estimate
bounds the number of orthonormal directions on which the quadratic form
is positive. A separate bound gives the approximation error on the
orthogonal complement of the kept directions.
-/

open Finset
noncomputable section
namespace Rising.RankCut

variable {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I]

def ip (q f g : Y → ℝ) := ∑ y, q y * (f y * g y)

def op (q : Y → ℝ) (W : X → Y → ℝ) (g : Y → ℝ) (x : X) := ip q (W x) g

theorem sq (q f : Y → ℝ) (hq : ∀ y, 0 ≤ q y) : 0 ≤ ip q f f :=
  sum_nonneg fun y _ => mul_nonneg (hq y) (mul_self_nonneg _)

theorem difference (q f g : Y → ℝ) :
    ip q (f-g) (f-g) = ip q f f - 2*ip q f g + ip q g g := by
  simp only [ip,Pi.sub_apply,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem exchange (q f : Y → ℝ) (e : I → Y → ℝ) (c : I → ℝ) :
    ip q f (fun y => ∑ i, c i * e i y) = ∑ i, c i * ip q f (e i) := by
  simp only [ip,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem symm (q f g : Y → ℝ) : ip q f g = ip q g f := by
  unfold ip
  exact sum_congr rfl fun _ _ => by ring

theorem bessel [DecidableEq I] (q f : Y → ℝ) (e : I → Y → ℝ) (hq : ∀ y, 0 ≤ q y)
    (orth : ∀ i j, ip q (e i) (e j) = if j=i then 1 else 0) :
    (∑ i, ip q f (e i) * ip q f (e i)) ≤ ip q f f := by
  let c (i) := ip q f (e i)
  let g (y) := ∑ i, c i * e i y
  have he (i) : ip q g (e i) = c i := by
    rw [symm]
    unfold g
    rw [exchange]
    simp [orth]
  have h : ip q g g = ∑ i, c i * c i := by
    exact (exchange q g e c).trans (sum_congr rfl fun i _ => by rw [he])
  have hz : ip q f g = ∑ i, c i * c i := exchange q f e c
  have hn := sq q (f-g) hq
  rw [difference,h,hz] at hn
  change (∑ i, c i * c i) ≤ _
  linarith only [hn]

theorem energy [DecidableEq I] (p : X → ℝ) (q : Y → ℝ) (W : X → Y → ℝ)
    (e : I → Y → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (sp : ∑ i, p i = 1) (sq' : ∑ j, q j = 1)
    (hw : ∀ i j, |W i j| ≤ 2)
    (orth : ∀ i j, ip q (e i) (e j) = if j=i then 1 else 0) :
    (∑ i, ip p (op q W (e i)) (op q W (e i))) ≤ 4 := by
  have row (x : X) : ip q (W x) (W x) ≤ 4 := by
    calc
      _ ≤ ∑ y, q y * 4 := by
        refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (hq y)
        have hh := pow_le_pow_left₀ (abs_nonneg _) (hw x y) 2
        rw [sq_abs] at hh
        linarith only [hh]
      _ = 4 := by rw [← sum_mul,sq',one_mul]
  simp only [ip]
  rw [sum_comm]
  calc
    _ ≤ ∑ x, p x * 4 := by
      refine sum_le_sum fun x _ => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left ((bessel q (W x) e hq orth).trans (row x)) (hp x)
    _ = 4 := by rw [← sum_mul,sp,one_mul]

theorem dimension [DecidableEq I] (p : X → ℝ) (q : Y → ℝ) (W : X → Y → ℝ)
    (e : I → Y → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (sp : ∑ i, p i = 1) (sq' : ∑ j, q j = 1) (hw : ∀ i j, |W i j| ≤ 2)
    (orth : ∀ i j, ip q (e i) (e j) = if j=i then 1 else 0)
    (s : ℕ) (above : ∀ i, 1/(4:ℝ)^s < ip p (op q W (e i)) (op q W (e i))) :
    Fintype.card I ≤ 4^(s+1) := by
  have ht : ∑ _i : I, 1/(4:ℝ)^s ≤ 4 :=
    (sum_le_sum fun i _ => (above i).le).trans (energy p q W e hp hq sp sq' hw orth)
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),
    ← pow_succ'] at ht
  exact_mod_cast ht

theorem projection (p : X → ℝ) (q : Y → ℝ) (W : X → Y → ℝ) (hq : ∀ j, 0 ≤ q j)
    (f g : Y → ℝ) (s : ℕ) (perp : ip q (f-g) g = 0)
    (below : ip p (op q W (f-g)) (op q W (f-g)) ≤ (1/4:ℝ)^s * ip q (f-g) (f-g)) :
    ip p (op q W f - op q W g) (op q W f - op q W g) ≤ (1/4:ℝ)^s * ip q f f := by
  have he : op q W f - op q W g = op q W (f-g) := by
    funext x
    simp [op,ip,mul_sub,sum_sub_distrib]
  rw [he]
  refine below.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have h : ip q f g - ip q g g = 0 := by
    simpa [ip,sub_mul,mul_sub,sum_sub_distrib] using perp
  rw [difference]
  linarith only [h,sq q g hq]

end Rising.RankCut
end
