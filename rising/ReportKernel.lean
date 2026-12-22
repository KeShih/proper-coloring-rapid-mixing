import ReportGap

/-!
# The report-and-resample chain

A finite report has positive total probability on the chosen record space.
The transition first samples a record, then a fresh configuration given
that record. The estimates on the reporting schedule are separated from
the identities for this final kernel.
-/

open Finset
noncomputable section
namespace Rising.Flow

variable {X Y : Type*} [Fintype X] [Fintype Y]
variable (μ : X → ℝ) (Q : X → Y → ℝ)

def mass (y : Y) := ∑ x, μ x * Q x y
def moment (f : X → ℝ) (y : Y) := ∑ x, μ x * Q x y * f x
def second (f : X → ℝ) := ∑ x, μ x * f x ^ 2

def chain (x v : X) :=
  ∑ y, Q x y * (μ v * Q v y / mass μ Q y)

def quadratic (K : X → X → ℝ) (f : X → ℝ) :=
  ∑ x, ∑ v, μ x * K x v * f x * f v

def energy (K : X → X → ℝ) (f : X → ℝ) :=
  (∑ x, ∑ v, μ x * K x v * (f x - f v) ^ 2) / 2

structure Channel : Prop where
  pn : ∀ x, 0 ≤ μ x
  prob : ∑ x, μ x = 1
  nn : ∀ x y, 0 ≤ Q x y
  rows : ∀ x, ∑ y, Q x y = 1
  hit : ∀ y, 0 < mass μ Q y

variable {μ Q}

theorem Channel.nonnegative (h : Channel μ Q) (x v : X) : 0 ≤ chain μ Q x v :=
  sum_nonneg fun _ _ => mul_nonneg (h.nn _ _) (div_nonneg
    (mul_nonneg (h.pn _) (h.nn _ _)) (h.hit _).le)

theorem Channel.stochastic (h : Channel μ Q) (x : X) : ∑ v, chain μ Q x v = 1 := by
  unfold chain
  rw [sum_comm,← h.rows x]
  refine sum_congr rfl fun y _ => ?_
  rw [← mul_sum,← sum_div]
  change Q x y * (mass μ Q y / mass μ Q y) = _
  rw [div_self (h.hit y).ne',mul_one]

theorem reversible (μ : X → ℝ) (Q : X → Y → ℝ) (x v : X) :
    μ x * chain μ Q x v = μ v * chain μ Q v x := by
  unfold chain
  rw [mul_sum,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem explained (μ : X → ℝ) (Q : X → Y → ℝ) (f : X → ℝ) :
    quadratic μ (chain μ Q) f = ∑ y, moment μ Q f y ^ 2 / mass μ Q y := by
  have hh (x : X) : ∑ v, μ x * chain μ Q x v * f x * f v =
      ∑ y, μ x * Q x y * f x * (moment μ Q f y / mass μ Q y) := by
    unfold chain moment
    simp only [sum_div,mul_sum,sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  unfold quadratic
  simp_rw [hh]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← sum_mul]
  change moment μ Q f y * (moment μ Q f y / mass μ Q y) = _
  ring

theorem Channel.psd (h : Channel μ Q) (f : X → ℝ) :
    0 ≤ quadratic μ (chain μ Q) f := by
  rw [explained]
  exact sum_nonneg fun y _ => div_nonneg (sq_nonneg _) (h.hit _).le

theorem Channel.energy_eq (h : Channel μ Q) (f : X → ℝ) :
    energy μ (chain μ Q) f = second μ f - ∑ y, moment μ Q f y ^ 2 / mass μ Q y := by
  have ha : (∑ x, ∑ v, μ x * chain μ Q x v * f x ^ 2) = second μ f := by
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_mul,← mul_sum,h.stochastic,mul_one]
  have hb : (∑ x, ∑ v, μ x * chain μ Q x v * f v ^ 2) = second μ f := by
    rw [sum_comm,← ha]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [reversible μ Q i j]
  rw [← explained,energy,← ha]
  have he (x v : X) : μ x * chain μ Q x v * (f x-f v)^2 =
      μ x * chain μ Q x v * f x ^ 2 + μ x * chain μ Q x v * f v ^ 2 -
      2 * (μ x * chain μ Q x v * f x * f v) := by ring
  simp only [he,sum_sub_distrib,sum_add_distrib,← mul_sum]
  rw [hb,ha]
  unfold quadratic
  ring

end Rising.Flow
end
