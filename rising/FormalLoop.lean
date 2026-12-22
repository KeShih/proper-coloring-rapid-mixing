import Mathlib

/-!
# Centered interactions by an exact change of variables

The identities hold over a commutative ring. In a truncated power
series ring the messages are invertible because their constant term
is one. No convergence of an iterative algorithm is assumed.
-/

open Finset
namespace Rising.FormalLoop

variable {R X Y : Type*} [CommRing R] [Fintype X] [Fintype Y]

def incoming (p : X → R) (T : X → Y → R) (y : Y) : R := ∑ x, p x * T x y
def edgeSum (p : X → R) (q : Y → R) (T : X → Y → R) :=
  ∑ x, ∑ y, p x * q y * T x y

theorem normalized (p : X → R) (q : Y → R) (T : X → Y → R) (b : X → R)
    {l : R} (hl : l * edgeSum p q T = 1)
    (hb : ∀ x, b x = p x * incoming q (Function.swap T) x * l) :
    ∑ x, b x = 1 := by
  simp only [hb,incoming,Function.swap,← sum_mul,mul_sum,← mul_assoc]
  rw [mul_comm]
  exact hl

/-- One orientation. The reverse statement follows by exchanging the two
alphabets and transposing the table. -/
theorem centered (p : X → R) (q : Y → R) (T : X → Y → R) (b : X → R)
    (r : X → R) (s : Y → R) (l : R)
    (hl : l * edgeSum p q T = 1)
    (hr : ∀ x, incoming q (Function.swap T) x * r x = 1)
    (hs : ∀ y, incoming p T y * s y = 1)
    (hb : ∀ x, b x = p x * incoming q (Function.swap T) x * l)
    (y : Y) :
    ∑ x, b x * (edgeSum p q T * T x y * r x * s y - 1) = 0 := by
  have h : ∀ x, b x * (edgeSum p q T * T x y * r x * s y) = p x * T x y * s y := by
    intro x
    rw [hb]
    calc
      _ = p x * T x y * s y * (l * edgeSum p q T) *
          (incoming q (Function.swap T) x * r x) := by ring
      _ = _ := by rw [hl,hr,mul_one,mul_one]
  simp only [mul_sub,mul_one,sum_sub_distrib,h,normalized p q T b hl hb,← sum_mul]
  exact sub_eq_zero.mpr (hs y)

omit [Fintype Y] in
theorem first_order (p : X → R) (U : X → Y → R) (z : R) (hp : ∑ x, p x = 1) (y : Y) :
    incoming p (fun x y => 1 + z * U x y) y = 1 + z * incoming p U y := by
  simp only [incoming,mul_add,mul_one,sum_add_distrib,hp,mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

/-- A product of normalized one-site weights and residual tables recovers
the original weight. Factors at the two ends of a directed edge are m
and n. Both families are indexed by the edge. -/
theorem cancellation {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (src dst : E → V) (a b Z : V → R) (T W L m n : E → R)
    (hb : ∀ i, Z i * b i = a i *
      (∏ e ∈ univ.filter (fun e => src e = i), m e) *
      ∏ e ∈ univ.filter (fun e => dst e = i), n e)
    (hw : ∀ e, W e * m e * n e = L e * T e) :
    ((∏ i, Z i) * (∏ i, b i)) * (∏ e, W e) =
      (∏ e, L e) * (∏ i, a i) * ∏ e, T e := by
  rw [← prod_mul_distrib]
  simp only [hb,prod_mul_distrib,prod_fiberwise]
  have he : (∏ e, W e) * (∏ e, m e) * (∏ e, n e) = (∏ e, L e) * ∏ e, T e := by
    rw [← prod_mul_distrib,← prod_mul_distrib,← prod_mul_distrib]
    exact prod_congr rfl fun e _ => hw e
  calc
    _ = (∏ i, a i) * ((∏ e, W e) * (∏ e, m e) * ∏ e, n e) := by ring
    _ = _ := by rw [he]; ring

end Rising.FormalLoop

