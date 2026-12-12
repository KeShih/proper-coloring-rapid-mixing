import Endpoint.Masks

/-! # Using one assignment type for all residual frames

The positive mass of each extended law is on its proper colorings.
All values away from there are copied from a single proper coloring,
so the pointwise normalization of the report distribution is preserved.
-/

open Finset
open scoped Classical
noncomputable section

namespace Endpoint.Masks.Parent

variable {X Y : Type*} [Fintype X] [Fintype Y] {s : Finset X}
    (P : Parent ↥s Y) (h : s.Nonempty)

def retract (h : s.Nonempty) (x : X) : ↥s :=
  if hx : x ∈ s then ⟨x,hx⟩ else ⟨h.choose,h.choose_spec⟩

def extendMass (x : X) : ℝ := if x ∈ s then P.μ (retract h x) else 0

lemma extend_avg (g : ↥s → ℝ) :
    avg (P.extendMass h) (fun x => g (retract h x)) = avg P.μ g := by
  unfold avg extendMass
  simp only [ite_mul, zero_mul, ← sum_filter]
  rw [show univ.filter (fun x => x ∈ s) = s by ext; simp,
    ← sum_coe_sort s (fun x => P.μ (retract h x) * g (retract h x))]
  exact sum_congr rfl fun x _ => by simp [retract, x.property]

def extend : Parent X Y where
  μ := P.extendMass h
  F x := P.F (retract h x)
  p x := P.p (retract h x)
  e := P.e
  d := P.d
  H x := P.H (retract h x)
  t x := P.t (retract h x)
  regular x := P.regular (retract h x)
  μ_nonneg x := by unfold extendMass; split <;> simp [P.μ_nonneg]
  μ_sum := by simpa only [avg, mul_one, P.μ_sum] using P.extend_avg h (fun _ => 1)
  p_nonneg x := P.p_nonneg _
  p_sum x := P.p_sum _
  conditional y := by
    have he := P.extend_avg h (fun x => P.p x y * (P.F x - P.e y))
    simp only [avg, ← mul_assoc] at he
    exact he.trans (P.conditional y)
  t_nonneg x := P.t_nonneg _
  t_le x := P.t_le _
  support x := P.support _
  exact_on_regular x hx := by
    rw [P.extend_avg h P.F]
    exact P.exact_on_regular _ hx

lemma extend_covariance : (P.extend h).covariance = P.covariance :=
  P.extend_avg h (fun x => avg (P.p x) (fun y => (P.F x - P.e y) * P.H x y))

lemma extend_cost : (P.extend h).cost = P.cost :=
  P.extend_avg h (fun x => avg (P.p x) (fun y => P.H x y ^ 2 / P.t x y))

lemma extend_g : (P.extend h).g = P.g := by
  funext y
  simp only [g, extend, P.extend_avg h P.F]

lemma extend_loss : (P.extend h).loss = P.loss := by
  unfold loss
  rw [P.extend_g h]
  exact P.extend_avg h (fun x => avg (P.p x) (fun y => P.g y ^ 2))

lemma extend_error : (P.extend h).error = P.error :=
  P.extend_avg h (fun x => avg (P.p x) fun y =>
    P.t x y * (P.e y - P.d) ^ 2 + P.exceptional x)

end Endpoint.Masks.Parent
end
