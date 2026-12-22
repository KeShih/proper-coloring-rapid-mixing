import FactorWalk
import WeakResolvent

/-!
# The spectral condition supplies the walk certificate

The non-backtracking step changes port at the current site, then changes
port in the next factor. Arguments may be repeated after contraction.
-/

open scoped Matrix.Norms.Operator
open Rising.Resolvent
open Finset
noncomputable section
namespace Rising.Factors.Data

variable {E V : Type*} [Fintype E] [DecidableEq E] [DecidableEq V] (D : Data E V)

def nb (u : E → ℝ) : Matrix E E ℝ := Matrix.of fun e j =>
  ∑ f ∈ D.nextSet e, if j ∈ D.rest f then u f else 0

def reheight (x : E → ℝ) : Data E V :=
  {D with x := x, s := fun i => 1 + ∑ f ∈ D.near i, D.a f * ∑ j ∈ D.rest f, x j}

theorem row (u x : E → ℝ) (e : E) :
    ∑ j, D.nb u e j * x j = ∑ f ∈ D.nextSet e, u f * ∑ j ∈ D.rest f, x j := by
  simp only [nb,Matrix.of_apply,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun f _ => ?_
  simp only [ite_mul,zero_mul,← sum_filter,mul_sum]
  have h : univ.filter (fun j => j ∈ D.rest f) = D.rest f := by ext; simp
  rw [h]

theorem nb_nonneg {u : E → ℝ} (hu : ∀ e, 0 ≤ u e) (e j : E) : 0 ≤ D.nb u e j := by
  refine sum_nonneg fun f _ => ?_
  split
  · exact hu _
  · exact le_rfl

theorem nb_mono {u : E → ℝ} {c : ℝ} (h : ∀ e, D.a e ≤ c*u e) (e j : E) :
    D.nb D.a e j ≤ c * D.nb u e j := by
  simp only [nb,Matrix.of_apply,mul_sum]
  refine sum_le_sum fun f _ => ?_
  split
  · exact h _
  · simp

structure Geometry : Prop where
  k2 : 2 ≤ D.k
  mem : ∀ e, e ∈ D.ports e
  same : ∀ e, ∀ f ∈ D.ports e, D.ports f = D.ports e
  equal : ∀ e, ∀ f ∈ D.ports e, D.a f = D.a e
  size : ∀ e, 1 ≤ D.ct e ∧ D.ct e ≤ D.k - 1
  ap : ∀ e, 0 < D.a e
  alt : ∀ e, D.a e < 1

variable {D} {u : E → ℝ} {c : ℝ}

theorem Geometry.valid (h : D.Geometry) (hu : ∀ e, 0 ≤ u e)
    (hc : 0 < c) (hc1 : c < 1) (ha : ∀ e, D.a e ≤ c*u e)
    (hr : spectralRadius ℂ (complexify (D.nb u)) ≤ 1) :
    ∃ x, (D.reheight x).Valid := by
  obtain ⟨x,hx,he⟩ := heights (D.nb_nonneg (fun e => (h.ap e).le))
    (D.nb_nonneg hu) hc hc1 (D.nb_mono ha) hr
  refine ⟨x,h.k2,h.mem,h.same,h.equal,h.size,h.ap,h.alt,fun i => lt_of_lt_of_le zero_lt_one
    (hx i), fun i => rfl, ?_⟩
  intro e
  have hm : e ∈ D.near (D.site e) := by simp [near]
  have hh := he e
  rw [row] at hh
  change (1 + ∑ f ∈ D.near (D.site e), D.a f * ∑ j ∈ D.rest f, x j) =
    x e + D.a e * ∑ j ∈ D.rest e, x j
  rw [← add_sum_erase _ _ hm]
  unfold nextSet at hh
  linarith only [hh]

/-- The input radius may equal one. Only the rational approximation
encoded by D.a is shrunk. The bound holds at every positive time. -/
theorem Geometry.walk_bound (h : D.Geometry) (hu : ∀ e, 0 ≤ u e)
    (hc : 0 < c) (hc1 : c < 1) (ha : ∀ e, D.a e ≤ c*u e)
    (hr : spectralRadius ℂ (complexify (D.nb u)) ≤ 1) :
    ∃ (x : E → ℝ) (head : E → E),
      let A := D.reheight x
      A.Valid ∧ Plan A head ∧
      ∀ z : ℝ, 0 < z → z ≤ 1 → ∀ (n : ℕ) (i : V),
        A.stop head i + (∑ f ∈ A.near i, A.step z (A.walk z head n) f) ≤ A.K z * A.s i := by
  obtain ⟨x,hx⟩ := h.valid hu hc hc1 ha hr
  obtain ⟨head,hp⟩ := hx.plan
  exact ⟨x,head,hx,hp,fun _ hz hz1 => hx.start_envelope hp hz hz1⟩

end Rising.Factors.Data
end
