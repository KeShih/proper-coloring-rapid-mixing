import Endpoint.TerminalJoint

/-! # The conditional terminal label law -/

open Finset ColoringFiveQuarters
open scoped Classical
noncomputable section

namespace Endpoint.History.Frame

universe u

variable {V S : Type u} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
  {q : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
  (h : ∀ i, G.degree i < Fintype.card (Fin q)) (f : (V → ℕ) → ℝ)
  (d : Fin q) (j : S ↪ V) (D : ℝ) (H : Finset V) (b : ℝ) (n k₀ : ℕ)

local notation "A" => (initial G h)
local notation "F" => (fun x : V → Fin q => f (Fin.val ∘ x))
local notation "X" => {x // x ∈ Ω G (unifList q)}
local notation "R" => (Record S V (Fin q) n)

local notation "J" => (jointLift G h f d j D H b n k₀)
local notation "P" => (PinLaw.Pin V (Fin q))

def indexed : IndexedLaw G q f ((A).acceptedProfile d j F D H b n) k₀
    P (V → Fin q) (J).Support where
  prob := (A).pinMass d j F D H b n k₀
  nonneg := (A).pinMass_nonneg d j F D H b n k₀
  marginal := (A).pinMass_sum d j F D H b n k₀
  space := (A).pinSpace d j
  value := (A).endMean d j F
  variance := (A).pinMass_variance d j F D H b n k₀
  joint := (J).lift
  hist u := u.val.2.1
  pin u := u.val.2.2
  label u := (J).output u.val.2.1 u.val.1
  mem := jointLift_mem G h f d j D H b n k₀
  projected _ := rfl
  loss r := by
    refine (jointLift_loss G h f d j D H b n k₀ r).trans ?_
    refine sum_congr ?_ (fun _ _ => rfl)
    ext t
    simp only [mem_filter]

theorem branch_conditional (r : R) (g : (V → Fin q) → ℝ) :
    ∑ x, (J).branch x r * g ((J).output r x) =
      ((A).acceptedProfile d j F D H b n).μ r *
        finE ((A).endFrame d j r).space g := by
  rw [jointLift_mean]
  by_cases ha : (A).accept d j D H b n r
  · simp only [acceptedProfile, ha, if_true]
    have ht := (A).posterior d (schedule j r) r.2 g
    simp only [jointLift, Equiv.symm_apply_apply]
    unfold finE at ht
    rw [← sum_attach, attach_eq_univ] at ht
    unfold ord joint endFrame
    simp only [mul_assoc, ← mul_sum, mul_div_assoc]
    exact congrArg (Order.tupleWeight S n * ·) ht
  · simp [acceptedProfile, ha]

theorem pin_conditional (r : R) (z : P) (g : (V → Fin q) → ℝ) :
    ∑ t : (J).Support, (if t.val.2.1 = r ∧ t.val.2.2 = z then
      (J).lift.joint t * g ((J).output t.val.2.1 t.val.1) else 0) =
      (A).pinMass d j F D H b n k₀ r z * finE ((A).pinSpace d j r z) g := by
  have hh := (J).sum_lift (fun x i y => if i = r ∧ y = z then g ((J).output i x) else 0)
  simp only [mul_ite, mul_zero] at hh
  rw [hh, ← pinMass_conditional, ← branch_conditional G h f d j D H b n k₀ r]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single r]
  · rw [sum_eq_single z]
    · simp only [and_self, if_true, mul_assoc]
      rfl
    · intro y _ hy
      simp [hy]
    · simp
  · intro i _ hi
    simp [hi]
  · simp

end Endpoint.History.Frame
