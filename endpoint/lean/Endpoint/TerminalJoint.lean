import Endpoint.TerminalSupport
import Endpoint.PinLawProfile
import Endpoint.PinLawProject
import Endpoint.FrameEquiv

/-! # Joint lift for accepted records and their true pins -/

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

def jointLift : JointExperiment X R (PinLaw.Pin V (Fin q)) (V → Fin q) where
  branch x r := if (A).accept d j D H b n r then
    (A).joint d j r ((natEquiv G h).symm x).val / (A).space.card else 0
  output r x := project d (schedule j r) r.2 ((natEquiv G h).symm x).val
  kernel r x z := PinLaw.kernel ((A).pinCandidates d j H r) k₀
    (project d (schedule j r) r.2 ((natEquiv G h).symm x).val) z
  value := (A).endMean d j F
  nonneg x r := ite_nonneg (div_nonneg ((A).joint_nonneg d j r _) (by positivity)) le_rfl
  kernel_nonneg _ _ _ := PinLaw.kernel_nonneg _ _ _ _
  total _ _ := PinLaw.sum_kernel _ _ _

local notation "J" => (jointLift G h f d j D H b n k₀)

theorem jointLift_mem (t : (J).Support) :
    (J).output t.val.2.1 t.val.1 ∈ (A).pinSpace d j t.val.2.1 t.val.2.2 := by
  have ht : (J).branch t.val.1 t.val.2.1 * (J).kernel t.val.2.1 t.val.1 t.val.2.2 ≠ 0 :=
    t.property.ne'
  obtain ⟨hb,hk⟩ := mul_ne_zero_iff.mp ht
  refine PinLaw.kernel_mem ((A).joint_project_mem d j _ _ ((natEquiv G h).symm t.val.1).property ?_) hk
  intro hz
  simp [jointLift,hz] at hb

theorem jointLift_load (ht : n ≤ Fintype.card S) (x : X) :
    Routing.load (J).lift.joint (J).lift.base x ≤ 1 / (Ω G (unifList q)).card := by
  rw [JointExperiment.load]
  have he : (A).space.card = (Ω G (unifList q)).card := by
    simpa using Fintype.card_congr (natEquiv G h)
  calc
    _ ≤ ∑ r : R, (A).joint d j r ((natEquiv G h).symm x).val / (A).space.card := by
      refine sum_le_sum fun r _ => ?_
      simp only [jointLift]
      split
      · exact le_rfl
      · exact div_nonneg ((A).joint_nonneg d j r _) (by positivity)
    _ = _ := by rw [← sum_div, (A).joint_sum d j ht ((natEquiv G h).symm x).property, he]

theorem jointLift_mean (r : R) (g : X → ℝ) :
    ∑ x, (J).branch x r * g x =
      if (A).accept d j D H b n r then
        (∑ x : ↥(A).space, (A).joint d j r x.val * g (natEquiv G h x)) / (A).space.card
      else 0 := by
  rw [← (natEquiv G h).sum_comp (fun x => (J).branch x r * g x)]
  by_cases hr : (A).accept d j D H b n r
  · simp only [jointLift,hr,if_true,Equiv.symm_apply_apply,div_mul_eq_mul_div,sum_div]
  · simp [jointLift,hr]

theorem jointLift_loss (r : R) :
    let P := (A).acceptedProfile d j F D H b n
    P.μ r * P.loss r =
      ∑ t : (J).Support with t.val.2.1 = r,
        (J).lift.joint t * (f ((J).lift.base t) - (J).lift.F t) ^ 2 := by
  let g := fun x : X => (f x - (J).value r ((J).output r x)) ^ 2
  have he := (J).history_sum r g
  rw [jointLift_mean] at he
  dsimp only
  refine Eq.trans ?_ (he.symm.trans ?_)
  · by_cases ha : (A).accept d j D H b n r
    · simp only [acceptedProfile,ha,if_true,historyError_weight,jointError,finE]
      rw [← sum_attach, attach_eq_univ]
      simp only [g,jointLift,Equiv.symm_apply_apply,natEquiv_apply]
    · simp [acceptedProfile,ha]
  · refine sum_congr ?_ ?_
    · ext t
      simp only [mem_filter]
    · intro t ht
      have hr := (mem_filter.mp ht).2
      subst r
      rfl

end Endpoint.History.Frame
