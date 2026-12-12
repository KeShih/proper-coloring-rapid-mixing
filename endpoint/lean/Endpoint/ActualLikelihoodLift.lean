import Endpoint.ActualLikelihoodFactor
import Endpoint.TerminalReplace
import Endpoint.External.RouteJoint

/-! # The likelihood associated with an actual terminal lift -/

open Finset ColoringFiveQuarters Endpoint.Order Endpoint.External.Route
open scoped Classical
noncomputable section

namespace Endpoint.History.Frame

universe u

variable {V S : Type u} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
  {q : ℕ} [NeZero q] (G : SimpleGraph V) [DecidableRel G.Adj]
  (h : ∀ i, G.degree i < Fintype.card (Fin q)) (f : (V → ℕ) → ℝ)
  (d : Fin q) (j : S ↪ V) (D : ℝ) (H : Finset V) (b : ℝ) (n k₀ : ℕ)

local notation "A" => (initial G h)
local notation "X" => {x // x ∈ Ω G (unifList q)}
local notation "R" => (Record S V (Fin q) n)
local notation "J" => (jointLift G h f d j D H b n k₀)
local notation "P" => (PinLaw.Pin V (Fin q))
local notation "L" => (actualLaw G h f d j D H b n k₀)
local notation "e" => (Fintype.equivFin (JointExperiment.Support J))

omit [Fintype S] [DecidableEq S] in
theorem as_fin_color (x : X) : ((natEquiv G h).symm x).val = finColor q x.val := by
  funext i
  apply Fin.ext
  have hi : x.val i < q := mem_range.mp (((mem_Ω_iff ..).mp x.property).1 i)
  exact (finOf_val hi).symm

omit [NeZero q] in
theorem lifted_mass_ne (u : (J).Support) :
    (A).mass d (schedule j u.val.2.1) u.val.2.1.2 ≠ 0 ∧
      Small G j D (selected u.val.2.1.1) := by
  let r := u.val.2.1
  let x := (natEquiv G h).symm u.val.1
  have hm := u.property.ne'
  rw [show (J).mass u.val = _ from mass_factor G h f d j D H b n k₀ _ _ _
    (jointLift_mem G h f d j D H b n k₀ u)] at hm
  have ha : (A).accept d j D H b n r := by
    by_contra hn
    exact left_ne_zero_of_mul hm (if_neg hn)
  refine ⟨?_,ha.1⟩
  have hp : (A).path d (schedule j r) r.2 x.val ≠ 0 :=
    right_ne_zero_of_mul (right_ne_zero_of_mul hm)
  have hs : 0 < ∑ σ ∈ (A).space, (A).path d (schedule j r) r.2 σ :=
    sum_pos' (fun σ _ => (A).path_nonneg d _ _ σ)
      ⟨x.val,x.property,((A).path_nonneg d _ _ _).lt_of_ne hp.symm⟩
  have hn : 0 < (A).space.card := card_pos.mpr ⟨x.val,x.property⟩
  exact (div_pos hs (Nat.cast_pos.mpr hn)).ne'

def jointPrefactor (r : R × Fin (Fintype.card P)) : ℝ :=
  recordFactor G h d j D H b n k₀ r.1 ((Fintype.equivFin P).symm r.2) * tupleWeight S n

omit [NeZero q] in
theorem jointPrefactor_nonneg (r : R × Fin (Fintype.card P)) :
    0 ≤ jointPrefactor G h d j D H b n k₀ r :=
  mul_nonneg (recordFactor_nonneg G h d j D H b n k₀ _ _) (tuple_nonneg S n)

theorem actual_likelihood (u : Fin (L).lifts) :
    let r := (L).history u
    let F := (A).reportLog d j r.1
    (L).joint.joint u = jointPrefactor G h d j D H b n k₀ r *
      Routing.likelihood G F.erased F.past F.virtual F.report (finColor q ((L).joint.base u).val) := by
  let t := (e).symm u
  let F := (A).reportLog d j t.val.2.1
  change (J).mass t.val = (recordFactor G h d j D H b n k₀ t.val.2.1
    ((Fintype.equivFin P).symm (Fintype.equivFin P t.val.2.2)) * tupleWeight S n) *
    Routing.likelihood G F.erased F.past F.virtual F.report (finColor q t.val.1.val)
  rw [Equiv.symm_apply_apply, mul_assoc]
  have he := mass_factor G h f d j D H b n k₀ _ _ _ (jointLift_mem G h f d j D H b n k₀ t)
  rw [(A).joint_likelihood d j t.val.2.1 (fun _ => rfl)
    (lifted_mass_ne G h f d j D H b n k₀ t).1,as_fin_color] at he
  exact he

end Endpoint.History.Frame
end
