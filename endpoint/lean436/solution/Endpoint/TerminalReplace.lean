import Endpoint.TerminalActual

/-! # Lifts of an alternative original coloring with fixed history and pins -/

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

local notation "I" => (indexed G h f d j D H b n k₀)

def recordFactor (r : R) (z : P) : ℝ :=
  if (A).accept d j D H b n r then
    PinLaw.weight ((A).pinCandidates d j H r) k₀ z.1 / (A).space.card else 0

omit [Fintype S] in
theorem recordFactor_nonneg (r : R) (z : P) : 0 ≤ recordFactor G h d j D H b n k₀ r z :=
  ite_nonneg (div_nonneg (PinLaw.weight_nonneg _ _ _) (by positivity)) le_rfl

theorem mass_factor (r : R) (z : P) (x : X)
    (hx : (J).output r x ∈ (A).pinSpace d j r z) :
    (J).mass (x,r,z) = recordFactor G h d j D H b n k₀ r z *
      (A).joint d j r ((natEquiv G h).symm x).val := by
  have he := (PinLaw.mem_space.mp hx).2
  simp only [JointExperiment.mass, jointLift, PinLaw.kernel, recordFactor] at he ⊢
  rw [if_pos he]
  split <;> ring

/-- An admissible alternative original coloring with a controlled likelihood
has a positive lift at the original record, with exactly the same pin factor. -/
theorem replace_lift (u : (J).Support) (y : X) {K : ℝ} (hK : 0 ≤ K)
    (hy : (J).output u.val.2.1 y ∈ (A).pinSpace d j u.val.2.1 u.val.2.2)
    (hr : (A).joint d j u.val.2.1 ((natEquiv G h).symm u.val.1).val ≤
      K * (A).joint d j u.val.2.1 ((natEquiv G h).symm y).val) :
    ∃ v : (J).Support, v.val.1 = y ∧ v.val.2 = u.val.2 ∧
      (J).lift.joint u ≤ K * (J).lift.joint v := by
  let t := (y,u.val.2)
  have hb : (J).mass u.val ≤ K * (J).mass t := by
    rw [show (J).mass u.val = _ from mass_factor G h f d j D H b n k₀ _ _ _
      (jointLift_mem G h f d j D H b n k₀ u)]
    change _ ≤ K * (J).mass (y,u.val.2.1,u.val.2.2)
    rw [mass_factor G h f d j D H b n k₀ _ _ _ hy,mul_left_comm K]
    exact mul_le_mul_of_nonneg_left hr (recordFactor_nonneg G h d j D H b n k₀ _ _)
  have ht : 0 < (J).mass t := by
    by_contra! hn
    exact (u.property.trans_le hb).not_ge (mul_nonpos_of_nonneg_of_nonpos hK hn)
  exact ⟨⟨t,ht⟩, rfl, rfl, hb⟩

local notation "L" => (actualLaw G h f d j D H b n k₀)
local notation "e" => (Fintype.equivFin (JointExperiment.Support J))

/-- The record includes all test choices, and the pin observation includes
both the sampled set and the observed colors. -/
theorem actual_unique {u v : Fin (L).lifts}
    (hx : (L).joint.base u = (L).joint.base v) (hr : (L).history u = (L).history v) : u = v := by
  apply (e).symm.injective
  apply Subtype.ext
  apply Prod.ext hx
  apply Prod.ext
  · have hh := congrArg Prod.fst hr
    exact hh
  · exact (Fintype.equivFin P).injective (congrArg Prod.snd hr)

theorem actual_replace (u : Fin (L).lifts) (y : X) {K : ℝ} (hK : 0 ≤ K)
    (hy : (J).output ((L).history u).1 y ∈
      (A).pinSpace d j ((L).history u).1 ((Fintype.equivFin P).symm ((L).history u).2))
    (hr : (A).joint d j ((L).history u).1 ((natEquiv G h).symm ((L).joint.base u)).val ≤
      K * (A).joint d j ((L).history u).1 ((natEquiv G h).symm y).val) :
    ∃ v : Fin (L).lifts, (L).joint.base v = y ∧ (L).history v = (L).history u ∧
      (L).label v = Fintype.equivFin (V → Fin q) ((J).output ((L).history u).1 y) ∧
      (L).joint.joint u ≤ K * (L).joint.joint v := by
  let i := (e).symm u
  change (J).output i.val.2.1 y ∈ (A).pinSpace d j i.val.2.1
    ((Fintype.equivFin P).symm (Fintype.equivFin P i.val.2.2)) at hy
  rw [Equiv.symm_apply_apply] at hy
  obtain ⟨v,hx,hz,hb⟩ := replace_lift G h f d j D H b n k₀ i y hK hy hr
  refine ⟨(e) v, ?_⟩
  change ((e).symm ((e) v)).val.1 = y ∧
    ((((e).symm ((e) v)).val.2.1,Fintype.equivFin P ((e).symm ((e) v)).val.2.2) =
      (i.val.2.1,Fintype.equivFin P i.val.2.2)) ∧
    Fintype.equivFin (V → Fin q) ((J).output ((e).symm ((e) v)).val.2.1
      ((e).symm ((e) v)).val.1) = Fintype.equivFin (V → Fin q) ((J).output i.val.2.1 y) ∧
    (J).lift.joint i ≤ K * (J).lift.joint ((e).symm ((e) v))
  rw [Equiv.symm_apply_apply, hx, hz]
  exact ⟨rfl,rfl,rfl,hb⟩

end Endpoint.History.Frame
