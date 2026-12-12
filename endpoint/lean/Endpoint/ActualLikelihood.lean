import Endpoint.ActualLikelihoodLift

/-! # The actual joint law supplies the common factor for opposite lifts -/

open Finset ColoringFiveQuarters Endpoint.Order Endpoint.External.Route
open scoped Classical
noncomputable section

namespace Endpoint.History.Frame
open ReportLaw

universe u

variable {V S : Type u} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
  {q : ℕ} [NeZero q] (G : SimpleGraph V) [DecidableRel G.Adj]
  (h : ∀ i, G.degree i < Fintype.card (Fin q)) (f : (V → ℕ) → ℝ)
  (d : Fin q) (j : S ↪ V) (D : ℝ) (H : Finset V) (b : ℝ) (n k₀ : ℕ)

local notation "A" => (initial G h)
local notation "J" => (jointLift G h f d j D H b n k₀)
local notation "P" => (PinLaw.Pin V (Fin q))
local notation "L" => (actualLaw G h f d j D H b n k₀)
local notation "E" => (Fintype.equivFin (JointExperiment.Support J))

variable (u : Fin (actualLaw G h f d j D H b n k₀).lifts)
  {a β : ℕ} {T : Finset V} {l : List V} {c : V → ℕ} {a₀ q₀ : ℝ}

abbrev sourceColor : V → ℕ := ((L).joint.base u).val
abbrev sourceRecord : Record S V (Fin q) n := ((L).history u).1
abbrev sourceLog := (A).reportLog d j ((L).history u).1

local notation "x" => (sourceColor G h f d j D H b n k₀ u)
local notation "r" => (sourceRecord G h f d j D H b n k₀ u)
local notation "F" => (sourceLog G h f d j D H b n k₀ u)

omit [NeZero q] in
theorem actual_cap (hD : D ≤ a₀ * q₀) (i : V) :
    ((G.neighborFinset i ∩ (F).past i).card : ℝ) ≤ a₀ * q₀ :=
  ((A).past_small d j r (lifted_mass_ne G h f d j D H b n k₀ ((E).symm u)).2 i).trans hD

/-- All tests refer to the actual ordered history of the source lift. -/
structure RecordedTests (a β : ℕ) (T : Finset V) (l : List V) (c : V → ℕ) (a₀ q₀ : ℝ) : Prop where
  floor : ∀ i ∈ (F).erased, 2 * (a₀ * q₀) ≤
    ((Reports.legal (G.neighborFinset i) (fun v => some (finColor q x v))).card : ℝ)
  pos : ∀ i ∈ (F).erased, ∀ v ∈ T ∪ l.toFinset, v ∉ (F).past i →
    ∀ e, tests ((F).report i) v ≠ .require e
  negT : ∀ i ∈ (F).erased, ∀ v ∈ T, v ∉ (F).past i →
    tests ((F).report i) v ≠ .forbid (Equiv.swap (finOf q a) (finOf q β) (finColor q x v))
  negB : ∀ i ∈ (F).erased, ∀ v ∈ l.toFinset, v ∉ (F).past i →
    tests ((F).report i) v ≠ .forbid (finColor q c v)

def actual_history_factor (v : Fin (L).lifts) (hD : D ≤ a₀*q₀)
    (hh : (L).history v = (L).history u)
    (hy : ((L).joint.base v).val = opposite a β T l c x)
    (ht : RecordedTests G h f d j D H b n k₀ u a β T l c a₀ q₀) :
    HistoryFactor G q (L).joint.joint u v a β T l c x a₀ q₀ where
  S := (F).erased
  past := (F).past
  virtual := (F).virtual
  report := (F).report
  κ := jointPrefactor G h d j D H b n k₀ ((L).history u)
  κ_nonneg := jointPrefactor_nonneg G h d j D H b n k₀ _
  src := actual_likelihood G h f d j D H b n k₀ u
  dst := by
    have he := actual_likelihood G h f d j D H b n k₀ v
    rw [hh,hy] at he
    exact he
  spare := fun i _ => h i
  floor := ht.floor
  cap := fun i _ => actual_cap G h f d j D H b n k₀ u hD i
  pos := ht.pos
  negT := ht.negT
  negB := ht.negB

/-- The report comparison yields an actual positive lift. The alternative
projected coloring must satisfy the same terminal pin observation. -/
theorem actual_opposite_lift {M : ℝ}
    (ho : OppositeInput G (unifList q) a β T l c x)
    (hD : D ≤ a₀*q₀) (ha : 0 < a₀) (hq : 0 < q₀) (hdeg : ∀ i, (G.degree i : ℝ) ≤ q₀)
    (ht : RecordedTests G h f d j D H b n k₀ u a β T l c a₀ q₀)
    (hM : (T.card : ℝ) + l.length ≤ M)
    (hy : (J).output r ⟨opposite a β T l c x,opposite_mem ho⟩ ∈
      (A).pinSpace d j r ((Fintype.equivFin P).symm ((L).history u).2)) :
    ∃ v : Fin (L).lifts, ((L).joint.base v).val = opposite a β T l c x ∧
      (L).history v = (L).history u ∧
      (L).label v = Fintype.equivFin (V → Fin q)
        ((J).output r ⟨opposite a β T l c x,opposite_mem ho⟩) ∧
      (L).joint.joint u ≤ Real.exp (M / a₀) * (L).joint.joint v := by
  let y : ↥(Ω G (unifList q)) := ⟨opposite a β T l c x,opposite_mem ho⟩
  have hp : (A).mass d (schedule j r) (r).2 ≠ 0 :=
    (lifted_mass_ne G h f d j D H b n k₀ ((E).symm u)).1
  have hr := route_ratio_nat ho (F).erased (F).past (F).virtual (F).report ha hq hdeg
    (fun i _ => h i) ht.floor (fun i _ => actual_cap G h f d j D H b n k₀ u hD i)
    ht.pos ht.negT ht.negB hM
  have hratio : (A).joint d j r ((natEquiv G h).symm ((L).joint.base u)).val ≤
      Real.exp (M / a₀) * (A).joint d j r ((natEquiv G h).symm y).val := by
    rw [as_fin_color, as_fin_color, (A).joint_likelihood d j r (fun _ => rfl) hp,
      (A).joint_likelihood d j r (fun _ => rfl) hp, mul_left_comm, mul_comm (Real.exp _)]
    exact mul_le_mul_of_nonneg_left hr (tuple_nonneg S n)
  obtain ⟨v,hv,h₁,h₂,h₃⟩ := actual_replace G h f d j D H b n k₀ u y
    (Real.exp_pos (M/a₀)).le hy hratio
  exact ⟨v,congrArg Subtype.val hv,h₁,h₂,h₃⟩

end Endpoint.History.Frame
end
