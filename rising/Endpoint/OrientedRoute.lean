import Endpoint.RouteAssembler
import Endpoint.TerminalDecode

/-! # An oriented route with the likelihood of its terminal lifts -/

open Finset ColoringFiveQuarters Endpoint.Routing Endpoint.External Endpoint.External.Route
  Endpoint.External.RouteModel
open scoped Classical
noncomputable section

namespace Endpoint.TerminalForest.Model

universe u

variable {V H : Type u} [Fintype V] [LinearOrder V] [Fintype H]
  {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ} [NeZero q]
  {f : (V → ℕ) → ℝ} {p : RevealProfile H} {k₀ : ℕ}
  {t : TerminalLaw G q f p k₀} (M : Model t)
  {P : BlockPartition G q} {A L : ℕ} {a B : ℝ}


structure Oriented (A L : ℕ) (a B : ℝ) (b₀ : Fin P.blocks)
    (e : Fin M.edges.count) (s : Bool) (u : Fin t.lifts) (R : Setup P) : Prop where
  valid : R.Valid
  numeric : R.Numeric A
  donors : ∀ l ∈ R.chain.runs 0 R.tD R.init, R.DonorInputs (R.at' l R.tD).1
  base : R.X = (t.joint.base u).val
  first : R.a = (M.first e s).val
  second : R.b = (M.second e s).val
  tree : R.T = M.tree e s
  small : R.T.card ≤ L
  size : (R.T.card : ℝ) + R.bList.length ≤ B
  lift : ∀ l ∈ R.chain.runs 0 R.len R.init,
    ∃ v : Fin t.lifts, (t.joint.base v).val = (R.toMeeting l b₀).dagger ∧
      t.outcome v = M.edges.finish e (!s)
  factor : ∀ l ∈ R.chain.runs 0 R.len R.init, ∀ v : Fin t.lifts,
    (t.joint.base v).val = (R.toMeeting l b₀).dagger → t.history v = t.history u →
    Nonempty (HistoryFactor G q t.joint.joint u v R.a R.b R.T R.bList
      (R.at' l R.nB).1 R.X a q)

variable {J : ℝ} (h : M.edges.IncidenceBound J) (good : Fin M.edges.count → Fin t.lifts → Bool)
local notation "Z" => (M.edges.lifts h good)

/-- The choice of a setup at each endpoint may retain extra information
needed to count the reverse records. Only active setups occur in the paths. -/
theorem route_family (hA : 0 < A) (b₀ : Fin P.blocks)
    (Q : Fin M.edges.count → Bool → Fin t.lifts → Setup P → Prop)
    (loc : ∀ e s u, t.outcome u = M.edges.finish e s → good e u = true →
      ∃ R, M.Oriented A L a B b₀ e s u R ∧ Q e s u R) :
    ∃ F : RouteFamily M.edges h good P, F.A = A ∧ F.b₀ = b₀ ∧
      M.Aligned F ∧
      (∀ i, (F.meet i).T.card ≤ L) ∧
      (∀ i, ((F.meet i).T.card : ℝ) + (F.meet i).clearList.length ≤ B) ∧
      (∀ i, Nonempty (HistoryFactor G q t.joint.joint (F.src i) (F.dst i) (F.meet i).a
        (F.meet i).b (F.meet i).T (F.meet i).clearList (F.meet i).clearColor (F.meet i).x a q)) ∧
      ∀ e u, (Z).source e u ≠ 0 → Q e ((Z).side e) u (F.setup e u) := by
  let Q' := fun e u (R : Setup P) =>
    M.Oriented A L a B b₀ e ((Z).side e) u R ∧ Q e ((Z).side e) u R
  have hloc : ∀ e u, (Z).source e u ≠ 0 →
      ∃ R, M.edges.LocalRoute h good A b₀ e u R ∧ Q' e u R := by
    intro e u hu
    obtain ⟨h₁,h₂⟩ := M.edges.active_outcome h good hu
    obtain ⟨R,r,hr⟩ := loc e _ u h₁ h₂
    exact ⟨R,⟨r.valid,r.numeric,r.donors,r.base,r.lift⟩,r,hr⟩
  obtain ⟨F,hF,he,hQ⟩ := M.edges.assemble h good hA b₀ Q' hloc
  have hR (i : Fin F.count) := (hQ _ _ (F.active i).1).1
  refine ⟨F,hF,he,?_,fun i => (hR i).small,fun i => (hR i).size,?_,
    fun e u hu => (hQ e u hu).2⟩
  · intro e u hu
    have H' := (hQ e u hu).1
    exact ⟨H'.first,H'.second,H'.tree⟩
  · intro i
    subst b₀
    exact (hR i).factor _ (F.active i).2 _ (F.base_dst' i) (M.edges.same_history h good F i)

end Endpoint.TerminalForest.Model
