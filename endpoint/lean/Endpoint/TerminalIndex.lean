import Endpoint.Terminal

/-! # Encoding the actual terminal law by finite indices -/

open Finset ColoringFiveQuarters
open scoped Classical
noncomputable section

namespace Endpoint

universe u

variable {W H : Type u} [Fintype W] [DecidableEq W] [Fintype H]
  {G : SimpleGraph W} [DecidableRel G.Adj] {q : ℕ}
  {f : (W → ℕ) → ℝ} {p : RevealProfile H} {k₀ : ℕ}

structure IndexedLaw (G : SimpleGraph W) [DecidableRel G.Adj] (q : ℕ)
    (f : (W → ℕ) → ℝ) (p : RevealProfile H) (k₀ : ℕ)
    (P X U : Type u) [Fintype P] [Fintype X] [Fintype U] where
  prob : H → P → ℝ
  nonneg : ∀ h z, 0 ≤ prob h z
  marginal : ∀ h, ∑ z, prob h z = p.μ h
  space : H → P → Finset X
  value : H → X → ℝ
  variance : ∀ h, p.μ h * p.W h (min (p.count h) k₀) =
    ∑ z, prob h z * finVar (space h z) (value h)
  joint : Routing.Lift ↥(Ω G (unifList q)) U
  hist : U → H
  pin : U → P
  label : U → X
  mem : ∀ u, label u ∈ space (hist u) (pin u)
  projected : ∀ u, joint.F u = value (hist u) (label u)
  loss : ∀ h, p.μ h * p.loss h =
    ∑ u with hist u = h, joint.joint u * (f (joint.base u) - joint.F u) ^ 2

namespace IndexedLaw

variable {P X U : Type u} [Fintype P] [Fintype X] [Fintype U]
  (D : IndexedLaw G q f p k₀ P X U)

omit [Fintype X] in
lemma var_map {Y : Type*} (e : X ≃ Y) (s : Finset X) (g : X → ℝ) :
    finVar (s.map e.toEmbedding) (g ∘ e.symm) = finVar s g := by
  simp only [finVar, finNormSq, finInner, finE, sum_map, card_map,
    Function.comp_apply, Equiv.toEmbedding_apply, Equiv.symm_apply_apply]

def encode : TerminalLaw G q f p k₀ where
  pins := Fintype.card P
  labels := Fintype.card X
  lifts := Fintype.card U
  probability hz := D.prob hz.1 ((Fintype.equivFin P).symm hz.2)
  nonneg _ := D.nonneg _ _
  marginal h := ((Fintype.equivFin P).symm.sum_comp (D.prob h)).trans (D.marginal h)
  space hz := (D.space hz.1 ((Fintype.equivFin P).symm hz.2)).map
    (Fintype.equivFin X).toEmbedding
  value hz := D.value hz.1 ∘ (Fintype.equivFin X).symm
  variance h := by
    simp only [var_map]
    exact (D.variance h).trans ((Fintype.equivFin P).symm.sum_comp
      (fun z => D.prob h z * finVar (D.space h z) (D.value h))).symm
  joint := {
    base := D.joint.base ∘ (Fintype.equivFin U).symm
    F := D.joint.F ∘ (Fintype.equivFin U).symm
    joint := D.joint.joint ∘ (Fintype.equivFin U).symm
    nonneg := fun _ => D.joint.nonneg _
  }
  history i := (D.hist ((Fintype.equivFin U).symm i),
    Fintype.equivFin P (D.pin ((Fintype.equivFin U).symm i)))
  label i := Fintype.equivFin X (D.label ((Fintype.equivFin U).symm i))
  mem i := by
    rw [Equiv.symm_apply_apply]
    exact mem_map.mpr ⟨_, D.mem _, rfl⟩
  projected i := by
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    exact D.projected _
  loss h := by
    rw [D.loss, sum_filter, sum_filter]
    exact ((Fintype.equivFin U).symm.sum_comp (fun u => if D.hist u = h then
      D.joint.joint u * (f (D.joint.base u) - D.joint.F u) ^ 2 else 0)).symm

omit [Fintype H] in
lemma load_eq (x : ↥(Ω G (unifList q))) :
    Routing.load D.encode.joint.joint D.encode.joint.base x =
      Routing.load D.joint.joint D.joint.base x :=
  (Fintype.equivFin U).symm.sum_comp
    (fun u => if D.joint.base u = x then D.joint.joint u else 0)

end IndexedLaw
end Endpoint
