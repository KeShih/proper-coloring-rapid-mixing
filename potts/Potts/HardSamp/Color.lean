import Potts.Hardness.Reduction

/-!
# M4s: a proper three-coloring of the physical hard family

Vendored from the Dot handoff `potts/dot-assist-20261213.hbbAxa/DotHardFamilyColor.lean`
(checked by Dot with Lean 4.33.1); only the `#print axioms` lines were removed.

The gadget bipartition supplies colors zero and one. Recolor both ports of
each true incidence with color two. This is one endpoint per joining edge,
including for logical loops. No two recolored ports are adjacent inside a
deficient gadget. No alignment between gadget bipartitions is required.
-/

open scoped Classical

namespace Potts.Hardness

noncomputable section

namespace Gadgets

variable {Λ E : Type*} [DecidableEq Λ] [Fintype E]
variable {Δ M : ℕ} (Γ : Gadgets Δ M) {ends : E → Λ × Λ}

/-- An explicit proper coloring, given the fixed gadget bipartition. -/
def physThreeColoring (hdeg : ∀ v, ldeg ends v ≤ M)
    (c : Γ.G.Coloring (Fin 2)) : (Γ.phys ends).Coloring (Fin 3) := by
  let third : Λ × Fin Γ.g → Prop := fun p =>
    ∃ e : E, ∃ σ : Bool, p = Γ.port ends (e, true) σ
  have hyes (e : E) (σ : Bool) : third (Γ.port ends (e, true) σ) :=
    ⟨e, σ, rfl⟩
  have hno (e : E) (σ : Bool) : ¬ third (Γ.port ends (e, false) σ) := by
    rintro ⟨e', τ, heq⟩
    have h := Γ.port_injective hdeg
      (a₁ := ((e, false), σ)) (a₂ := ((e', true), τ)) heq
    simp at h
  have hindept (p p' : Λ × Fin Γ.g) (hp : third p) (hp' : third p')
      (hv : p.1 = p'.1) (ha : (Γ.gadget (ldeg ends p.1)).Adj p.2 p'.2) : False := by
    obtain ⟨e, σ, rfl⟩ := hp
    obtain ⟨e', τ, rfl⟩ := hp'
    have hne : (incEquiv ends (e, true), σ) ≠ (incEquiv ends (e', true), τ) := by
      intro heq
      exact ha.ne (congrArg (fun z : (Σ v : Λ, Fin (ldeg ends v)) × Bool =>
        (Γ.sitePort ends z.1 z.2).2) heq)
    exact (Γ.sitePort_far hdeg _ _ _ _ hne hv).1 ha
  refine SimpleGraph.Coloring.mk
    (fun p => if third p then Fin.last 2 else (c p.2).castSucc) ?_
  intro p p' hadj
  rcases Γ.phys_adj_cases hadj with ⟨hv, ha⟩ | ⟨⟨e, b⟩, σ, rfl, rfl⟩
  · split_ifs with hp hp' hp'
    · exact (hindept p p' hp hp' hv ha).elim
    · exact (Fin.castSucc_ne_last _).symm
    · exact Fin.castSucc_ne_last _
    · exact (Fin.castSucc_injective 2).ne (c.valid (Γ.gadget_le _ ha))
  · cases b
    · change (if third (Γ.port ends (e, false) σ) then Fin.last 2 else _) ≠
        (if third (Γ.port ends (e, true) σ) then Fin.last 2 else _)
      rw [if_neg (hno e σ), if_pos (hyes e σ)]
      exact Fin.castSucc_ne_last _
    · change (if third (Γ.port ends (e, true) σ) then Fin.last 2 else _) ≠
        (if third (Γ.port ends (e, false) σ) then Fin.last 2 else _)
      rw [if_pos (hyes e σ), if_neg (hno e σ)]
      exact (Fin.castSucc_ne_last _).symm

/-- Three-colorability of the concrete physical assembly. -/
theorem phys_colorable_three (hdeg : ∀ v, ldeg ends v ≤ M) :
    (Γ.phys ends).Colorable 3 := by
  obtain ⟨c⟩ := Γ.bipartite
  exact ⟨Γ.physThreeColoring hdeg c⟩

end Gadgets

namespace ReductionData

variable {q Δ : ℕ} {B : ℝ} (R : ReductionData q Δ B)
variable {W : Type*} [Fintype W] [LinearOrder W]

/-- The concrete graph presented to the sampler is three-colorable. -/
theorem graph_colorable_three (D : SimpleGraph W)
    (hdeg : ∀ v, ldeg (lends D R.z' R.k R.w₁ R.w₂ R.w₃) v ≤ R.M) :
    (R.graph D).Colorable 3 :=
  R.F.toGadgets.phys_colorable_three hdeg

/-- The degree cap chosen by the MaxCut reduction suffices. -/
theorem graph_colorable_of_degree_cap (D : SimpleGraph W) {d₀ : ℕ}
    (hdegD : ∀ w, D.degree w ≤ d₀)
    (hM : 2 * (d₀ + 1) * Fintype.card (Kind R.z' R.w₁ R.w₂ R.w₃) * R.k ≤ R.M)
    (hq : 3 ≤ q) : (R.graph D).Colorable q :=
  (R.graph_colorable_three D fun v =>
    (ldeg_lends_le D hdegD R.z' R.k R.w₁ R.w₂ R.w₃ v).trans hM).mono hq

end ReductionData


end

end Potts.Hardness
