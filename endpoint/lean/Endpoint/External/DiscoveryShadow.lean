import Endpoint.External.DiscoveryProcess
import Endpoint.External.DiscoveryMoment

/-! # The shadow of a tested set and the exterior shadow `Ψ` (Section 10.2)

For a block `β` with island rows `Y_β = isl β` (empty for singleton blocks),
a set of positions `V'` and a colouring `x`,
`b_{βu}(V') = Σ_{v ∈ V' ∩ Y_β, v ≠ u, v ≁ u, D_v ≥ D_u} 1/(D_v + 1)` is
`Endpoint.Explore.shadow (nonnb G Y_β) V' u`, and
`A_β(V'; x) = Σ_{u ∈ Y_β, x_u ∈ p} b_{βu}(V')`. The exterior shadow is
`Ψ = Σ_{β ∉ U} A_β(V_β^*; X)`.

Each coefficient is at most `D_u/(D_u + 1)`, the coefficients of one `V'`
sum to at most `|V'|` over `u`, the shadow is additive over disjoint tested
sets and monotone, and `A_β` only reads `x` on `Y_β` (used for the replay
of Section 11).
-/

open Finset

namespace Endpoint.External.Discovery

open Endpoint.External.Fine Endpoint.Explore

variable {W : Type*} [Fintype W] [DecidableEq W]

namespace Explorer

variable {G : SimpleGraph W} [DecidableRel G.Adj] {q : ℕ} (E : Explorer G q)

/-- The shadow `A_β(V'; x)`. -/
noncomputable def A (β : Fin E.F.N ⊕ W) (V' : Finset W) (x : W → ℕ) : ℝ :=
  ∑ u ∈ (E.isl β).filter (E.IsUser x), shadow (nonnb G (E.isl β)) V' u

/-- The exterior shadow `Ψ = Σ_{β ∉ U} A_β(V_β^*; X)`. -/
noncomputable def Ψ (X : W → ℕ) (j : W) : ℝ :=
  ∑ β ∈ E.coreBlocks \ E.U X j, E.A β (E.Vstar X j β) X

/-- Each coefficient is at most `D_u/(D_u + 1)`. -/
theorem coef_le (Y V' : Finset W) (u : W) :
    shadow (nonnb G Y) V' u ≤ (nonnb G Y u).card / ((nonnb G Y u).card + 1 : ℝ) := by
  set N := nonnb G Y u
  have hpos : (0 : ℝ) < N.card + 1 := by positivity
  calc shadow (nonnb G Y) V' u
      ≤ ∑ j ∈ V', if j ∈ N then 1 / ((N.card : ℝ) + 1) else 0 := by
        unfold shadow
        refine sum_le_sum fun j _ => ?_
        split
        · rename_i h
          rw [if_pos h.1]
          exact one_div_le_one_div_of_le hpos (by exact_mod_cast Nat.add_le_add_right h.2 1)
        · split <;> positivity
    _ = (V'.filter (· ∈ N)).card / ((N.card : ℝ) + 1) := by
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one_div]
    _ ≤ N.card / ((N.card : ℝ) + 1) := by
        refine div_le_div_of_nonneg_right ?_ hpos.le
        exact_mod_cast card_le_card fun j hj => (mem_filter.mp hj).2

/-- The coefficients of one tested set sum to at most its size. -/
theorem coef_sum (Y V' : Finset W) : ∑ u ∈ Y, shadow (nonnb G Y) V' u ≤ V'.card :=
  shadow_total _ Y V' fun _ _ h => nonnb_symm.mp h

/-- The shadow is additive over disjoint tested sets. -/
theorem shadow_union (Y : Finset W) {V V' : Finset W} (h : Disjoint V V') (u : W) :
    shadow (nonnb G Y) (V ∪ V') u = shadow (nonnb G Y) V u + shadow (nonnb G Y) V' u := by
  unfold shadow
  exact sum_union h

/-- The shadow is monotone in the tested set. -/
theorem shadow_mono (Y : Finset W) {V V' : Finset W} (h : V ⊆ V') (u : W) :
    shadow (nonnb G Y) V u ≤ shadow (nonnb G Y) V' u := by
  unfold shadow
  exact sum_le_sum_of_subset_of_nonneg h fun _ _ _ => by split <;> positivity

theorem A_nonneg (β : Fin E.F.N ⊕ W) (V' : Finset W) (x : W → ℕ) : 0 ≤ E.A β V' x :=
  sum_nonneg fun _ _ => shadow_nonneg _ _ _

theorem A_le_card (β : Fin E.F.N ⊕ W) (V' : Finset W) (x : W → ℕ) : E.A β V' x ≤ V'.card :=
  (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => shadow_nonneg _ _ _).trans
    (coef_sum _ _)

theorem A_mono (β : Fin E.F.N ⊕ W) {V V' : Finset W} (h : V ⊆ V') (x : W → ℕ) :
    E.A β V x ≤ E.A β V' x :=
  sum_le_sum fun u _ => shadow_mono _ h u

/-- `A_β` reads the colouring only on the island rows of `β`. -/
theorem A_congr (β : Fin E.F.N ⊕ W) (V' : Finset W) {x y : W → ℕ}
    (h : ∀ v ∈ E.isl β, x v = y v) : E.A β V' x = E.A β V' y := by
  unfold A
  congr 1
  refine filter_congr fun v hv => ?_
  simp only [IsUser, h v hv]

/-- The shadow as a sum over the users of the island label (the form used by the tail). -/
theorem A_eq_rows (β : Fin E.F.N ⊕ W) (V' : Finset W) (x : W → ℕ) :
    E.A β V' x = ∑ u ∈ rows ((E.isl β).filter (x · = E.a), (E.isl β).filter (x · = E.b)),
      shadow (nonnb G (E.isl β)) V' u := by
  unfold A
  congr 1
  rw [rows, ← filter_or]
  rfl

theorem Ψ_nonneg (X : W → ℕ) (j : W) : 0 ≤ E.Ψ X j :=
  sum_nonneg fun β _ => E.A_nonneg β _ X

end Explorer

end Endpoint.External.Discovery
