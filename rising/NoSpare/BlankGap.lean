import NoSpare.Poincare
import NoSpare.Compare

/-! # Poincaré inequality of the blank model with infinitesimal activity

For lists with `|A v| ≥ deg v`, every function on partial colorings
satisfies `a · Var_W F ≤ ½ Σ_{tree flips} edgeWt (F x - F y)²`, where
`W = a^{#blanks}`. Generic masses in `[ρ, 1]` give the bound with an
extra factor `1/ρ`, and `ρ` can be taken arbitrarily close to one.
-/

open Finset ColoringFiveQuarters Endpoint Endpoint.Pinning Endpoint.Forest
open scoped Classical

namespace NoSpare

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A : V → Finset ℕ} {p : ℕ}

/-- Unit-mass Poincaré inequality for the private-blank model. -/
theorem blank_poincare (hA : ∀ v, A v ⊆ range p) (hd : ∀ v, G.degree v ≤ (A v).card)
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (F : (V → ℕ) → ℝ) :
    a * (∑ x ∈ Ω G (fullList A p), wt p a x * F x ^ 2 -
      (∑ x ∈ Ω G (fullList A p), wt p a x * F x) ^ 2 / Z G A p a) ≤
      (1 / 2) * ∑ x ∈ Ω G (fullList A p), ∑ y ∈ Ω G (fullList A p),
        (if TreeFlip G univ x y then edgeWt p a x y else 0) * (F x - F y) ^ 2 := by
  set V0 := a * (∑ x ∈ Ω G (fullList A p), wt p a x * F x ^ 2 -
      (∑ x ∈ Ω G (fullList A p), wt p a x * F x) ^ 2 / Z G A p a) with hV0
  set S := ∑ x ∈ Ω G (fullList A p), ∑ y ∈ Ω G (fullList A p),
      (if TreeFlip G univ x y then edgeWt p a x y else 0) * (F x - F y) ^ 2 with hS
  -- the bound at masses in `[ρ, 1]`
  have hρ (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) : 2 * ρ * V0 ≤ S := by
    let w₀ : V → ℝ := fun _ => (1 + ρ) / 2
    have hfreq := Palette.frequently_generic_pos w₀ (fun _ => by positivity)
    have hev : ∀ᶠ u in nhds w₀, ∀ i, ρ < u i ∧ u i < 1 := by
      refine Filter.eventually_all.mpr fun i => ?_
      have hc := (continuous_apply i).tendsto w₀
      exact (hc.eventually (lt_mem_nhds (show ρ < w₀ i by simp only [w₀]; linarith))).and
        (hc.eventually (gt_mem_nhds (show w₀ i < 1 by simp only [w₀]; linarith)))
    obtain ⟨w, ⟨hg, hw⟩, hw'⟩ := (hfreq.and_eventually hev).exists
    choose c hc hmin using fun κ : Flags.FMode G A p =>
      exists_min_image (Flags.ftrees G A p κ) (fun d => ∑ i ∈ d, w i)
        (Walsh.trees_nonempty _ κ)
    have hwin : Wins (Flags.ftrees G A p) (fun d => ∑ i ∈ d, w i) c :=
      fun κ => ⟨hc κ, hmin κ⟩
    have h1 := Flags.weighted_poincare hA hd ha ha1 hw (fun i => (hw' i).2.le) hg hwin F
    have h2 := Flags.compare hA ha ha1 hρ0 (fun i => (hw' i).1.le) hwin F
    nlinarith
  have hS0 : 0 ≤ S := by
    refine sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg ?_ (sq_nonneg _)
    split_ifs
    · exact pow_nonneg ha.le _
    · exact le_refl 0
  by_contra hlt
  replace hlt := not_le.mp hlt
  have hV : 0 < V0 := by linarith
  set ρ := (S / (2 * V0) + 1) / 2 with hρdef
  have hq0 : 0 ≤ S / (2 * V0) := by positivity
  have hq1 : S / (2 * V0) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have := hρ ρ (by positivity) (by linarith)
  have e : 2 * ρ * V0 = S / 2 + V0 := by
    rw [hρdef]; field_simp
  linarith

end NoSpare
