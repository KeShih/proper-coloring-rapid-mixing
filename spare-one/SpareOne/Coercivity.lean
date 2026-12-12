import Endpoint.ForestTheorem

/-! # Coercivity of the forest operator at one spare color

The three-color multigraph bound applies before assuming connectivity.
It gives a quadratic inequality on every pinned space. In particular,
one spare color suffices for both the spare-weighted and the unit-mass
operators. The nullspace is handled separately by the connectivity lemma.
-/

open Finset Filter Topology ColoringFiveQuarters
open Endpoint Endpoint.Pinning Endpoint.Forest Endpoint.Palette

namespace SpareOne

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Removing the colors used by pinned neighbors consumes at most one
list entry per such neighbor. -/
theorem one_le_spare {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset ℕ}
    (hL : ∀ i, G.degree i + 1 ≤ (L i).card) (s : Finset V) (σ : V → ℕ) (i : V) :
    1 ≤ spare G L s σ i := by
  have hn : G.neighborFinset i ∩ s = s.filter (G.Adj i) := by
    ext; simp [and_comm]
  have hc := card_sdiff_add_card_inter (G.neighborFinset i) s
  rw [hn, SimpleGraph.card_neighborFinset_eq_degree] at hc
  have hd : liveDeg G s i + 1 ≤ (Pinning.residual G L s σ i).card := by
    unfold Pinning.residual liveDeg
    have hi : ((G.neighborFinset i \ s).image σ).card ≤ (G.neighborFinset i \ s).card :=
      card_image_le
    have hb := le_card_sdiff ((G.neighborFinset i \ s).image σ) (L i)
    have := hL i
    omega
  rw [spare, le_sub_iff_add_le, add_comm]
  exact_mod_cast hd

variable (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
  (s : Finset V) (σ : V → ℕ)

/-- Apply the three-label induction and sum over all triple exteriors.
No spare or positivity assumption on the lists enters this step. -/
private theorem weighted_curvature
    (w : V → ℝ) (hw : ∀ i, 0 < w i) (hg : Generic w)
    (c : Walsh.Mode (B G L s σ) → Finset V)
    (hc : Wins (Walsh.trees (B G L s σ)) (fun d => ∑ i ∈ d, w i) c)
    (f : ↥(pinned G L s σ) → ℝ) :
    cost (fun k => ∑ i ∈ c k, spare G L s σ i)
      (slow (Walsh.rows (B G L s σ)) (Palette.mass G L s σ w) f) ≤
    2 * ∑ x, (total (Walsh.rows (B G L s σ))
      (slow (Walsh.rows (B G L s σ)) (Palette.mass G L s σ w) f) x)^2 := by
  let Q := (univ.biUnion L) ∪ range 3
  have hQ : 3 ≤ Q.card := by
    simpa only [card_range] using card_le_card (show range 3 ⊆ Q from subset_union_right)
  have hsub : ∀ i, L i ⊆ Q := fun i _ hi =>
    mem_union_left _ (mem_biUnion.mpr ⟨i, mem_univ _, hi⟩)
  refine weighted_bound G L s σ w c f hQ hsub hc ?_ ?_
  · exact fun T hT e => double_energy.remaining.weighted G L s σ T e
      (mem_powersetCard.mp hT).2 w hw hg
  · exact fun _ _ _ _ hd => disjoint_mass G L s σ w f hd hw

/-- Coercivity at the residual spare weights. -/
theorem spare_curvature (hL : ∀ i, G.degree i + 1 ≤ (L i).card) :
    SpareCurvature (Walsh.rows (B G L s σ)) (Walsh.weight (B G L s σ)) :=
  spare_limit G L s σ (fun i _ => zero_lt_one.trans_le (one_le_spare hL s σ i))
    (weighted_curvature G L s σ)

/-- The canonical Walsh decomposition gives the curvature hypothesis of
the tree Poincaré inequality on every pinned list-coloring instance. -/
theorem spare_walsh (hL : ∀ i, G.degree i + 1 ≤ (L i).card) : WalshCurvature G L := by
  apply Walsh.walshCurvature_of_cubes
  exact fun s σ _ => ⟨B G L s σ, spare_curvature G L s σ hL⟩

/-- A marked component consists of live sites and has positive mass. -/
theorem mass_pos {w : V → ℝ} (hw : ∀ i, 0 < w i) (k : Walsh.Mode (B G L s σ)) :
    0 < Palette.mass G L s σ w k := by
  apply (lt_inf'_iff _).mpr
  intro d hd
  obtain ⟨j, _, rfl⟩ := mem_map.mp hd
  exact sum_pos (fun i _ => hw i) ((B G L s σ).nonempty k.1 j)

/-- The minimum of the marked component masses varies continuously
even if different components attain the minimum on either side of a tie. -/
private theorem continuous_mode_mass (k : Walsh.Mode (B G L s σ)) :
    Continuous (fun w => Palette.mass G L s σ w k) := by
  let g := fun (d : Finset V) (w : V → ℝ) => ∑ i ∈ d, w i
  have hg : ∀ d, Continuous (g d) := fun d =>
    continuous_finsetSum d fun i _ => continuous_apply i
  have hc := Continuous.finset_inf' (f := g) (Walsh.trees_nonempty (B G L s σ) k)
    (fun d _ => hg d)
  have he : (fun w => Palette.mass G L s σ w k) =
      (Walsh.trees (B G L s σ) k).inf' (Walsh.trees_nonempty _ k) g := by
    ext w
    rw [Finset.inf'_apply]
    rfl
  exact he.symm ▸ hc

/-- Positive masses bounded above by residual spare allow ties.
At a nearby generic point the winning tree has spare at least its
mass at the original point, hence at least the original minimum. -/
theorem curvature_of_mass_le_spare (u : V → ℝ) (hu : ∀ i, 0 < u i)
    (hle : ∀ i ∈ s, u i ≤ spare G L s σ i) :
    SpareCurvature (Walsh.rows (B G L s σ)) (Palette.mass G L s σ u) := by
  intro f
  let b := Palette.mass G L s σ
  let A := Walsh.rows (B G L s σ)
  have hs (k : Walsh.Mode (B G L s σ)) :
      Tendsto (fun w => slow A (b w) f k) (𝓝 u) (𝓝 (slow A (b u) f k)) :=
    tendsto_const_nhds.div (continuous_mode_mass G L s σ k).continuousAt
      (mass_pos G L s σ hu k).ne'
  have ht (x : ↥(pinned G L s σ)) :
      Tendsto (fun w => total A (slow A (b w) f) x) (𝓝 u)
        (𝓝 (total A (slow A (b u) f) x)) := by
    unfold total
    exact tendsto_finsetSum _ fun k _ => tendsto_const_nhds.mul (hs k)
  have hfreq : ∃ᶠ w in 𝓝 u, cost (b u) (slow A (b w) f) ≤
      2 * ∑ x, (total A (slow A (b w) f) x)^2 := by
    refine (frequently_generic_pos u hu).mono ?_
    rintro w ⟨hg, hw⟩
    choose c hc using fun k => exists_min_image (Walsh.trees (B G L s σ) k)
      (fun d => ∑ i ∈ d, w i) (Walsh.trees_nonempty _ k)
    refine le_trans ?_ (weighted_curvature G L s σ w hw hg c hc f)
    refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hsub : c k ⊆ s := by
      obtain ⟨j, _, hj⟩ := mem_map.mp (hc k).1
      rw [← hj]
      exact (Cube.act j).1
    exact (inf'_le _ (hc k).1).trans (sum_le_sum fun i hi => hle i (hsub hi))
  refine le_of_tendsto_of_tendsto_of_frequently ?_ ?_ hfreq
  · unfold cost
    exact tendsto_finsetSum _ fun k _ => tendsto_const_nhds.mul ((hs k).pow 2)
  · exact tendsto_const_nhds.mul (tendsto_finsetSum _ fun x _ => (ht x).pow 2)

/-- Unit masses specialize the multiplier on every nonempty Walsh mask
to the reciprocal of its smallest marked tree size. -/
theorem unit_mass_curvature (hL : ∀ i, G.degree i + 1 ≤ (L i).card) :
    SpareCurvature (Walsh.rows (B G L s σ)) (Palette.mass G L s σ (fun _ => 1)) :=
  curvature_of_mass_le_spare G L s σ (fun _ => 1) (fun _ => zero_lt_one)
    (fun i _ => one_le_spare hL s σ i)

/-- The positive forest generator on the counting-measure space. -/
noncomputable def forestGenerator (f : ↥(pinned G L s σ) → ℝ) :
    ↥(pinned G L s σ) → ℝ :=
  total (Walsh.rows (B G L s σ)) (slow (Walsh.rows (B G L s σ))
    (Palette.mass G L s σ (fun _ => 1)) f)

/-- The spare-one operator bound, before identifying the kernel. -/
theorem forest_coercivity (hL : ∀ i, G.degree i + 1 ≤ (L i).card)
    (f : ↥(pinned G L s σ) → ℝ) :
    (1 / 2 : ℝ) * (∑ x, forestGenerator G L s σ f x * f x) ≤
      ∑ x, (forestGenerator G L s σ f x)^2 := by
  let A := Walsh.rows (B G L s σ)
  let a := Palette.mass G L s σ (fun _ => 1)
  have he : (∑ x, forestGenerator G L s σ f x * f x) = cost a (slow A a f) := by
    unfold forestGenerator
    rw [← pairing]
    refine sum_congr rfl fun k _ => ?_
    change coeff A f k * (coeff A f k / a k) = a k * (coeff A f k / a k)^2
    have ha : 0 < a k := mass_pos G L s σ (fun _ => zero_lt_one) k
    field_simp
  rw [he, one_div, inv_mul_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  exact unit_mass_curvature G L s σ hL f

end SpareOne
