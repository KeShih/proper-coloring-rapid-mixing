import ColoringTriangleFree.TriangleFreeAvail
import ColoringTriangleFree.Semantics
import ColoringFiveQuarters.Consequences
import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Theorem B (triangle-free graphs, list colourings with surplus `εΔ`)

For every `ε > 0` there are `κ_ε = kappaB ε > 0` and `Δ_ε = ΔB ε` such that for every integer
`Δ ≥ Δ_ε`, every triangle-free graph `G` on `n ≥ 1` vertices of maximum degree at most `Δ`, and
every list assignment with `|L_v| ≥ deg_G(v) + εΔ`:

* `HasUnitRateGap G L κ_ε` (unit-rate Poincaré inequality), hence `gap(P) ≥ κ_ε/n` for the
  heat-bath Glauber chain `P`;
* `‖P^t(σ₀, ·) - μ‖_TV ≤ ε'` whenever `t ≥ (n/κ_ε)((1/2) ∑_v ln|L_v| + ln(1/(2ε')))`.

Theorem B = Theorem C (`comparison_theorem`) + Corollary H4 (`corollary_H4`) + Lemma T1
(`AVHyp_of_triangleFree`); no padding is used.
-/

open scoped BigOperators
open Finset
open ColoringFiveQuarters

namespace ColoringTriangleFree

section Constants

/-- The cap parameter `b(ε) = (e^{1/(1+ε)} + e)/2 ∈ (e^{1/(1+ε)}, e)`. -/
noncomputable def bB (ε : ℝ) : ℝ := (Real.exp (1 / (1 + ε)) + Real.exp 1) / 2

/-- Hard-core gap `θ_ε = thetaH4 ε (b(ε))`. -/
noncomputable def thetaB (ε : ℝ) : ℝ := thetaH4 ε (bB ε)

/-- The unit-rate gap constant `κ_ε = θ_ε/20` of Theorem B. -/
noncomputable def kappaB (ε : ℝ) : ℝ := thetaB ε / 20

/-- Real threshold for `Δ` in Theorem B. -/
noncomputable def ΔstarB (ε : ℝ) : ℝ :=
  max (ΔstarC ε (bB ε / (1 + ε)) (bB ε / ε) (thetaB ε) (CT1 ε (bB ε))) (max (ΔT1 ε (bB ε)) 1)

/-- The threshold `Δ_ε` of Theorem B. -/
noncomputable def ΔB (ε : ℝ) : ℕ := ⌈ΔstarB ε⌉₊

lemma bB_gt {ε : ℝ} (hε : 0 < ε) : Real.exp (1 / (1 + ε)) < bB ε := by
  unfold bB
  have h1 : (1 : ℝ) / (1 + ε) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have h2 : Real.exp (1 / (1 + ε)) < Real.exp 1 := Real.exp_lt_exp.mpr h1
  linarith

lemma bB_lt {ε : ℝ} (hε : 0 < ε) : bB ε < Real.exp 1 := by
  unfold bB
  have h1 : (1 : ℝ) / (1 + ε) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have h2 : Real.exp (1 / (1 + ε)) < Real.exp 1 := Real.exp_lt_exp.mpr h1
  linarith

lemma bB_pos {ε : ℝ} (hε : 0 < ε) : 0 < bB ε := lt_trans (Real.exp_pos _) (bB_gt hε)

lemma thetaB_pos {ε : ℝ} : 0 < thetaB ε := by
  unfold thetaB thetaH4
  have hcp : (1 : ℝ) / 4 ≤ cpH4 ε (bB ε) := le_max_right _ _
  exact thetaH1_pos (by linarith) _

lemma kappaB_pos {ε : ℝ} : 0 < kappaB ε := by
  unfold kappaB
  have := thetaB_pos (ε := ε)
  positivity

end Constants

section TheoremB

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

/-- Triangle-freeness in elementary form. -/
lemma no_triangle_of_cliqueFree {G : SimpleGraph V} (hTF : G.CliqueFree 3) :
    ∀ a b c : V, G.Adj a b → G.Adj b c → G.Adj a c → False := by
  intro a b c hab hbc hac
  exact hTF {a, b, c} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩)

/-- **Theorem B, unit-rate Poincaré inequality.**
For every `ε > 0`, every integer `Δ ≥ ΔB ε`, every triangle-free graph `G` of maximum degree at
most `Δ` and every list assignment with `|L_v| ≥ deg_G(v) + εΔ`, the uniform measure on proper
list colourings satisfies `⟨f, L_G f⟩ ≥ κ_ε Var(f)` with `κ_ε = kappaB ε`. -/
theorem theorem_B_unit_rate_gap
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3)
    (ε : ℝ) (hε : 0 < ε) (Δ : ℕ) (hΔ : ΔB ε ≤ Δ)
    (hdeg : ∀ v, G.degree v ≤ Δ)
    (L : V → Finset C)
    (hL : ∀ v, (G.degree v : ℝ) + ε * (Δ : ℝ) ≤ ((L v).card : ℝ)) :
    HasUnitRateGap G L (kappaB ε) := by
  have hΔr : ΔstarB ε ≤ (Δ : ℝ) := by
    have h1 : ΔstarB ε ≤ (ΔB ε : ℝ) := Nat.le_ceil _
    have h2 : (ΔB ε : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
    linarith
  have hΔC : ΔstarC ε (bB ε / (1 + ε)) (bB ε / ε) (thetaB ε) (CT1 ε (bB ε)) ≤ (Δ : ℝ) :=
    (le_max_left _ _).trans hΔr
  have hΔT : ΔT1 ε (bB ε) ≤ (Δ : ℝ) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hΔr
  have hΔ1r : (1 : ℝ) ≤ (Δ : ℝ) := ((le_max_right _ _).trans (le_max_right _ _)).trans hΔr
  have hΔ1 : 1 ≤ Δ := by exact_mod_cast hΔ1r
  have hb := bB_pos hε
  have hbgt := bB_gt hε
  have hblt := bB_lt hε
  obtain ⟨_, hHC, hθpos, hθ1⟩ := corollary_H4 G Δ hΔ1 hdeg ε (bB ε) hε hb hblt
  have hAV := AVHyp_of_triangleFree G (no_triangle_of_cliqueFree hTF) Δ ε (bB ε) hε hbgt hΔT
    hdeg L hL
  have hcm : 0 < bB ε / (1 + ε) := by positivity
  have hcmcp : bB ε / (1 + ε) ≤ bB ε / ε :=
    div_le_div_of_nonneg_left hb.le hε (by linarith)
  have hΛ : ∀ v, (bB ε / (1 + ε)) / (Δ : ℝ) ≤ capH4 G Δ ε (bB ε) v ∧
      capH4 G Δ ε (bB ε) v ≤ (bB ε / ε) / (Δ : ℝ) :=
    fun v => ⟨capH4_ge G hΔ1 hdeg hε hb v, capH4_le G hΔ1 hε hb v⟩
  exact (comparison_theorem G Δ L (capH4 G Δ ε (bB ε)) ε (bB ε / (1 + ε)) (bB ε / ε)
    (thetaB ε) (CT1 ε (bB ε)) hε hcm hcmcp hθpos hθ1 (CT1_pos hε hbgt).le hΔC hdeg hL hΛ
    hHC hAV).2

/-- **Theorem B (triangle-free graphs).**
For every `ε > 0`, every integer `Δ ≥ ΔB ε`, every triangle-free graph `G` on `n = |V| ≥ 1`
vertices of maximum degree at most `Δ`, and every list assignment with
`|L_v| ≥ deg_G(v) + εΔ`:

* the unit-rate Poincaré inequality holds with constant `κ_ε = kappaB ε > 0`;
* the heat-bath Glauber chain is reversible and positive semidefinite with
  `gap(P) ≥ κ_ε/n`;
* `‖P^t(σ₀, ·) - μ‖_TV ≤ ε'` for every `ε' ∈ (0, 1)`, every start `σ₀` and every real
  `t ≥ (n/κ_ε)((1/2) ∑_v ln|L_v| + ln(1/(2ε')))`;
* (the form stated in the paper) the same for every integer
  `t ≥ ⌈(n/κ_ε)((1/2) ∑_v ln|L_v| + ln(1/ε'))⌉`, i.e.
  `t_mix(P, ε') ≤ ⌈(n/κ_ε)((1/2) ∑_v ln|L_v| + ln(1/ε'))⌉`. -/
theorem theorem_B
    (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V] (hTF : G.CliqueFree 3)
    (ε : ℝ) (hε : 0 < ε) (Δ : ℕ) (hΔ : ΔB ε ≤ Δ)
    (hdeg : ∀ v, G.degree v ≤ Δ)
    (L : V → Finset C)
    (hL : ∀ v, (G.degree v : ℝ) + ε * (Δ : ℝ) ≤ ((L v).card : ℝ)) :
    0 < kappaB ε ∧
    HasUnitRateGap G L (kappaB ε) ∧
    IsRevPSDChain (Ω G L) (heatBathKernel G L) ∧
    HasChainGap (Ω G L) (heatBathKernel G L) (kappaB ε / (Fintype.card V : ℝ)) ∧
    (∀ {ε' : ℝ}, 0 < ε' → ε' < 1 → ∀ {σ₀ : V → C}, σ₀ ∈ Ω G L → ∀ {t : ℕ},
      ((Fintype.card V : ℝ) / kappaB ε) *
        ((1 / 2 : ℝ) * (∑ v : V, Real.log ((L v).card : ℝ)) + Real.log (1 / (2 * ε'))) ≤ (t : ℝ) →
      tvDist (Ω G L) (fun y => markovPow (Ω G L) (heatBathKernel G L) t σ₀ y) ≤ ε') ∧
    (∀ {ε' : ℝ}, 0 < ε' → ε' < 1 → ∀ {σ₀ : V → C}, σ₀ ∈ Ω G L → ∀ {t : ℕ},
      ⌈((Fintype.card V : ℝ) / kappaB ε) *
        ((1 / 2 : ℝ) * (∑ v : V, Real.log ((L v).card : ℝ)) + Real.log (1 / ε'))⌉₊ ≤ t →
      tvDist (Ω G L) (fun y => markovPow (Ω G L) (heatBathKernel G L) t σ₀ y) ≤ ε') := by
  have hgap := theorem_B_unit_rate_gap G hTF ε hε Δ hΔ hdeg L hL
  obtain ⟨hRev, hChainGap, hMix⟩ := heatBath_chain_gap_and_mixing kappaB_pos hgap
  exact ⟨kappaB_pos, hgap, hRev, hChainGap, hMix,
    fun hε'0 hε'1 _ hσ₀ _ ht => mixing_time_bound kappaB_pos hgap hε'0 hε'1 hσ₀ ht⟩

/-- **Theorem B for proper `q`-colourings**: `q ≥ (1 + ε)Δ` colours on a triangle-free graph of
maximum degree at most `Δ ≥ ΔB ε`. -/
theorem theorem_B_q_colorings
    (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V] (hTF : G.CliqueFree 3)
    (ε : ℝ) (hε : 0 < ε) (Δ q : ℕ) (hΔ : ΔB ε ≤ Δ)
    (hdeg : ∀ v, G.degree v ≤ Δ)
    (hq : (1 + ε) * (Δ : ℝ) ≤ (q : ℝ)) :
    HasUnitRateGap G (unifList q) (kappaB ε) ∧
    IsRevPSDChain (Ω G (unifList q)) (heatBathKernel G (unifList q)) ∧
    HasChainGap (Ω G (unifList q)) (heatBathKernel G (unifList q))
      (kappaB ε / (Fintype.card V : ℝ)) ∧
    (∀ {ε' : ℝ}, 0 < ε' → ε' < 1 → ∀ {σ₀ : V → ℕ}, σ₀ ∈ Ω G (unifList q) → ∀ {t : ℕ},
      ((Fintype.card V : ℝ) / kappaB ε) *
        ((1 / 2 : ℝ) * (∑ _v : V, Real.log (q : ℝ)) + Real.log (1 / (2 * ε'))) ≤ (t : ℝ) →
      tvDist (Ω G (unifList q))
        (fun y => markovPow (Ω G (unifList q)) (heatBathKernel G (unifList q)) t σ₀ y) ≤ ε') := by
  have hL : ∀ v : V, (G.degree v : ℝ) + ε * (Δ : ℝ) ≤ (((unifList q) v).card : ℝ) := by
    intro v
    have hd : (G.degree v : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hdeg v
    have : ((unifList (V := V) q v).card : ℝ) = (q : ℝ) := by simp [unifList]
    rw [this]
    linarith
  obtain ⟨_, hgap, hRev, hChainGap, hMix, _⟩ := theorem_B G hTF ε hε Δ hΔ hdeg (unifList q) hL
  refine ⟨hgap, hRev, hChainGap, ?_⟩
  intro ε' hε'0 hε'1 σ₀ hσ₀ t ht
  refine hMix hε'0 hε'1 hσ₀ ?_
  have : ∀ v : V, Real.log (((unifList (V := V) q v).card : ℝ)) = Real.log (q : ℝ) := by
    intro v; simp [unifList]
  simpa [this] using ht

/-- **Theorem B, existential form** (as stated in the paper): for every `ε > 0` there are
`κ_ε > 0` and `Δ_ε` such that the conclusions hold for every `Δ ≥ Δ_ε`, every triangle-free graph
of maximum degree at most `Δ` on a nonempty finite vertex set, and every list assignment of
surplus `εΔ`. -/
theorem theorem_B_exists.{u, v} (ε : ℝ) (hε : 0 < ε) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ Δ₀ : ℕ, ∀ (V : Type u) (C : Type v) [Fintype V] [DecidableEq V]
      [DecidableEq C]
      [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj], G.CliqueFree 3 →
      ∀ Δ : ℕ, Δ₀ ≤ Δ → (∀ v, G.degree v ≤ Δ) →
      ∀ L : V → Finset C, (∀ v, (G.degree v : ℝ) + ε * (Δ : ℝ) ≤ ((L v).card : ℝ)) →
        HasUnitRateGap G L κ ∧
        HasChainGap (Ω G L) (heatBathKernel G L) (κ / (Fintype.card V : ℝ)) ∧
        (∀ ε' : ℝ, 0 < ε' → ε' < 1 → ∀ σ₀ ∈ Ω G L, ∀ t : ℕ,
          ⌈((Fintype.card V : ℝ) / κ) *
            ((1 / 2 : ℝ) * (∑ v : V, Real.log ((L v).card : ℝ)) + Real.log (1 / ε'))⌉₊ ≤ t →
          tvDist (Ω G L) (fun y => markovPow (Ω G L) (heatBathKernel G L) t σ₀ y) ≤ ε') := by
  refine ⟨kappaB ε, kappaB_pos, ΔB ε, ?_⟩
  intro V C _ _ _ _ G _ hTF Δ hΔ hdeg L hL
  obtain ⟨_, hgap, _, hChainGap, _, hMix⟩ := theorem_B G hTF ε hε Δ hΔ hdeg L hL
  exact ⟨hgap, hChainGap, fun ε' h0 h1 σ₀ hσ₀ t ht => hMix h0 h1 hσ₀ ht⟩

end TheoremB

end ColoringTriangleFree
