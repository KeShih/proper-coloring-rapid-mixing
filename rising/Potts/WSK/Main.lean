import Potts.WSK.Gap
import Potts.WSK.Fiber
import Potts.Jerrum.Hard

/-! # Rapid mixing of the classical zero-temperature WSK dynamics

The Wang–Swendsen–Kotecký algorithm (Wang, Swendsen and Kotecký, 1990) for
the zero-temperature antiferromagnetic Potts model, i.e. for uniformly random
proper `q`-colorings of a finite simple graph `G` of maximum degree `Δ`.
One step picks an unordered pair of colors `a < b < q` uniformly at random
among the `C(q,2)` pairs and interchanges `a` and `b` on each connected
component of the subgraph induced by the vertices colored `a` or `b`
independently with probability `1/2` (trees and cyclic components alike).
These are whole-pair cluster updates, not single-vertex proposals; the chain
is not made lazy.

`wsk_mixing` collects, for `q ≥ Δ + 1` and `q ≥ 2` (zero temperature only):

* each pair update is the uniform law on the fiber of colorings with the same
  `{a,b}`-support and the same exterior labels, i.e. the conditional
  expectation of the uniform law given these data (an orthogonal projection);
* the kernel is uniform-reversible with nonnegative spectrum;
* the spectral gap is at least `γ = (q - Δ) / (q (q - 1))`;
* worst-start total variation `d_TV(t) ≤ ½ √(|Ω| - 1) e^{-γ t} ≤ ½ √(q^n - 1) e^{-γ t}`;
* the `ε`-mixing time is at most
  `⌈q (q - 1) / (q - Δ) · (n log q / 2 + log (1 / (2 ε)))⌉`, and at most
  `q (q - 1) / (q - Δ) · (n log q + log (1 / ε)) + 1`.

The proof compares, mode by mode, the unit-mass forest generator of the hard
instance with each pair projection (`Potts.WSK.gen_energy_le`), and uses the
forest coercivity with one spare color and the tree-flip connectivity of proper
colorings (`Potts.WSK.wsk_gap`).
-/

open Finset ColoringFiveQuarters

set_option linter.unusedSectionVars false

namespace Potts.WSK

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (q : ℕ)

/-- The WSK kernel is the average over the `C(q,2)` color pairs of the uniform
law on the fiber (same `{a,b}`-support, same exterior labels). -/
theorem wskKernel_eq_fiber {x : V → ℕ} (hx : x ∈ Ω G (unifList q)) (y : V → ℕ) :
    wskKernel G q x y =
      (∑ p ∈ wskPairs q,
        if y ∈ fiber G q x p.1 p.2 then 1 / ((fiber G q x p.1 p.2).card : ℝ) else 0) /
        (q.choose 2 : ℝ) := by
  unfold wskKernel
  congr 1
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨hab, ha, hb⟩ := pair_ne_lt hp
  exact pairKernel_eq_fiber hx hab ha hb y

/-- Worst-start total variation distance of the WSK chain at time `t`. -/
def wskWorstDistance (hq : G.maxDegree + 1 ≤ q) (t : ℕ) : ℝ :=
  (Ω G (unifList q)).sup' (wsk_Ω_nonempty hq) fun x =>
    tvDist (Ω G (unifList q)) (fun y => markovPow (Ω G (unifList q)) (wskKernel G q) t x y)

/-- The least time with worst-start distance at most `ε`. -/
def wskMixingTime (hq : G.maxDegree + 1 ≤ q) (ε : ℝ)
    (hex : ∃ t, wskWorstDistance G q hq t ≤ ε) : ℕ :=
  Nat.find hex

variable {G q}

/-- Worst-start total variation with the sharp prefactor `√(|Ω| - 1)`. -/
theorem wsk_tv_le (hq : G.maxDegree + 1 ≤ q) (hq2 : 2 ≤ q) {σ : V → ℕ}
    (hσ : σ ∈ Ω G (unifList q)) (t : ℕ) :
    tvDist (Ω G (unifList q)) (fun y => markovPow (Ω G (unifList q)) (wskKernel G q) t σ y) ≤
      (1 / 2 : ℝ) * Real.sqrt (((Ω G (unifList q)).card : ℝ) - 1) *
        Real.exp (-(((q : ℝ) - G.maxDegree) / ((q : ℝ) * ((q : ℝ) - 1))) * t) :=
  Potts.Jerrum.tvDist_le_of_gap_sharp (wsk_isRevPSD hq2) (wsk_gap hq hq2) hσ t

/-- The same bound with `|Ω| ≤ q^n`. -/
theorem wsk_tv_le_pow (hq : G.maxDegree + 1 ≤ q) (hq2 : 2 ≤ q) {σ : V → ℕ}
    (hσ : σ ∈ Ω G (unifList q)) (t : ℕ) :
    tvDist (Ω G (unifList q)) (fun y => markovPow (Ω G (unifList q)) (wskKernel G q) t σ y) ≤
      (1 / 2 : ℝ) * Real.sqrt ((q : ℝ) ^ Fintype.card V - 1) *
        Real.exp (-(((q : ℝ) - G.maxDegree) / ((q : ℝ) * ((q : ℝ) - 1))) * t) := by
  refine (wsk_tv_le hq hq2 hσ t).trans ?_
  gcongr
  exact_mod_cast Potts.Jerrum.card_Ω_le G q

/-- **Mixing of the classical zero-temperature Wang–Swendsen–Kotecký dynamics.**
For every finite simple graph `G` of maximum degree `Δ` and every `q ≥ Δ + 1`,
`q ≥ 2`, with `n = |V|` and `γ = (q - Δ) / (q (q - 1))`:

* the WSK kernel (uniformly random pair `a < b < q`, then every component of the
  `{a,b}`-subgraph flipped independently with probability `1/2`) is the pair
  average of the uniform laws on the fibers of fixed `{a,b}`-support and
  exterior labels;
* it is uniform-reversible with nonnegative spectrum, with spectral gap `≥ γ`;
* from every proper start, `d_TV(t) ≤ ½ √(|Ω| - 1) e^{-γ t} ≤ ½ √(q^n - 1) e^{-γ t}`;
* the worst-start `ε`-mixing time is at most
  `⌈(1/γ) (n log q / 2 + log (1 / (2 ε)))⌉` and at most
  `(1/γ) (n log q + log (1 / ε)) + 1`, where `1/γ = q (q - 1) / (q - Δ)`. -/
theorem wsk_mixing (hq : G.maxDegree + 1 ≤ q) (hq2 : 2 ≤ q) :
    let n : ℝ := Fintype.card V
    let γ : ℝ := ((q : ℝ) - G.maxDegree) / ((q : ℝ) * ((q : ℝ) - 1))
    (∀ x ∈ Ω G (unifList q), ∀ y : V → ℕ,
      wskKernel G q x y =
        (∑ p ∈ wskPairs q,
          if y ∈ fiber G q x p.1 p.2 then 1 / ((fiber G q x p.1 p.2).card : ℝ) else 0) /
          (q.choose 2 : ℝ)) ∧
    IsRevPSDChain (Ω G (unifList q)) (wskKernel G q) ∧
    HasChainGap (Ω G (unifList q)) (wskKernel G q) γ ∧
    (∀ σ ∈ Ω G (unifList q), ∀ t : ℕ,
      tvDist (Ω G (unifList q)) (fun y => markovPow (Ω G (unifList q)) (wskKernel G q) t σ y) ≤
        (1 / 2 : ℝ) * Real.sqrt (((Ω G (unifList q)).card : ℝ) - 1) * Real.exp (-γ * t)) ∧
    (∀ σ ∈ Ω G (unifList q), ∀ t : ℕ,
      tvDist (Ω G (unifList q)) (fun y => markovPow (Ω G (unifList q)) (wskKernel G q) t σ y) ≤
        (1 / 2 : ℝ) * Real.sqrt ((q : ℝ) ^ Fintype.card V - 1) * Real.exp (-γ * t)) ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ hex : ∃ t, wskWorstDistance G q hq t ≤ ε,
        IsLeast {t | wskWorstDistance G q hq t ≤ ε} (wskMixingTime G q hq ε hex) ∧
        wskMixingTime G q hq ε hex ≤
          ⌈(q : ℝ) * ((q : ℝ) - 1) / ((q : ℝ) - G.maxDegree) *
            (n * Real.log q / 2 + Real.log (1 / (2 * ε)))⌉₊ ∧
        (wskMixingTime G q hq ε hex : ℝ) ≤
          (q : ℝ) * ((q : ℝ) - 1) / ((q : ℝ) - G.maxDegree) *
            (n * Real.log q + Real.log (1 / ε)) + 1 := by
  intro n γ
  have hPSD := wsk_isRevPSD (G := G) hq2
  have hgap : HasChainGap (Ω G (unifList q)) (wskKernel G q) γ := wsk_gap hq hq2
  have hq2' : (2 : ℝ) ≤ q := by exact_mod_cast hq2
  have hs : (0 : ℝ) < (q : ℝ) - G.maxDegree := by
    have : ((G.maxDegree + 1 : ℕ) : ℝ) ≤ q := by exact_mod_cast hq
    push_cast at this
    linarith
  have hqq : 0 < (q : ℝ) * ((q : ℝ) - 1) := by nlinarith
  have hγ : 0 < γ := div_pos hs hqq
  refine ⟨fun x hx y => wskKernel_eq_fiber G q hx y, hPSD, hgap,
    fun σ hσ t => wsk_tv_le hq hq2 hσ t, fun σ hσ t => wsk_tv_le_pow hq hq2 hσ t, ?_⟩
  intro ε hε hε1
  set c : ℝ := (q : ℝ) * ((q : ℝ) - 1) / ((q : ℝ) - G.maxDegree) with hc
  have hcγ : 1 / γ = c := by
    show 1 / (((q : ℝ) - G.maxDegree) / ((q : ℝ) * ((q : ℝ) - 1))) = c
    rw [one_div_div]
  have hc0 : 0 < c := div_pos hqq hs
  set T : ℝ := c * (n * Real.log q / 2 + Real.log (1 / (2 * ε))) with hT
  have hsum : ∑ v : V, Real.log ((unifList (V := V) q v).card : ℝ) = n * Real.log q := by
    simp [unifList, n]
  have hmix : ∀ t : ℕ, T ≤ t → wskWorstDistance G q hq t ≤ ε := by
    intro t ht
    unfold wskWorstDistance
    rw [Finset.sup'_le_iff]
    intro σ hσ
    refine mixing_of_chain_gap_list hγ hε hPSD hgap hσ ?_
    rw [hsum, hcγ]
    convert ht using 1
    rw [hT]
    ring
  have hex : ∃ t, wskWorstDistance G q hq t ≤ ε := ⟨⌈T⌉₊, hmix _ (Nat.le_ceil T)⟩
  have hleast : IsLeast {t | wskWorstDistance G q hq t ≤ ε} (wskMixingTime G q hq ε hex) :=
    ⟨Nat.find_spec hex, fun _ ht => Nat.find_min' hex ht⟩
  have hle : wskMixingTime G q hq ε hex ≤ ⌈T⌉₊ := hleast.2 (hmix _ (Nat.le_ceil T))
  refine ⟨hex, hleast, hle, ?_⟩
  -- Simplified bound.
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hlogq : 0 ≤ Real.log q := Real.log_nonneg (by linarith)
  have hlogε : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).mpr hε1.le)
  have hlog2 : Real.log (1 / (2 * ε)) ≤ Real.log (1 / ε) := by
    apply Real.log_le_log (by positivity)
    rw [div_le_div_iff₀ (by positivity) hε]
    linarith
  have hY : 0 ≤ n * Real.log q + Real.log (1 / ε) := by positivity
  have hXY : n * Real.log q / 2 + Real.log (1 / (2 * ε)) ≤ n * Real.log q + Real.log (1 / ε) := by
    nlinarith [mul_nonneg hn0 hlogq]
  have hTle : T ≤ c * (n * Real.log q + Real.log (1 / ε)) :=
    mul_le_mul_of_nonneg_left hXY hc0.le
  have hR : 0 ≤ c * (n * Real.log q + Real.log (1 / ε)) := mul_nonneg hc0.le hY
  calc (wskMixingTime G q hq ε hex : ℝ) ≤ ⌈T⌉₊ := by exact_mod_cast hle
    _ ≤ ⌈c * (n * Real.log q + Real.log (1 / ε))⌉₊ := by
        exact_mod_cast Nat.ceil_le_ceil hTle
    _ ≤ _ := (Nat.ceil_lt_add_one hR).le

end

end Potts.WSK
