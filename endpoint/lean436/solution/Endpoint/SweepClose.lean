import Endpoint.SweepCloseBound
import Endpoint.PaletteFloorTwoScales

/-! # Passing from the simultaneous palette floors to the support error budget -/

open Finset ColoringFiveQuarters Endpoint.External Endpoint.Geometry Endpoint.PaletteFloor
open scoped Classical

namespace Endpoint.Sweep.Close

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}

theorem varying_nonneg (S : Finset V) (f : (V → ℕ) → ℝ) (g : V → ℝ) :
    0 ≤ varyingMass G q S f g :=
  sum_nonneg fun _ _ => finE_nonneg _ fun _ _ => by split <;> positivity

theorem varying_floor_le (f : (V → ℕ) → ℝ) (g : V → ℝ) {S : Finset V}
    {s : V} (hs : s ∈ S) :
    floorMass G q f (fun i => g i * q) s ≤ varyingMass G q S f g := by
  let term (i : V) := finE (Ω G (unifList q)) (fun x =>
    if (availCard G (unifList q) x i : ℝ) ≤ g i * q then f x ^ 2 else 0)
  refine le_trans ?_ (single_le_sum (f := term)
    (fun _ _ => finE_nonneg _ fun _ _ => by split <;> positivity) hs)
  unfold term floorMass finE
  rw [sum_filter]
  conv_rhs => rw [sum_div, ← sum_attach, attach_eq_univ]
  refine sum_le_sum fun x _ => ?_
  split
  · rename_i h
    rw [if_pos h.le]
  · exact div_nonneg (by split <;> positivity) (by positivity)

/-- The exponent is chosen after the constants but before the graph.
Both palette thresholds use the same fine islands and test function. -/
theorem two_scale_precision {C b K κ a t ζ β σ : ℝ} (h : Coefficients C b K κ)
    (ha : 0 < a) (ha' : a ≤ coarse) (ht : 0 < t) (hta : t ≤ a/100)
    (hz : ζ ≤ 1/10) (hβ : 0 < β) (hσ : 0 ≤ σ) (r : ℕ) :
    ∃ K₀ J : ℕ, ∀ (W : Type u) [Fintype W] [DecidableEq W] [Nonempty W]
      (H : SimpleGraph W) [DecidableRel H.Adj] (m : ℕ),
      (∀ v, H.degree v + 2 ≤ m) →
      (K₀ : ℝ) * Real.log (Fintype.card W + (1 : ℝ)) ≤ m → m ≤ 2 * Fintype.card W →
      ∀ (I : Finset W), Partition H m t a I → Partition H m t coarse I →
      weak H m t a I ⊆ leftover H m t coarse I →
      ∀ (N : ℕ) (Y : Fin N → Finset W), (∀ i j, i ≠ j → Disjoint (Y i) (Y j)) →
      (∀ i, DenseBlock H m (Y i)) →
      ∀ f : (W → ℕ) → ℝ, finNormSq (Ω H (unifList m)) f = 1 →
      finInner (Ω H (unifList m)) f (Lop H (unifList m) f) ≤
        1 / ((Fintype.card W : ℝ) + 1)^J →
      let S := leftover H m t a I
      let low := S.filter (fun s => degreeIn H S s < ζ * m)
      let Z : ℝ := N * (1 + σ * (1 + 2 * m))
      let T := ⌈8 / β * Z * (Fintype.card W : ℝ) * Real.log (2 * (m : ℝ))⌉₊
      precisionError H m f S low (fun s => siteThreshold H m I t a b s * m)
        (fun s => sepScale b * separation H m I t a s * m) Y T ≤
        1 / ((Fintype.card W : ℝ) + 1)^r := by
  obtain ⟨J₁,h₁⟩ := precision.{u} r hβ hσ
  obtain ⟨K₀,J₂,h₂⟩ := two_scales.{u} h ha ha' ht hta hz J₁
  refine ⟨K₀,J₁+J₂,?_⟩
  intro W _ _ _ H _ m hdeg hlo hhi I hP hP' hw N Y hd hy f hf hD S low Z T
  have hJ (j : ℕ) (hj : j ≤ J₁+J₂) := hD.trans
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by simp) hj))
  have hs := h₂ W H m hdeg hlo hhi I hP hP' hw f hf (hJ J₂ (by omega))
  refine h₁ hdeg hhi Y hd hy f S low _ _ (hJ J₁ (by omega)) ?_ ?_
  · intro s hmem
    exact (varying_floor_le f _ hmem).trans ((le_add_of_nonneg_right
      (varying_nonneg _ _ _)).trans hs)
  · intro s hmem
    exact (varying_floor_le f _ hmem).trans ((le_add_of_nonneg_left
      (varying_nonneg _ _ _)).trans hs)

end Endpoint.Sweep.Close
