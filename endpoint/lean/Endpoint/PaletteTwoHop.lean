import Endpoint.PaletteTwoHopCancel
import Endpoint.PaletteTwoHopDegree
import Endpoint.PaletteTwoHopDirect
import Endpoint.PaletteTwoHopIndirect

/-! # Singleton paths and the weighted attachment term -/

open Finset ColoringFiveQuarters
namespace Endpoint.TwoHop
noncomputable section
variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
  (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset C) (S : Finset V) (S₀ : Finset V)
  (f : (V → C) → ℝ)

local notation "q" => (P.card : ℝ)
local notation "n" => (Fintype.card V : ℝ)
local notation "X" => (Ω G (fun _ => P))

private lemma t_add (a b : (V → C) → ℝ) :
    test G P f (fun x => a x + b x) = test G P f a + test G P f b := by
  simp only [test,mul_add,finE_add]

private lemma t_scale (c : ℝ) (a : (V → C) → ℝ) :
    test G P f (fun x => c * a x) = c * test G P f a := by
  unfold test
  simp_rw [mul_left_comm (f _ ^ 2) c]
  exact finE_smul ..

private lemma t_const (c : ℝ) :
    test G P f (fun _ => c) = c * finNormSq X f := by
  unfold test finNormSq finInner
  simp_rw [mul_comm (f _ ^ 2) c, sq]
  exact finE_smul ..

private lemma t_mono {a b : (V → C) → ℝ} (h : ∀ x ∈ X, a x ≤ b x) :
    test G P f a ≤ test G P f b :=
  finE_mono _ (fun x hx => mul_le_mul_of_nonneg_left (h x hx) (sq_nonneg _))

omit [DecidableEq C] in
private lemma close_estimate {a r φ z u b d k t : ℝ}
    (ha : 0 ≤ a) (hp : 0 ≤ φ) (hr : 2800 * r ≤ a * q)
    (h : 49 / 50 * a * q^2 * φ ≤
       2 * u + 10 * q * z + 6 * q * b + 2 * q * k + q^2 * t)
    (hz : z ≤ 2 * r * φ + q * t)
    (hb : b ≤ 12 * z + 4 * q * d)
    (hu : u ≤ 24 * q * b + 8 * q^2 * d) :
    a * q^2 * φ ≤ 4 * q * k + 464 * q^2 * d + 1318 * q^2 * t := by
  have hr' : 1316 * r * q * φ ≤ 48 / 100 * a * q^2 * φ := by
    linarith only [mul_le_mul_of_nonneg_right hr (show 0 ≤ q * φ by positivity),
      show 0 ≤ a * q^2 * φ by positivity]
  linarith only [h,hr',hu,mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg P.card),
    mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg P.card)]

variable (hd : ∀ i, G.degree i + 2 ≤ P.card) (r χ : ℝ) (hr : 1 ≤ r)
    (hsmall : 2800 * r ≤ χ * P.card) (hχ : 0 ≤ χ) (hχ' : χ ≤ 1)
    (h₀ : ∀ i ∈ S₀, (outside G S i : ℝ) ≤ χ * P.card / 100)
    (hlink : ∀ s ∈ S, Geometry.edges G (G.neighborFinset s) (G.neighborFinset s) ≤
      (1 - χ) * (P.card : ℝ) ^ 2)

include hd hr hsmall hχ hχ' h₀ hlink

/-- Two-step estimate for the original coloring law, using a common
threshold for all singleton vertices. The test need not be normalized. -/
theorem singleton_paths :
    χ * q ^ 2 * test G P f (Phi G P S r) ≤
      4 * q * test G P f (cost G P S S₀ r) + 464 * q ^ 2 * energy G P f +
      1318 * q ^ 2 * (n * Real.exp (-r) * finNormSq X f) := by
  let z := fun x => ∑ s ∈ S, taper G P r x s * A G P x s
  let u := fun x => ∑ s ∈ S, taper G P r x s * Uplus G P S x s
  let b := fun x => ∑ s ∈ S, taper G P r x s * Ftot G P S x s
  have hp : 0 ≤ test G P f (Phi G P S r) :=
    finE_nonneg _ fun x _ => mul_nonneg (sq_nonneg _)
      (sum_nonneg fun s _ => (Real.exp_pos _).le)
  have hz := t_mono G P f (a := z)
    (b := fun x => 2 * r * Phi G P S r x + q * (n * Real.exp (-r)))
    fun x _ => sum_avail_tail G P S x r (by linarith)
  rw [t_add,t_scale,t_const] at hz
  have h := t_mono G P f (a := fun x => 49 / 50 * χ * q^2 * Phi G P S r x)
    (b := fun x => 2 * u x + 10 * q * z x + 6 * q * b x +
       2 * q * cost G P S S₀ r x + q^2 * (n * Real.exp (-r))) (by
    intro x hx
    have hc := cancel G P S x r hd hx χ hχ hχ' hlink
    have he := degree_bound G P S S₀ hd x hx r χ hr hχ h₀
    dsimp only [u,z,b]
    linarith only [hc,he])
  rw [t_add,t_add,t_add,t_add,t_scale,t_scale,t_scale,t_scale,t_scale,t_const] at h
  rw [mul_assoc (q ^ 2) (n * Real.exp (-r))] at h
  rw [mul_assoc q (n * Real.exp (-r))] at hz
  exact close_estimate P hχ hp hsmall h hz (direct G P S hd r f) (indirect G P S hd r f)

end
end Endpoint.TwoHop
