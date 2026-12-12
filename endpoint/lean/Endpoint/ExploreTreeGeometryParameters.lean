import Endpoint.ExploreTreeGeometryCost
import Endpoint.ExploreTreeGeometryDirect

/-! # Consistent cutoff choices for the exploration

After the local prices are known, the row and singleton cutoffs can be made
arbitrarily small. The dyadic cutoff is then fixed before choosing the common
boundary coefficient. All bounds persist when that coefficient decreases.
-/

namespace Endpoint.Explore

open Real

private theorem small_multiplier (x : ℝ) {u t : ℝ} (hu : 0 < u) (ht : 0 < t) :
    ∃ d : ℝ, 0 < d ∧ d ≤ u ∧ ∀ b : ℝ, 0 ≤ b → b ≤ d → b*x ≤ t := by
  let d := min u (t / (|x| + 1))
  refine ⟨d, by unfold d; positivity, min_le_left _ _, ?_⟩
  intro b hb hbd
  have h := (le_div_iff₀ (by positivity : 0 < |x| + 1)).mp (hbd.trans (min_le_right _ _))
  exact (mul_le_mul_of_nonneg_left
    ((le_abs_self x).trans (le_add_of_nonneg_right zero_le_one)) hb).trans h

/-- The primary-island cutoff is independent of the price of other singletons. -/
theorem exists_primary_cutoff (MY : ℝ) :
    ∃ g : ℝ, 0 < g ∧ g ≤ 1/4 ∧ g*MY ≤ 1/2 := by
  obtain ⟨g,hg,hu,ht⟩ := small_multiplier MY (by norm_num : (0:ℝ) < 1/4)
    (by norm_num : (0:ℝ) < 1/2)
  exact ⟨g,hg,hu,ht _ hg.le le_rfl⟩

/-- The independent upper bounds allow the earlier geometric and support
requirements to constrain both small parameters. -/
theorem exists_contact_scales (MY MT MO : ℝ) {ηmax ζmax : ℝ}
    (hη : 0 < ηmax) (hζ : 0 < ζmax) :
    ∃ η ζ : ℝ, (0 < η ∧ η ≤ ηmax) ∧ (0 < ζ ∧ ζ ≤ ζmax) ∧
      η*(MY + MO + 1) ≤ 1 ∧ ζ*(MO + MT/(η/2) + 1) ≤ 1/2 := by
  obtain ⟨η,hη',hηm,hy⟩ := small_multiplier (MY + MO + 1) hη zero_lt_one
  obtain ⟨ζ,hζ',hζm,hz⟩ := small_multiplier (MO + MT/(η/2) + 1) hζ
    (by norm_num : (0:ℝ) < 1/2)
  exact ⟨η,ζ,⟨hη',hηm⟩,⟨hζ',hζm⟩,hy _ hη'.le le_rfl,hz _ hζ'.le le_rfl⟩

/-- Conditions imposed on one island boundary after the bin threshold Q,
position cap R, row moment M and satellite price constant C have been fixed. -/
structure BoundaryLimits (Q R M C u ε : ℝ) (ℓ₀ : ℕ) (ξ b : ℝ) : Prop where
  positive : 0 < ξ
  small : ξ < 1
  dyadic : ξ = (1/2:ℝ)^ℓ₀
  boundary : b ≤ ξ
  large : b*R ≤ ξ
  incidence : Q*(2*b + (1/2:ℝ)^ℓ₀ * (2*ℓ₀ + 4)) ≤ 0.01
  island : M*b*R ≤ 1
  satellites : 4*C*b*exp (u+1)/ε ≤ 1

/-- A single positive boundary bound works for all smaller bounds.
No exterior singleton constant occurs in the hypotheses. -/
theorem exists_boundary_limits (Q R M C u ε : ℝ) (hQ : 1 ≤ Q) :
    ∃ (ℓ₀ : ℕ) (ξ b₀ : ℝ), 0 < ℓ₀ ∧ 0 < b₀ ∧
      ∀ b, 0 ≤ b → b ≤ b₀ → BoundaryLimits Q R M C u ε ℓ₀ ξ b := by
  obtain ⟨ℓ₀,hℓ,hcut⟩ := exists_dyadic_cutoff Q (zero_le_one.trans hQ)
  let ξ := (1/2:ℝ)^ℓ₀
  have hξ : 0 < ξ := by unfold ξ; positivity
  have hξ' : ξ < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  obtain ⟨b₁,h₁,h₁',hl⟩ := small_multiplier R hξ hξ
  obtain ⟨b₂,h₂,h₂',hi⟩ := small_multiplier (M*R) h₁ zero_lt_one
  obtain ⟨b₀,h₀,h₀',hs⟩ := small_multiplier (4*C*exp (u+1)/ε) h₂ zero_lt_one
  refine ⟨ℓ₀,ξ,b₀,hℓ,h₀,?_⟩
  intro b hb hbb
  have h₂b := hbb.trans h₀'
  have h₁b := h₂b.trans h₂'
  have hξb := h₁b.trans h₁'
  refine ⟨hξ,hξ',rfl,hξb,hl b hb h₁b,hcut b hξb,?_,?_⟩
  · exact le_trans (le_of_eq (by ring)) (hi b hb h₂b)
  · exact le_trans (le_of_eq (by ring)) (hs b hb hbb)

/-- Exceptional singleton prices can be discounted last. -/
theorem exists_exception_discount (C u R : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ*(2*C*exp (u+R)) ≤ 1 := by
  obtain ⟨δ,hδ,hδ',h⟩ := small_multiplier (2*C*exp (u+R)) zero_lt_one zero_lt_one
  exact ⟨δ,hδ,hδ',h _ hδ.le le_rfl⟩

end Endpoint.Explore
