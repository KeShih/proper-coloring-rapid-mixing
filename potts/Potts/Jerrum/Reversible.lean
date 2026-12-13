import ColoringFiveQuarters.Consequences
import Potts.Freeze.Algebra

/-! # Weighted reversible positive semidefinite chains

Finite theory for a Markov kernel `P` on a finite state set `X`, reversible with
respect to a positive weight `π` (not necessarily normalized), with nonnegative
spectrum. We prove

* the Dirichlet form identity `⟨f, (I - P) f⟩_π = energy / Z`;
* Dirichlet comparison and spectral gap transfer from off-diagonal domination;
* the worst-start total variation bound
  `d_TV(P^t(x₀, ·), μ) ≤ ½ √(1/μ(x₀) - 1) · exp(-γ t)` for a gap `γ`,
  where `μ = π / Z` (no laziness is needed, only nonnegative spectrum);
* the bridge to the uniform notions `IsRevPSDChain`, `HasChainGap`, `tvDist`
  of the endpoint package (`π ≡ 1`).

The expectation `pE` and variance `pVar` have the same formulas as `Potts.wE` and
`Potts.wVar` (for `α = V → ℕ` they agree by `rfl`).
-/

open Finset ColoringFiveQuarters

set_option linter.unusedSectionVars false

namespace Potts.Jerrum

noncomputable section

variable {α : Type*} [DecidableEq α]

/-- Expectation of `f` under the normalized weight `π` on `X`. -/
def pE (X : Finset α) (π f : α → ℝ) : ℝ := (∑ x ∈ X, π x * f x) / ∑ x ∈ X, π x

/-- Variance of `f` under the normalized weight `π` on `X`. -/
def pVar (X : Finset α) (π f : α → ℝ) : ℝ := pE X π fun x => (f x - pE X π f) ^ 2

/-- Dirichlet form `⟨f, (I - P) f⟩_μ` for the normalized weight `μ = π / Z`. -/
def wDir (X : Finset α) (π : α → ℝ) (P : α → α → ℝ) (f : α → ℝ) : ℝ :=
  pE X π fun x => f x * (f x - markovApply X P f x)

/-- A `π`-reversible Markov kernel on `X` with nonnegative spectrum. -/
structure IsWRevPSD (X : Finset α) (π : α → ℝ) (P : α → α → ℝ) : Prop where
  nonneg : ∀ x ∈ X, ∀ y ∈ X, 0 ≤ P x y
  row_sum : ∀ x ∈ X, ∑ y ∈ X, P x y = 1
  rev : ∀ x ∈ X, ∀ y ∈ X, π x * P x y = π y * P y x
  psd : ∀ f : α → ℝ, 0 ≤ ∑ x ∈ X, π x * f x * markovApply X P f x

/-- Spectral gap at least `γ` in `L²(π)`. -/
def HasWGap (X : Finset α) (π : α → ℝ) (P : α → α → ℝ) (γ : ℝ) : Prop :=
  ∀ f : α → ℝ, γ * pVar X π f ≤ wDir X π P f

/-- Total variation distance of `p` from the normalized weight `π / Z`. -/
def wTV (X : Finset α) (π p : α → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ y ∈ X, |p y - π y / ∑ z ∈ X, π z|

/-- Unnormalized bilinear form `Σ_x π(x) f(x) (P g)(x)`. -/
def bform (X : Finset α) (π : α → ℝ) (P : α → α → ℝ) (f g : α → ℝ) : ℝ :=
  ∑ x ∈ X, π x * f x * markovApply X P g x

section Basic

variable {X : Finset α} {π : α → ℝ} {P : α → α → ℝ}

theorem bform_comm (hrev : ∀ x ∈ X, ∀ y ∈ X, π x * P x y = π y * P y x)
    (f g : α → ℝ) : bform X π P f g = bform X π P g f := by
  unfold bform markovApply
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y hy => Finset.sum_congr rfl fun x hx => ?_
  have h := hrev x hx y hy
  calc π x * f x * (P x y * g y) = (π x * P x y) * f x * g y := by ring
    _ = (π y * P y x) * f x * g y := by rw [h]
    _ = π y * g y * (P y x * f x) := by ring

theorem markovApply_one (hrow : ∀ x ∈ X, ∑ y ∈ X, P x y = 1) {x : α} (hx : x ∈ X) :
    markovApply X P (fun _ => 1) x = 1 := by
  unfold markovApply
  simpa using hrow x hx

/-- `π` is stationary: `Σ π (P g) = Σ π g`. -/
theorem sum_weight_markovApply (hrow : ∀ x ∈ X, ∑ y ∈ X, P x y = 1)
    (hrev : ∀ x ∈ X, ∀ y ∈ X, π x * P x y = π y * P y x) (g : α → ℝ) :
    ∑ x ∈ X, π x * markovApply X P g x = ∑ x ∈ X, π x * g x := by
  have h := bform_comm hrev (fun _ => 1) g
  unfold bform at h
  have h2 : ∑ x ∈ X, π x * g x * markovApply X P (fun _ => 1) x = ∑ x ∈ X, π x * g x :=
    Finset.sum_congr rfl fun x hx => by rw [markovApply_one hrow hx, mul_one]
  rw [h2] at h
  simpa using h

theorem markovApply_add' (f g : α → ℝ) (s : ℝ) (x : α) :
    markovApply X P (fun y => f y + s * g y) x = markovApply X P f x + s * markovApply X P g x := by
  unfold markovApply
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Cauchy–Schwarz for the positive semidefinite form `bform`. -/
theorem bform_sq_le (hP : IsWRevPSD X π P) (f g : α → ℝ) :
    bform X π P f g ^ 2 ≤ bform X π P f f * bform X π P g g := by
  have hquad : ∀ s : ℝ, 0 ≤ bform X π P g g * (s * s) + 2 * bform X π P f g * s +
      bform X π P f f := by
    intro s
    have h := hP.psd (fun y => f y + s * g y)
    have hexp : ∑ x ∈ X, π x * (f x + s * g x) * markovApply X P (fun y => f y + s * g y) x =
        bform X π P f f + s * bform X π P f g + s * bform X π P g f +
          s * s * bform X π P g g := by
      unfold bform
      simp_rw [markovApply_add', Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hexp, bform_comm hP.rev g f] at h
    linarith
  have hd := discrim_le_zero hquad
  unfold discrim at hd
  nlinarith

/-- The Dirichlet energy equals `Σ π f (f - P f)` for a reversible stochastic kernel. -/
theorem energy_eq (hrow : ∀ x ∈ X, ∑ y ∈ X, P x y = 1)
    (hrev : ∀ x ∈ X, ∀ y ∈ X, π x * P x y = π y * P y x) (f : α → ℝ) :
    Freeze.energy X π P f = ∑ x ∈ X, π x * f x * (f x - markovApply X P f x) := by
  have hT1 : ∑ x ∈ X, ∑ y ∈ X, π x * P x y * (f x ^ 2 - f x * f y) =
      ∑ x ∈ X, π x * f x * (f x - markovApply X P f x) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    unfold markovApply
    have h1 : ∑ y ∈ X, π x * P x y * (f x ^ 2 - f x * f y) =
        π x * f x * (f x * ∑ y ∈ X, P x y) - π x * f x * ∑ y ∈ X, P x y * f y := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h1, hrow x hx]
    ring
  have hT2 : ∑ x ∈ X, ∑ y ∈ X, π x * P x y * (f y ^ 2 - f x * f y) =
      ∑ x ∈ X, ∑ y ∈ X, π x * P x y * (f x ^ 2 - f x * f y) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y hy => Finset.sum_congr rfl fun x hx => ?_
    rw [hrev x hx y hy]
    ring
  unfold Freeze.energy
  have hsplit : ∀ x y, π x * P x y * (f x - f y) ^ 2 / 2 =
      (π x * P x y * (f x ^ 2 - f x * f y) + π x * P x y * (f y ^ 2 - f x * f y)) / 2 :=
    fun x y => by ring
  simp_rw [hsplit, ← Finset.sum_div, Finset.sum_add_distrib]
  rw [hT2, hT1]
  ring

theorem sum_weight_pos (hπ : ∀ x ∈ X, 0 < π x) {x₀ : α} (hx₀ : x₀ ∈ X) :
    0 < ∑ x ∈ X, π x :=
  Finset.sum_pos hπ ⟨x₀, hx₀⟩

/-- Dirichlet form as normalized energy. -/
theorem wDir_eq_energy (hrow : ∀ x ∈ X, ∑ y ∈ X, P x y = 1)
    (hrev : ∀ x ∈ X, ∀ y ∈ X, π x * P x y = π y * P y x) (f : α → ℝ) :
    wDir X π P f = Freeze.energy X π P f / ∑ x ∈ X, π x := by
  rw [energy_eq hrow hrev]
  unfold wDir pE
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- **Dirichlet comparison.** Off-diagonal domination `c H ≤ M` gives
`c ⟨f, (I - H) f⟩ ≤ ⟨f, (I - M) f⟩`. -/
theorem wDir_compare {M H : α → α → ℝ} {c : ℝ} (hπ : ∀ x ∈ X, 0 ≤ π x)
    (hM : IsWRevPSD X π M) (hH : IsWRevPSD X π H)
    (hdom : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → c * H x y ≤ M x y) (f : α → ℝ) :
    c * wDir X π H f ≤ wDir X π M f := by
  rw [wDir_eq_energy hM.row_sum hM.rev, wDir_eq_energy hH.row_sum hH.rev, mul_div_assoc']
  exact div_le_div_of_nonneg_right (Freeze.compare_energy X π M H f c hπ hdom)
    (Finset.sum_nonneg hπ)

/-- **Gap transfer.** -/
theorem hasWGap_of_compare {M H : α → α → ℝ} {c γ : ℝ} (hπ : ∀ x ∈ X, 0 ≤ π x)
    (hM : IsWRevPSD X π M) (hH : IsWRevPSD X π H)
    (hdom : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → c * H x y ≤ M x y) (hc : 0 ≤ c)
    (hgap : HasWGap X π H γ) : HasWGap X π M (c * γ) := by
  intro f
  calc c * γ * pVar X π f = c * (γ * pVar X π f) := by ring
    _ ≤ c * wDir X π H f := mul_le_mul_of_nonneg_left (hgap f) hc
    _ ≤ wDir X π M f := wDir_compare hπ hM hH hdom f

end Basic

section TV

variable {X : Finset α} {π : α → ℝ} {P : α → α → ℝ}

/-- For mean-zero `u`, the gap gives `⟨u, P u⟩_π ≤ (1 - γ) ‖u‖²_π` (unnormalized). -/
theorem bform_le_of_gap {γ : ℝ} (hgap : HasWGap X π P γ) (hZ : 0 < ∑ x ∈ X, π x)
    {u : α → ℝ} (hu : ∑ x ∈ X, π x * u x = 0) :
    bform X π P u u ≤ (1 - γ) * ∑ x ∈ X, π x * u x ^ 2 := by
  have h := hgap u
  unfold pVar wDir pE at h
  rw [hu, zero_div] at h
  simp only [sub_zero] at h
  rw [mul_div_assoc', div_le_div_iff_of_pos_right hZ] at h
  have h2 : ∑ x ∈ X, π x * (u x * (u x - markovApply X P u x)) =
      ∑ x ∈ X, π x * u x ^ 2 - bform X π P u u := by
    unfold bform
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h2] at h
  linarith

theorem sqnorm_nonneg (hπ : ∀ x ∈ X, 0 < π x) (u : α → ℝ) :
    0 ≤ ∑ x ∈ X, π x * u x ^ 2 :=
  Finset.sum_nonneg fun x hx => mul_nonneg (hπ x hx).le (sq_nonneg _)

/-- One-step `L²(π)` contraction on mean-zero functions. -/
theorem sqnorm_markovApply_le {γ : ℝ} (hπ : ∀ x ∈ X, 0 < π x) (hP : IsWRevPSD X π P)
    (hgap : HasWGap X π P γ) (hγ : γ ≤ 1) (hZ : 0 < ∑ x ∈ X, π x)
    {u : α → ℝ} (hu : ∑ x ∈ X, π x * u x = 0) :
    ∑ x ∈ X, π x * markovApply X P u x ^ 2 ≤ (1 - γ) ^ 2 * ∑ x ∈ X, π x * u x ^ 2 := by
  set w := markovApply X P u with hw
  have hwmean : ∑ x ∈ X, π x * w x = 0 := by
    rw [hw, sum_weight_markovApply hP.row_sum hP.rev, hu]
  have hNw : ∑ x ∈ X, π x * w x ^ 2 = bform X π P u w := by
    rw [bform_comm hP.rev]
    unfold bform
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h1 := bform_le_of_gap hgap hZ hu
  have h2 := bform_le_of_gap hgap hZ hwmean
  have hcs := bform_sq_le hP u w
  have hpu := hP.psd u
  have hpw := hP.psd w
  have hNu := sqnorm_nonneg hπ u
  have hNw0 := sqnorm_nonneg hπ w
  rw [← hNw] at hcs
  have hprod : bform X π P u u * bform X π P w w ≤
      ((1 - γ) * ∑ x ∈ X, π x * u x ^ 2) * ((1 - γ) * ∑ x ∈ X, π x * w x ^ 2) :=
    mul_le_mul h1 h2 hpw (mul_nonneg (by linarith) hNu)
  rcases hNw0.lt_or_eq with hpos | hzero
  · have : (∑ x ∈ X, π x * w x ^ 2) * (∑ x ∈ X, π x * w x ^ 2) ≤
        ((1 - γ) ^ 2 * ∑ x ∈ X, π x * u x ^ 2) * ∑ x ∈ X, π x * w x ^ 2 := by
      nlinarith
    exact le_of_mul_le_mul_right this hpos
  · rw [← hzero]
    exact mul_nonneg (sq_nonneg _) hNu

/-- With a gap larger than one, every mean-zero function vanishes in `L²(π)`. -/
theorem sqnorm_eq_zero_of_gap_gt_one {γ : ℝ} (hπ : ∀ x ∈ X, 0 < π x) (hP : IsWRevPSD X π P)
    (hgap : HasWGap X π P γ) (hγ : 1 < γ) (hZ : 0 < ∑ x ∈ X, π x)
    {u : α → ℝ} (hu : ∑ x ∈ X, π x * u x = 0) :
    ∑ x ∈ X, π x * u x ^ 2 = 0 := by
  have h1 := bform_le_of_gap hgap hZ hu
  have h2 := hP.psd u
  have h3 := sqnorm_nonneg hπ u
  unfold bform at h1
  nlinarith

/-- Density error `Z P^t(x₀, y) / π(y) - 1` of the chain started at `x₀`. -/
def dens (X : Finset α) (π : α → ℝ) (P : α → α → ℝ) (x₀ : α) (t : ℕ) (y : α) : ℝ :=
  (∑ z ∈ X, π z) * markovPow X P t x₀ y / π y - 1

theorem dens_succ (hπ : ∀ x ∈ X, 0 < π x) (hP : IsWRevPSD X π P) {x₀ : α} (hx₀ : x₀ ∈ X)
    (t : ℕ) {y : α} (hy : y ∈ X) :
    dens X π P x₀ (t + 1) y = markovApply X P (dens X π P x₀ t) y := by
  unfold dens markovApply
  rw [markovPow_succ_right X P t x₀ hx₀ y hy]
  set Z := ∑ z ∈ X, π z
  have hterm : ∀ z ∈ X, P y z * (Z * markovPow X P t x₀ z / π z - 1) =
      Z * (markovPow X P t x₀ z * P z y) / π y - P y z := by
    intro z hz
    have hr := hP.rev z hz y hy
    have hzpos := hπ z hz
    have hypos := hπ y hy
    have hPyz : P y z = π z * P z y / π y := by
      rw [eq_div_iff hypos.ne']; linarith
    rw [hPyz]
    field_simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, hP.row_sum y hy, ← Finset.sum_div,
    ← Finset.mul_sum]

theorem dens_mean (hπ : ∀ x ∈ X, 0 < π x) (hP : IsWRevPSD X π P) {x₀ : α} (hx₀ : x₀ ∈ X)
    (t : ℕ) : ∑ y ∈ X, π y * dens X π P x₀ t y = 0 := by
  induction t with
  | zero =>
    unfold dens
    have h : ∀ y ∈ X, π y * ((∑ z ∈ X, π z) * markovPow X P 0 x₀ y / π y - 1) =
        (∑ z ∈ X, π z) * (if x₀ = y then 1 else 0) - π y := by
      intro y hy
      have := (hπ y hy).ne'
      simp only [markovPow]
      field_simp
    rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
      if_pos hx₀]
    ring
  | succ t ih =>
    rw [Finset.sum_congr rfl fun y hy => by rw [dens_succ hπ hP hx₀ t hy],
      sum_weight_markovApply hP.row_sum hP.rev, ih]

theorem dens_zero_sqnorm (hπ : ∀ x ∈ X, 0 < π x) {x₀ : α} (hx₀ : x₀ ∈ X) :
    ∑ y ∈ X, π y * dens X π P x₀ 0 y ^ 2 =
      (∑ z ∈ X, π z) * ((∑ z ∈ X, π z) / π x₀ - 1) := by
  unfold dens
  set Z := ∑ z ∈ X, π z with hZ
  simp only [markovPow]
  rw [← Finset.add_sum_erase X _ hx₀]
  have hrest : ∑ y ∈ X.erase x₀, π y * (Z * (if x₀ = y then (1 : ℝ) else 0) / π y - 1) ^ 2 =
      ∑ y ∈ X.erase x₀, π y := by
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [if_neg (Finset.ne_of_mem_erase hy).symm]
    simp
  rw [hrest, Finset.sum_erase_eq_sub hx₀, if_pos rfl]
  have := (hπ x₀ hx₀).ne'
  field_simp
  ring

theorem dens_sqnorm_le (hπ : ∀ x ∈ X, 0 < π x) (hP : IsWRevPSD X π P) {γ : ℝ}
    (hgap : HasWGap X π P γ) {x₀ : α} (hx₀ : x₀ ∈ X) (t : ℕ) :
    ∑ y ∈ X, π y * dens X π P x₀ t y ^ 2 ≤
      Real.exp (-γ * t) ^ 2 * ((∑ z ∈ X, π z) * ((∑ z ∈ X, π z) / π x₀ - 1)) := by
  have hZ := sum_weight_pos hπ hx₀
  rw [← dens_zero_sqnorm (P := P) hπ hx₀]
  rcases le_or_gt γ 1 with hγ | hγ
  · have hind : ∀ s : ℕ, ∑ y ∈ X, π y * dens X π P x₀ s y ^ 2 ≤
        ((1 - γ) ^ s) ^ 2 * ∑ y ∈ X, π y * dens X π P x₀ 0 y ^ 2 := by
      intro s
      induction s with
      | zero => simp
      | succ s ih =>
        rw [Finset.sum_congr rfl fun y hy => by rw [dens_succ hπ hP hx₀ s hy]]
        calc _ ≤ (1 - γ) ^ 2 * ∑ y ∈ X, π y * dens X π P x₀ s y ^ 2 :=
              sqnorm_markovApply_le hπ hP hgap hγ hZ (dens_mean hπ hP hx₀ s)
          _ ≤ (1 - γ) ^ 2 * (((1 - γ) ^ s) ^ 2 * ∑ y ∈ X, π y * dens X π P x₀ 0 y ^ 2) :=
              mul_le_mul_of_nonneg_left ih (sq_nonneg _)
          _ = _ := by ring
    have hexp : (1 - γ) ^ t ≤ Real.exp (-γ * t) := by
      have hb : 1 - γ ≤ Real.exp (-γ) := by linarith [Real.add_one_le_exp (-γ)]
      calc (1 - γ) ^ t ≤ Real.exp (-γ) ^ t := pow_le_pow_left₀ (by linarith) hb t
        _ = Real.exp (-γ * t) := by rw [← Real.exp_nat_mul]; ring_nf
    refine (hind t).trans (mul_le_mul_of_nonneg_right ?_ (sqnorm_nonneg hπ _))
    exact pow_le_pow_left₀ (pow_nonneg (by linarith) t) hexp 2
  · rw [sqnorm_eq_zero_of_gap_gt_one hπ hP hgap hγ hZ (dens_mean hπ hP hx₀ t)]
    exact mul_nonneg (sq_nonneg _) (sqnorm_nonneg hπ _)

/-- **Worst-start total variation from the spectral gap.** For a `π`-reversible
chain with nonnegative spectrum and gap `γ`, started at `x₀`,
`d_TV(P^t(x₀,·), π/Z) ≤ ½ √(Z/π(x₀) - 1) · exp(-γ t)`. -/
theorem wTV_le_of_gap (hπ : ∀ x ∈ X, 0 < π x) (hP : IsWRevPSD X π P) {γ : ℝ}
    (hgap : HasWGap X π P γ) {x₀ : α} (hx₀ : x₀ ∈ X) (t : ℕ) :
    wTV X π (markovPow X P t x₀) ≤
      (1 / 2 : ℝ) * Real.sqrt ((∑ z ∈ X, π z) / π x₀ - 1) * Real.exp (-γ * t) := by
  have hZ := sum_weight_pos hπ hx₀
  set Z := ∑ z ∈ X, π z with hZdef
  have hA : 0 ≤ Z / π x₀ - 1 := by
    rw [sub_nonneg, one_le_div (hπ x₀ hx₀)]
    exact Finset.single_le_sum (fun x hx => (hπ x hx).le) hx₀
  have habs : ∀ y ∈ X, |markovPow X P t x₀ y - π y / Z| = π y * |dens X π P x₀ t y| / Z := by
    intro y hy
    have hy0 := hπ y hy
    have : markovPow X P t x₀ y - π y / Z = (π y / Z) * dens X π P x₀ t y := by
      unfold dens
      field_simp
      ring
    rw [this, abs_mul, abs_of_pos (div_pos hy0 hZ)]
    ring
  have htv : wTV X π (markovPow X P t x₀) =
      (∑ y ∈ X, π y * |dens X π P x₀ t y|) / (2 * Z) := by
    unfold wTV
    rw [← hZdef, Finset.sum_congr rfl habs, ← Finset.sum_div]
    field_simp
  have hcs : (∑ y ∈ X, π y * |dens X π P x₀ t y|) ^ 2 ≤
      Z * ∑ y ∈ X, π y * dens X π P x₀ t y ^ 2 :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul X (fun x hx => (hπ x hx).le)
      (fun x hx => mul_nonneg (hπ x hx).le (sq_nonneg _))
      (fun x _ => by rw [mul_pow, sq_abs]; nlinarith [sq_nonneg (π x)])
  have hN := dens_sqnorm_le hπ hP hgap hx₀ t
  rw [← hZdef] at hN
  have hS0 : 0 ≤ ∑ y ∈ X, π y * |dens X π P x₀ t y| :=
    Finset.sum_nonneg fun y hy => mul_nonneg (hπ y hy).le (abs_nonneg _)
  have hsq : (∑ y ∈ X, π y * |dens X π P x₀ t y|) ^ 2 ≤
      (Z * (Real.exp (-γ * t) * Real.sqrt (Z / π x₀ - 1))) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hA]
    calc _ ≤ Z * ∑ y ∈ X, π y * dens X π P x₀ t y ^ 2 := hcs
      _ ≤ Z * (Real.exp (-γ * t) ^ 2 * (Z * (Z / π x₀ - 1))) :=
          mul_le_mul_of_nonneg_left hN hZ.le
      _ = _ := by ring
  have hle : ∑ y ∈ X, π y * |dens X π P x₀ t y| ≤
      Z * (Real.exp (-γ * t) * Real.sqrt (Z / π x₀ - 1)) :=
    le_of_pow_le_pow_left₀ two_ne_zero
      (mul_nonneg hZ.le (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))) hsq
  rw [htv, div_le_iff₀ (by linarith)]
  nlinarith [Real.exp_pos (-γ * t), Real.sqrt_nonneg (Z / π x₀ - 1)]

/-- The same bound in terms of a lower bound `μmin ≤ μ(x₀) = π(x₀)/Z`. -/
theorem wTV_le_of_gap_min (hπ : ∀ x ∈ X, 0 < π x) (hP : IsWRevPSD X π P) {γ : ℝ}
    (hgap : HasWGap X π P γ) {x₀ : α} (hx₀ : x₀ ∈ X) {μmin : ℝ} (hμ0 : 0 < μmin)
    (hμ : μmin ≤ π x₀ / ∑ z ∈ X, π z) (t : ℕ) :
    wTV X π (markovPow X P t x₀) ≤
      (1 / 2 : ℝ) * Real.sqrt (1 / μmin - 1) * Real.exp (-γ * t) := by
  refine (wTV_le_of_gap hπ hP hgap hx₀ t).trans ?_
  have hZ := sum_weight_pos hπ hx₀
  have h1 : (∑ z ∈ X, π z) / π x₀ ≤ 1 / μmin := by
    rw [div_le_div_iff₀ (hπ x₀ hx₀) hμ0]
    rw [le_div_iff₀ hZ] at hμ
    linarith
  gcongr

end TV

section Uniform

/-! ### Uniform weight: the endpoint notions -/

variable {X : Finset α} {M : α → α → ℝ}

theorem pE_one (g : α → ℝ) : pE X (fun _ => 1) g = finE X g := by
  unfold pE finE
  simp

theorem pVar_one (f : α → ℝ) : pVar X (fun _ => 1) f = finVar X f := by
  unfold pVar finVar finNormSq finInner
  rw [pE_one, pE_one]
  congr 1
  ext x
  ring

theorem wDir_one (f : α → ℝ) :
    wDir X (fun _ => 1) M f = finInner X f (fun x => f x - markovApply X M f x) := by
  unfold wDir finInner
  rw [pE_one]

theorem hasWGap_one_iff {γ : ℝ} : HasWGap X (fun _ => 1) M γ ↔ HasChainGap X M γ := by
  unfold HasWGap HasChainGap
  simp only [pVar_one, wDir_one]

theorem isWRevPSD_one (hM : IsRevPSDChain X M) : IsWRevPSD X (fun _ => 1) M where
  nonneg := hM.nonneg
  row_sum := hM.row_sum
  rev := fun x hx y hy => by rw [hM.symm x hx y hy]
  psd := fun f => by
    have h := hM.psd f
    unfold finInner finE at h
    rcases X.eq_empty_or_nonempty with hX | hX
    · simp [hX]
    have hc : (0 : ℝ) < X.card := Nat.cast_pos.mpr hX.card_pos
    have h2 : 0 ≤ ∑ x ∈ X, f x * markovApply X M f x := by
      have := mul_nonneg h hc.le
      rwa [div_mul_cancel₀ _ hc.ne'] at this
    simpa using h2

theorem wTV_one (p : α → ℝ) : wTV X (fun _ => 1) p = tvDist X p := by
  unfold wTV tvDist
  simp

/-- Uniform worst-start bound with the sharp prefactor `√(|Ω| - 1) = √(1/μ_min - 1)`. -/
theorem tvDist_le_of_gap_sharp (hM : IsRevPSDChain X M) {γ : ℝ} (hgap : HasChainGap X M γ)
    {x₀ : α} (hx₀ : x₀ ∈ X) (t : ℕ) :
    tvDist X (fun y => markovPow X M t x₀ y) ≤
      (1 / 2 : ℝ) * Real.sqrt ((X.card : ℝ) - 1) * Real.exp (-γ * t) := by
  have h := wTV_le_of_gap (X := X) (π := fun _ => 1) (fun _ _ => one_pos) (isWRevPSD_one hM)
    (hasWGap_one_iff.mpr hgap) hx₀ t
  rw [wTV_one] at h
  simpa using h

end Uniform

end

end Potts.Jerrum
