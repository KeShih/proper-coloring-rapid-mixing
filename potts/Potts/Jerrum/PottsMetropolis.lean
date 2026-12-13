import Potts.Jerrum.Metropolis
import Potts.Mixing.Defs

/-! # Jerrum's Metropolis chain for the antiferromagnetic Potts model

Instance of `Potts.Jerrum.Metropolis` for the Potts weight on the uniform palette
`[k]`: `π(x) = ∏_{e monochromatic} β_e` (`Potts.pw` with lists `[k]`), real edge
factors `β_e ∈ (0, 1]`. A heat-bath gap `γ` (in the `Potts.wVar` normalization)
gives the Metropolis gap `γ / k` and worst-start TV mixing; the bound depends on
`μ_min ≥ (∏_e β_e) / k^n` and is not uniform in small edge factors.
-/

open Finset ColoringFiveQuarters

set_option linter.unusedSectionVars false

namespace Potts.Jerrum

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The gap notion `HasWGap` in the `Potts.wE` / `Potts.wVar` normalization. -/
theorem hasWGap_iff_wVar (X : Finset (V → ℕ)) (π : (V → ℕ) → ℝ) (P : (V → ℕ) → (V → ℕ) → ℝ)
    (γ : ℝ) :
    HasWGap X π P γ ↔
      ∀ f : (V → ℕ) → ℝ, γ * wVar X π f ≤ wE X π fun x => f x * (f x - markovApply X P f x) :=
  Iff.rfl

variable (G : SimpleGraph V) [DecidableRel G.Adj] (β : Sym2 V → ℝ) (k : ℕ)

/-- The Potts weight on the palette cube `[k]^V`. -/
abbrev pottsWeight : (V → ℕ) → ℝ := pw G β fun _ => range k

variable {G β k}

theorem pottsWeight_eq {x : V → ℕ} (hx : x ∈ cube V k) :
    pottsWeight G β k x = ∏ e ∈ mono G x, β e := by
  unfold pottsWeight pw
  rw [if_pos (show x ∈ Fintype.piFinset fun _ => range k from hx), one_mul]

theorem mono_subset (x : V → ℕ) : mono G x ⊆ G.edgeFinset := Finset.filter_subset _ _

theorem pottsWeight_pos (hβ : ∀ e ∈ G.edgeFinset, 0 < β e) {x : V → ℕ} (hx : x ∈ cube V k) :
    0 < pottsWeight G β k x := by
  rw [pottsWeight_eq hx]
  exact Finset.prod_pos fun e he => hβ e (mono_subset x he)

theorem pottsWeight_le_one (hβ : ∀ e ∈ G.edgeFinset, 0 < β e ∧ β e ≤ 1) {x : V → ℕ}
    (hx : x ∈ cube V k) : pottsWeight G β k x ≤ 1 := by
  rw [pottsWeight_eq hx]
  exact Finset.prod_le_one (fun e he => (hβ e (mono_subset x he)).1.le)
    fun e he => (hβ e (mono_subset x he)).2

/-- `π(x) ≥ ∏_{e ∈ E} β_e`. -/
theorem prod_le_pottsWeight (hβ : ∀ e ∈ G.edgeFinset, 0 < β e ∧ β e ≤ 1) {x : V → ℕ}
    (hx : x ∈ cube V k) : ∏ e ∈ G.edgeFinset, β e ≤ pottsWeight G β k x := by
  rw [pottsWeight_eq hx, ← Finset.prod_sdiff (mono_subset x)]
  have h1 : ∏ e ∈ G.edgeFinset \ mono G x, β e ≤ 1 :=
    Finset.prod_le_one (fun e he => (hβ e (Finset.mem_sdiff.mp he).1).1.le)
      fun e he => (hβ e (Finset.mem_sdiff.mp he).1).2
  have h2 : 0 ≤ ∏ e ∈ mono G x, β e :=
    Finset.prod_nonneg fun e he => (hβ e (mono_subset x he)).1.le
  calc (∏ e ∈ G.edgeFinset \ mono G x, β e) * ∏ e ∈ mono G x, β e
      ≤ 1 * ∏ e ∈ mono G x, β e := mul_le_mul_of_nonneg_right h1 h2
    _ = _ := one_mul _

theorem card_cube : (cube V k).card = k ^ Fintype.card V := by
  simp [cube, Fintype.card_piFinset]

/-- `Z ≤ k^n`. -/
theorem sum_pottsWeight_le (hβ : ∀ e ∈ G.edgeFinset, 0 < β e ∧ β e ≤ 1) :
    ∑ z ∈ cube V k, pottsWeight G β k z ≤ (k : ℝ) ^ Fintype.card V := by
  calc ∑ z ∈ cube V k, pottsWeight G β k z ≤ ∑ _z ∈ cube V k, (1 : ℝ) :=
        Finset.sum_le_sum fun z hz => pottsWeight_le_one hβ hz
    _ = (k : ℝ) ^ Fintype.card V := by simp [card_cube]

/-- `μ_min ≥ (∏_{e ∈ E} β_e) / k^n` for the normalized Potts measure. -/
theorem potts_mu_ge (hβ : ∀ e ∈ G.edgeFinset, 0 < β e ∧ β e ≤ 1) {x : V → ℕ}
    (hx : x ∈ cube V k) :
    (∏ e ∈ G.edgeFinset, β e) / (k : ℝ) ^ Fintype.card V ≤
      pottsWeight G β k x / ∑ z ∈ cube V k, pottsWeight G β k z := by
  have hpos : 0 < pottsWeight G β k x := pottsWeight_pos (fun e he => (hβ e he).1) hx
  have hZ : 0 < ∑ z ∈ cube V k, pottsWeight G β k z :=
    Finset.sum_pos (fun z hz => pottsWeight_pos (fun e he => (hβ e he).1) hz) ⟨x, hx⟩
  have hP : 0 ≤ ∏ e ∈ G.edgeFinset, β e := Finset.prod_nonneg fun e he => (hβ e he).1.le
  calc (∏ e ∈ G.edgeFinset, β e) / (k : ℝ) ^ Fintype.card V
      ≤ pottsWeight G β k x / (k : ℝ) ^ Fintype.card V := by
        gcongr
        exact prod_le_pottsWeight hβ hx
    _ ≤ pottsWeight G β k x / ∑ z ∈ cube V k, pottsWeight G β k z :=
        div_le_div_of_nonneg_left hpos.le hZ (sum_pottsWeight_le hβ)

/-- **Jerrum's Metropolis chain for the Potts model.** For edge factors
`β_e ∈ (0, 1]` and any heat-bath gap `γ > 0` (random-site normalization):
the Metropolis chain is reversible with nonnegative spectrum, has gap `γ / k`,
satisfies `d_TV(t) ≤ ½ √(k^n / ∏_e β_e - 1) exp(-γ t / k)` from every start, and
`d_TV(t) ≤ ε` once `t ≥ (k/γ) (½ log(k^n / ∏_e β_e) + log(1/(2ε)))`. -/
theorem potts_metropolis_mixing [Nonempty V] (hβ : ∀ e ∈ G.edgeFinset, 0 < β e ∧ β e ≤ 1)
    {γ : ℝ} (hγ : 0 < γ)
    (hgap : HasWGap (cube V k) (pottsWeight G β k) (hbKernel k (pottsWeight G β k)) γ) :
    IsWRevPSD (cube V k) (pottsWeight G β k) (metKernel k (pottsWeight G β k)) ∧
    HasWGap (cube V k) (pottsWeight G β k) (metKernel k (pottsWeight G β k)) (γ / k) ∧
    (∀ x₀ ∈ cube V k, ∀ t : ℕ,
      wTV (cube V k) (pottsWeight G β k)
          (markovPow (cube V k) (metKernel k (pottsWeight G β k)) t x₀) ≤
        (1 / 2 : ℝ) * Real.sqrt ((k : ℝ) ^ Fintype.card V / ∏ e ∈ G.edgeFinset, β e - 1) *
          Real.exp (-(γ / k) * t)) ∧
    ∀ ε : ℝ, 0 < ε → ∀ x₀ ∈ cube V k, ∀ t : ℕ,
      (k / γ) * ((1 / 2 : ℝ) * Real.log ((k : ℝ) ^ Fintype.card V / ∏ e ∈ G.edgeFinset, β e) +
          Real.log (1 / (2 * ε))) ≤ t →
        wTV (cube V k) (pottsWeight G β k)
          (markovPow (cube V k) (metKernel k (pottsWeight G β k)) t x₀) ≤ ε := by
  have hπ : ∀ z ∈ cube V k, 0 < pottsWeight G β k z :=
    fun z hz => pottsWeight_pos (fun e he => (hβ e he).1) hz
  have hP0 : 0 < ∏ e ∈ G.edgeFinset, β e := Finset.prod_pos fun e he => (hβ e he).1
  have hkpos : ∀ x₀ ∈ cube V k, (0 : ℝ) < (k : ℝ) ^ Fintype.card V := fun x₀ hx₀ => by
    have hk : 0 < k := Finset.card_pos.mpr ⟨x₀ (Classical.arbitrary V),
      self_mem_range hx₀ _⟩ |>.trans_eq (card_range k)
    positivity
  refine ⟨met_isWRevPSD hπ, met_gap hπ hgap, fun x₀ hx₀ t => ?_, fun ε hε x₀ hx₀ t ht => ?_⟩
  · have h := wTV_le_of_gap_min hπ (met_isWRevPSD hπ) (met_gap hπ hgap) hx₀
      (div_pos hP0 (hkpos x₀ hx₀)) (potts_mu_ge hβ hx₀) t
    rwa [one_div_div] at h
  · refine met_tv_le_eps hπ hγ hgap hx₀ (div_pos hP0 (hkpos x₀ hx₀)) (potts_mu_ge hβ hx₀) hε ?_
    rwa [one_div_div]

end

end Potts.Jerrum
