import Potts.Hardness.Ports.Phases

/-!
# Layer (ii), §5: the diagonal limit

**Compactness argument on a given sequence (no probability).** PORTS.md §5, paragraph 2
(last part) and 02 line 77.

An `ApproxStage q Δ B F r` is the output of the probabilistic construction at stage `r`:
one intact simple bipartite `Δ`-regular graph with port tuples for every `m ≤ r`
(`Gadgets Δ r`), together with a phase probability vector `p` on the full phase set of `F`
(the intact Gibbs phase probabilities `p_G(s)`), such that
* `p` is `1/(r+1)`-almost invariant under colour permutations (tie mass is small), and
* every port estimate holds with absolute error `1/(r+1)`:
  `|W_{H_m}(τ)/Z_{G} - Σ_s p_s c_s^{-m} ∏_u x_s(τ_{u,L}) y_s(τ_{u,R})| ≤ 1/(r+1)`.

`portEstimate_of_stages`: if stages exist for every `r`, then `PortEstimate q Δ B`. A
subsequence of the `p_r` converges to some `λ` (compactness of the simplex); `λ` is
invariant; its support `S` is nonempty and colour-invariant; the restricted data form a
`PhaseData`. For given `M, ε`, the minimum `t` of the limiting tensors `T_m(τ)` over
`m ≤ M` is positive, and a late stage with absolute error `< (1 - e^{-ε}) t` gives the
multiplicative bounds `e^{∓ε}` (PORTS §5).
-/

open Finset Filter Topology
open scoped Classical

namespace Potts.Hardness.Ports

noncomputable section

/-- The approximate port tensor `Σ_s p_s c_s^{-m} ∏_u x_s(τ_{u,L}) y_s(τ_{u,R})`. -/
def FinitePhases.Tp {q : ℕ} (F : FinitePhases q) (B : ℝ) (p : Fin F.N → ℝ) (m : ℕ)
    (τ : Fin m → Fin q × Fin q) : ℝ :=
  ∑ s, p s * (F.c B s)⁻¹ ^ m * ∏ u, F.x s (τ u).1 * F.y s (τ u).2

/-- Output of the probabilistic construction at stage `r` (see the module docstring). -/
structure ApproxStage (q Δ : ℕ) (B : ℝ) (F : FinitePhases q) (r : ℕ) extends Gadgets Δ r where
  p : Fin F.N → ℝ
  p_nonneg : ∀ s, 0 ≤ p s
  p_sum : ∑ s, p s = 1
  p_act : ∀ π s, |p (F.act π s) - p s| ≤ 1 / ((r : ℝ) + 1)
  port : ∀ m ≤ r, ∀ τ : Fin m → Fin q × Fin q,
    |termW B (cut G (L m) (R m)) (L m) (R m) τ / pottsZ q B G - F.Tp B p m τ| ≤
      1 / ((r : ℝ) + 1)

/-- Restriction of a gadget family to fewer port counts. -/
def restrictGadgets {Δ r M : ℕ} (Γ : Gadgets Δ r) (hM : M ≤ r) : Gadgets Δ M where
  g := Γ.g
  G := Γ.G
  bipartite := Γ.bipartite
  regular := Γ.regular
  L := Γ.L
  R := Γ.R
  adj m hm := Γ.adj m (hm.trans hM)
  mark_injective m hm := Γ.mark_injective m (hm.trans hM)
  far m hm := Γ.far m (hm.trans hM)

variable {q : ℕ} {B : ℝ}

theorem FinitePhases.c_pos (F : FinitePhases q) (hq : 2 ≤ q) (hB : 0 ≤ B) (s : Fin F.N) :
    0 < F.c B s := by
  unfold FinitePhases.c kform
  obtain ⟨a0, a1, hne⟩ : ∃ a0 a1 : Fin q, a0 ≠ a1 :=
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
  have hK : K B a0 a1 = 1 := by unfold K; simp [hne]
  have hnn : ∀ a b, 0 ≤ F.x s a * K B a b * F.y s b := fun a b =>
    mul_nonneg (mul_nonneg (F.x_pos s a).le (K_nonneg hB a b)) (F.y_pos s b).le
  have hterm : 0 < F.x s a0 * K B a0 a1 * F.y s a1 := by
    rw [hK, mul_one]; exact mul_pos (F.x_pos s _) (F.y_pos s _)
  calc (0 : ℝ) < _ := hterm
    _ ≤ ∑ b, F.x s a0 * K B a0 b * F.y s b :=
        Finset.single_le_sum (f := fun b => F.x s a0 * K B a0 b * F.y s b)
          (fun b _ => hnn _ b) (Finset.mem_univ _)
    _ ≤ ∑ a, ∑ b, F.x s a * K B a b * F.y s b :=
        Finset.single_le_sum (f := fun a => ∑ b, F.x s a * K B a b * F.y s b)
          (fun a _ => Finset.sum_nonneg fun b _ => hnn a b) (Finset.mem_univ _)

/-- The limiting tensor is positive when `p` is a probability vector. -/
theorem FinitePhases.Tp_pos (F : FinitePhases q) (hq : 2 ≤ q) (hB : 0 ≤ B)
    {p : Fin F.N → ℝ} (hp0 : ∀ s, 0 ≤ p s) (hp1 : ∑ s, p s = 1) (m : ℕ)
    (τ : Fin m → Fin q × Fin q) : 0 < F.Tp B p m τ := by
  obtain ⟨s₀, hs₀⟩ : ∃ s, 0 < p s := by
    by_contra hcon
    push Not at hcon
    have : ∑ s, p s = 0 := Finset.sum_eq_zero fun s _ => le_antisymm (hcon s) (hp0 s)
    rw [hp1] at this; exact one_ne_zero this
  have hterm : ∀ s, 0 ≤ p s * (F.c B s)⁻¹ ^ m * ∏ u, F.x s (τ u).1 * F.y s (τ u).2 := fun s =>
    mul_nonneg (mul_nonneg (hp0 s) (pow_nonneg (inv_nonneg.2 (F.c_pos hq hB s).le) m))
      (Finset.prod_nonneg fun u _ => mul_nonneg (F.x_pos s _).le (F.y_pos s _).le)
  have hpos : 0 < p s₀ * (F.c B s₀)⁻¹ ^ m * ∏ u, F.x s₀ (τ u).1 * F.y s₀ (τ u).2 :=
    mul_pos (mul_pos hs₀ (pow_pos (inv_pos.2 (F.c_pos hq hB s₀)) m))
      (Finset.prod_pos fun u _ => mul_pos (F.x_pos s₀ _) (F.y_pos s₀ _))
  unfold FinitePhases.Tp
  exact hpos.trans_le (Finset.single_le_sum (f := fun s =>
    p s * (F.c B s)⁻¹ ^ m * ∏ u, F.x s (τ u).1 * F.y s (τ u).2) (fun s _ => hterm s)
    (Finset.mem_univ s₀))

/-- A positive function on finitely many arrays of each size `m ≤ M` has a positive lower
bound. -/
theorem exists_pos_lower {X : Type*} [Fintype X] [Nonempty X]
    (f : (m : ℕ) → (Fin m → X) → ℝ) (hf : ∀ m τ, 0 < f m τ) (M : ℕ) :
    ∃ t > 0, ∀ m ≤ M, ∀ τ, t ≤ f m τ := by
  induction M with
  | zero =>
    refine ⟨Finset.univ.inf' Finset.univ_nonempty (f 0), ?_, ?_⟩
    · obtain ⟨τ, -, hτ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (f 0)
      rw [hτ]; exact hf 0 τ
    · intro m hm τ
      obtain rfl : m = 0 := by omega
      exact Finset.inf'_le _ (Finset.mem_univ τ)
  | succ M ih =>
    obtain ⟨t, ht, htle⟩ := ih
    obtain ⟨τ₀, -, hτ₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (f (M + 1))
    refine ⟨min t (Finset.univ.inf' Finset.univ_nonempty (f (M + 1))),
      lt_min ht (by rw [hτ₀]; exact hf _ τ₀), fun m hm τ => ?_⟩
    rcases Nat.lt_or_ge m (M + 1) with h | h
    · exact (min_le_left _ _).trans (htle m (by omega) τ)
    · obtain rfl : m = M + 1 := by omega
      exact (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ τ))

/-- From absolute errors to the multiplicative bounds `e^{∓ε}`. -/
theorem mul_exp_bounds {w T Tp a δ tmin ε : ℝ} (hε : 0 < ε) (hT : 0 < T) (h1 : |w - Tp| ≤ a)
    (h2 : |Tp - T| < δ / 2) (ha : a < δ / 2) (hδ : δ = (1 - Real.exp (-ε)) * tmin)
    (htmin : tmin ≤ T) : Real.exp (-ε) * T ≤ w ∧ w ≤ Real.exp ε * T := by
  have he1 : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have herr : |w - T| ≤ (1 - Real.exp (-ε)) * T := by
    have h0 := abs_sub_le w Tp T
    have h3 : (1 - Real.exp (-ε)) * tmin ≤ (1 - Real.exp (-ε)) * T :=
      mul_le_mul_of_nonneg_left htmin (by linarith)
    linarith
  have hexp : 2 ≤ Real.exp ε + Real.exp (-ε) := by
    have := Real.add_one_le_exp ε
    have := Real.add_one_le_exp (-ε)
    linarith
  constructor
  · have := (abs_le.1 herr).1
    linarith
  · have := (abs_le.1 herr).2
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Real.exp ε + Real.exp (-ε) - 2) hT.le]

/-- **Diagonal limit** (PORTS §5): stages for every `r` give the port estimate (P2). -/
theorem portEstimate_of_stages {Δ : ℕ} (hq : 2 ≤ q) (hB : 0 ≤ B)
    (F : FinitePhases q) (hstage : ∀ r, Nonempty (ApproxStage q Δ B F r)) :
    PortEstimate q Δ B := by
  have : Nonempty (Fin q × Fin q) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  set Γ : (r : ℕ) → ApproxStage q Δ B F r := fun r => (hstage r).some
  set pk : ℕ → Fin F.N → ℝ := fun r => (Γ r).p
  -- compactness of the simplex
  have hmem : ∀ r, pk r ∈ Metric.closedBall (0 : Fin F.N → ℝ) 1 := by
    intro r
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro s
    rw [Real.norm_eq_abs, abs_of_nonneg ((Γ r).p_nonneg s), ← (Γ r).p_sum]
    exact Finset.single_le_sum (f := (Γ r).p) (fun s _ => (Γ r).p_nonneg s) (Finset.mem_univ s)
  obtain ⟨lam, -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall hmem
  have hcoord : ∀ s, Tendsto (fun k => pk (φ k) s) atTop (𝓝 (lam s)) := fun s =>
    tendsto_pi_nhds.1 hlim s
  have hlam0 : ∀ s, 0 ≤ lam s := fun s =>
    ge_of_tendsto' (hcoord s) fun k => (Γ (φ k)).p_nonneg s
  have hlam1 : ∑ s, lam s = 1 := by
    have h1 : Tendsto (fun k => ∑ s, pk (φ k) s) atTop (𝓝 (∑ s, lam s)) :=
      tendsto_finsetSum _ fun s _ => hcoord s
    have h2 : (fun k => ∑ s, pk (φ k) s) = fun _ => (1 : ℝ) :=
      funext fun k => (Γ (φ k)).p_sum
    rw [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hφ0 : Tendsto (fun k : ℕ => 1 / ((φ k : ℕ) + (1 : ℝ))) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hlamact : ∀ π s, lam (F.act π s) = lam s := by
    intro π s
    have h1 : Tendsto (fun k => pk (φ k) (F.act π s) - pk (φ k) s) atTop
        (𝓝 (lam (F.act π s) - lam s)) := (hcoord _).sub (hcoord _)
    have h3 : Tendsto (fun k => pk (φ k) (F.act π s) - pk (φ k) s) atTop (𝓝 0) :=
      squeeze_zero_norm (fun k => by rw [Real.norm_eq_abs]; exact (Γ (φ k)).p_act π s) hφ0
    have := tendsto_nhds_unique h1 h3
    linarith
  -- the support of the limit law
  set S : Finset (Fin F.N) := Finset.univ.filter fun s => 0 < lam s with hS_def
  have hS_act : ∀ π s, s ∈ S → F.act π s ∈ S := by
    intro π s hs
    simp only [hS_def, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    rwa [hlamact]
  set e : Fin S.card ≃ S := S.equivFin.symm
  have hreidx : ∀ g : Fin F.N → ℝ, (∀ s, g s ≠ 0 → 0 < lam s) →
      ∑ i : Fin S.card, g (e i) = ∑ s, g s := by
    intro g hg
    rw [Equiv.sum_comp e (fun s : S => g s), Finset.sum_coe_sort S g, hS_def]
    exact Finset.sum_filter_of_ne fun s _ hs => hg s hs
  let P : PhaseData q :=
    { n := S.card
      lam := fun i => lam (e i)
      lam_pos := fun i => (Finset.mem_filter.1 (e i).2).2
      lam_sum := by
        rw [hreidx lam fun s hs => lt_of_le_of_ne (hlam0 s) (Ne.symm hs)]; exact hlam1
      x := fun i => F.x (e i)
      y := fun i => F.y (e i)
      x_pos := fun i => F.x_pos _
      y_pos := fun i => F.y_pos _
      x_sum := fun i => F.x_sum _
      y_sum := fun i => F.y_sum _
      x_injective := fun i j hij => e.injective (Subtype.ext (F.x_injective hij))
      x_nonuniform := fun i => F.x_nonuniform _
      act := fun π i => e.symm ⟨F.act π (e i), hS_act π _ (e i).2⟩
      x_act := fun π i a => by simp only [Equiv.apply_symm_apply]; exact F.x_act π _ a
      y_act := fun π i a => by simp only [Equiv.apply_symm_apply]; exact F.y_act π _ a }
  have hPT : ∀ m τ, P.T B m τ = F.Tp B lam m τ := by
    intro m τ
    unfold PhaseData.T PhaseData.Tterm FinitePhases.Tp
    refine hreidx (fun s => lam s * (F.c B s)⁻¹ ^ m * ∏ u, F.x s (τ u).1 * F.y s (τ u).2)
      fun s hs => ?_
    refine lt_of_le_of_ne (hlam0 s) (Ne.symm fun h0 => hs ?_)
    simp only [h0, zero_mul]
  refine ⟨P, fun M ε hε => ?_⟩
  have hTpos : ∀ m τ, 0 < F.Tp B lam m τ := fun m τ => F.Tp_pos hq hB hlam0 hlam1 m τ
  obtain ⟨tmin, htmin, htle⟩ := exists_pos_lower (fun m τ => F.Tp B lam m τ) hTpos M
  have he1 : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  set δ := (1 - Real.exp (-ε)) * tmin with hδ_def
  have hδ : 0 < δ := mul_pos (by linarith) htmin
  have ev1 : ∀ᶠ k in atTop, M ≤ φ k := hφ.tendsto_atTop.eventually_ge_atTop M
  have ev2 : ∀ᶠ k in atTop, 1 / ((φ k : ℕ) + (1 : ℝ)) < δ / 2 :=
    hφ0.eventually (gt_mem_nhds (half_pos hδ))
  have ev3 : ∀ᶠ k in atTop, ∀ i : (Σ m : Fin (M + 1), (Fin m → Fin q × Fin q)),
      |F.Tp B (pk (φ k)) i.1 i.2 - F.Tp B lam i.1 i.2| < δ / 2 := by
    rw [Filter.eventually_all]
    intro i
    have hT : Tendsto (fun k => F.Tp B (pk (φ k)) i.1 i.2) atTop (𝓝 (F.Tp B lam i.1 i.2)) := by
      unfold FinitePhases.Tp
      exact tendsto_finsetSum _ fun s _ => ((hcoord s).mul_const _).mul_const _
    filter_upwards [(Metric.tendsto_nhds.1 hT) (δ / 2) (half_pos hδ)] with k hk
    rwa [Real.dist_eq] at hk
  obtain ⟨k, hk1, hk2, hk3⟩ := (ev1.and (ev2.and ev3)).exists
  refine ⟨{ toGadgets := restrictGadgets (Γ (φ k)).toGadgets hk1, estimate := ?_ }⟩
  intro m hm τ
  dsimp only [restrictGadgets]
  rw [hPT]
  exact mul_exp_bounds hε (hTpos m τ) ((Γ (φ k)).port m (hm.trans hk1) τ)
    (hk3 ⟨⟨m, Nat.lt_succ_of_le hm⟩, τ⟩) hk2 hδ_def (htle m hm τ)

end

end Potts.Hardness.Ports
