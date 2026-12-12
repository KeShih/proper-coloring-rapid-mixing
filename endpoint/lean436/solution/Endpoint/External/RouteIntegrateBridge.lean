import Endpoint.External.DiscoveryTail
import Endpoint.External.JointSupportFinal

/-! # From Section 9 to Section 10: `eq:support` and `explore:tail` for `ν = f² μ`

`Geom G q` fixes the Section 9 data (`JointSupport.Data`: the fine geometry of
Section 8 and the floors) and the remaining exploration parameters of Section 10
(`γ_*`, `ξ`, `Q`, the order of the blocks). For every pair `(a, b)` and exceptional
set `J` it gives the exploration data `Γ.ex a b J : Explorer G q` (on the same fine
geometry, `B_low` of threshold `ζ` of Section 9; `J` is intersected with `S \ B_low`
and a degenerate pair is replaced, so that `ex` is total; for `a ≠ b`,
`J ⊆ S \ B_low` it is the intended explorer, `ex_a`, `ex_b`, `ex_Jexc`).

* `weight_eq`: the support weights of Sections 9 and 10 coincide
  (`JointSupport.weight = islandWeight` with `C = wC`; the class product does not
  depend on how ties of the minimum are broken);
* `support_bridge`: `JointSupport.support_bound` is `Explorer.SupportBound` for
  `ν'_p = nuPrimeExt` with `D₀ = D0 D`, `C = wC`, `C_low = 1/c`, `C_H = 1/min_s a_s`
  (`singleFactor_le`);
* `close_bridge`: `Σ_{x ∈ Ω} |ν(x) - ν'_p(x)| ≤ errBound` (`nuPrime_close`);
* `tail_bridge`: Lemma `explore:tail` for `ν = f² μ`: the marked colourings violating
  `eq:good` have `ν`-mass at most `C₂ 2^{-L} + errBound D f`, for constants `K`
  matching Section 9 (`Matches`) and satisfying `Choice`.
-/

open Finset ColoringFiveQuarters Endpoint.External.Discovery Endpoint.External.JointSupport

noncomputable section

namespace Endpoint.External.RouteIntegrate

universe u

variable {W : Type u} [Fintype W] [DecidableEq W] {G : SimpleGraph W} [DecidableRel G.Adj]
  {q : ℕ}

/-- The geometric data of Sections 8–10. -/
structure Geom (G : SimpleGraph W) [DecidableRel G.Adj] (q : ℕ) where
  D : JointSupport.Data G q
  γstar : ℝ
  ξ : ℝ
  Q : ℝ
  order : List (Fin D.F.N ⊕ W)
  ζpos : 0 < D.ζ
  ζle : D.ζ ≤ 1 / 10
  γpos : 0 < γstar
  γlt : γstar < 1 / 2
  ξpos : 0 < ξ
  ξlt : ξ < 1
  Qge : 1 ≤ Q
  nodup : order.Nodup
  complete : ∀ β, β ∈ order

namespace Geom

variable (Γ : Geom G q)

/-- The exploration data for the pair `(a, b)` and the exceptional set `J`. -/
def ex (a b : ℕ) (J : Finset W) : Explorer G q where
  F := Γ.D.F
  ζ := Γ.D.ζ
  γstar := Γ.γstar
  ξ := Γ.ξ
  Q := Γ.Q
  a := a
  b := if a = b then a + 1 else b
  Jexc := J ∩ (Γ.D.F.S \ Γ.D.F.low Γ.D.ζ)
  order := Γ.order
  ne := by split_ifs with h <;> omega
  ζpos := Γ.ζpos
  ζle := Γ.ζle
  γpos := Γ.γpos
  γlt := Γ.γlt
  ξpos := Γ.ξpos
  ξlt := Γ.ξlt
  Qge := Γ.Qge
  Jsub := inter_subset_right
  nodup := Γ.nodup
  complete := Γ.complete

theorem ex_a (a b : ℕ) (J : Finset W) : (Γ.ex a b J).a = a := rfl

theorem ex_b {a b : ℕ} (hab : a ≠ b) (J : Finset W) : (Γ.ex a b J).b = b := by
  simp [ex, hab]

theorem ex_Jexc {J : Finset W} (hJ : J ⊆ Γ.D.F.S \ Γ.D.F.low Γ.D.ζ) (a b : ℕ) :
    (Γ.ex a b J).Jexc = J := by
  simp [ex, inter_eq_left.mpr hJ]

/-- The constants of `explore:tail` match those of Section 9. -/
def Matches (K : Constants) : Prop :=
  K.D0 = D0 Γ.D ∧ K.Crel = wC ∧ K.Clow = 1 / Γ.D.c ∧ K.CH = 1 / Γ.D.aMin

end Geom

/-- The two support weights coincide. -/
theorem weight_eq (Y : Finset W) (z : Finset W × Finset W) :
    JointSupport.weight G q Y z = islandWeight G q wC Y z := by
  by_cases h : z.1 ⊆ Y ∧ z.2 ⊆ Y
  · rw [weight_inside Y h.1 h.2, islandWeight_eq q wC Y z h]
    congr 1 <;> ext ⟨x, hx⟩ <;> simp
  · have h1 : ¬ Valid G Y z := fun h' => h ⟨h'.1, h'.2.1⟩
    unfold JointSupport.weight islandWeight
    rw [if_neg h1]
    split_ifs with h2
    · exact absurd ⟨h2.1, h2.2.1⟩ h
    · rfl

variable (Γ : Geom G q) {f : (W → ℕ) → ℝ}

/-- `eq:support` (Proposition `support:joint`) in the form used by Section 10. -/
theorem support_bridge (hS : Scale Γ.D) {a b : ℕ} (hab : a ≠ b) (ha : a < q) (hb : b < q)
    (hf : finNormSq (Ω G (unifList q)) f = 1) (J : Finset W) :
    (Γ.ex a b J).SupportBound (nuPrimeExt Γ.D a b f) (D0 Γ.D) wC (1 / Γ.D.c) (1 / Γ.D.aMin) := by
  intro I z Fs c hF hc
  have hb' : (Γ.ex a b J).b = b := Γ.ex_b hab J
  rw [hb'] at hc ⊢
  change ∑ x ∈ Ω G (unifList q) with
        (∀ i ∈ I, ((Γ.D.F.Y i).filter (x · = a), (Γ.D.F.Y i).filter (x · = b)) = z i) ∧
          ∀ s ∈ Fs, x s = c s,
      nuPrimeExt Γ.D a b f x ≤
    (∏ i ∈ I, D0 Γ.D * islandWeight G q wC (Γ.D.F.Y i) (z i)) *
      (∏ s ∈ Fs with s ∈ Γ.D.low, (1 / Γ.D.c) / (Γ.D.F.gamma s * q)) *
        ∏ s ∈ Fs with s ∉ Γ.D.low, (1 / Γ.D.aMin) / q
  have hq : 0 < q := by omega
  have hsb := support_bound Γ.D hS hab ha hb hf I z Fs hF c
  have hL : ∑ x ∈ Ω G (unifList q) with
        (∀ i ∈ I, ((Γ.D.F.Y i).filter (x · = a), (Γ.D.F.Y i).filter (x · = b)) = z i) ∧
          ∀ s ∈ Fs, x s = c s, nuPrimeExt Γ.D a b f x =
      ∑ x ∈ cyl Γ.D a b I z with ∀ s ∈ Fs, x.1 s = c s, nuPrime Γ.D a b f x := by
    unfold cyl
    simp only [Finset.sum_filter]
    rw [← Finset.sum_coe_sort (Ω G (unifList q))]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hx := x.2
    simp only [nuPrimeExt, dif_pos hx, supp]
    rw [ite_and]
    rfl
  have hW : Wt Γ.D I z = ∏ i ∈ I, D0 Γ.D * islandWeight G q wC (Γ.D.F.Y i) (z i) := by
    unfold Wt
    exact Finset.prod_congr rfl fun i _ => by rw [weight_eq]
  have hprod : ∏ s ∈ Fs, singleFactor Γ.D s ≤
      (∏ s ∈ Fs with s ∈ Γ.D.low, (1 / Γ.D.c) / (Γ.D.F.gamma s * q)) *
        ∏ s ∈ Fs with s ∉ Γ.D.low, (1 / Γ.D.aMin) / q := by
    rw [← Finset.prod_ite]
    exact Finset.prod_le_prod₀ (fun s hs => (singleFactor_le Γ.D hq (hF hs)).1)
      (fun s hs => (singleFactor_le Γ.D hq (hF hs)).2)
  have hW0 : 0 ≤ Wt Γ.D I z :=
    Finset.prod_nonneg fun i _ => blockBound_nonneg Γ.D (Sum.inl i) (z i)
  rw [hL, ← hW, mul_assoc]
  exact hsb.trans (mul_le_mul_of_nonneg_left hprod hW0)

/-- `‖ν - ν'_p‖₁ ≤ errBound` on the proper colourings. -/
theorem close_bridge {a b : ℕ} (hf : finNormSq (Ω G (unifList q)) f = 1) :
    ∑ x ∈ Ω G (unifList q), |f x ^ 2 / ((Ω G (unifList q)).card : ℝ) - nuPrimeExt Γ.D a b f x| ≤
      errBound Γ.D f := by
  have hc := nuPrime_close Γ.D (a := a) (b := b) hf
  have h2 : ∑ x ∈ Ω G (unifList q), |f x ^ 2 / ((Ω G (unifList q)).card : ℝ) -
      nuPrimeExt Γ.D a b f x| = tvNorm (fun x => nuPrime Γ.D a b f x - nu G q f x) := by
    unfold tvNorm
    rw [← Finset.sum_coe_sort (Ω G (unifList q))]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [abs_sub_comm]
    simp [nuPrimeExt, nu, x.2]
  rw [h2]
  exact hc

/-- **Lemma `explore:tail` for `ν = f² μ`.** -/
theorem tail_bridge (hS : Scale Γ.D) {a b : ℕ} (hab : a ≠ b) (ha : a < q) (hb : b < q)
    (hf : finNormSq (Ω G (unifList q)) f = 1) (J : Finset W) {K : Constants}
    (hK : Choice (Γ.ex a b J) K) (hKD : Γ.Matches K) {j : W} (hj : j ∈ (Γ.ex a b J).core)
    (L : ℕ) :
    ∑ x ∈ (Γ.ex a b J).marked j with
        (L < (Γ.ex a b J).Wc x j ∨ K.C3 * L < (Γ.ex a b J).Ψ x j ∨
          K.C4 * L < (Γ.ex a b J).leafSum x j K.af),
        f x ^ 2 / ((Ω G (unifList q)).card : ℝ) ≤
      K.C2 Γ.D.F.η / 2 ^ L + errBound Γ.D f := by
  obtain ⟨h1, h2, h3, h4⟩ := hKD
  have hsupp := support_bridge Γ hS hab ha hb hf J
  rw [← h1, ← h2, ← h3, ← h4] at hsupp
  have hν' : ∀ x, 0 ≤ nuPrimeExt Γ.D a b f x := by
    intro x
    unfold nuPrimeExt
    split_ifs with hx
    · exact (nuPrime_sub Γ.D hf).1 _
    · exact le_rfl
  exact Explorer.explore_tail hK hj (fun x => f x ^ 2 / ((Ω G (unifList q)).card : ℝ))
    (nuPrimeExt Γ.D a b f) (errBound Γ.D f) hν' (close_bridge Γ hf) hsupp L

end Endpoint.External.RouteIntegrate
