import Endpoint.External.JointSupportUpdate
import Endpoint.SupportReleaseExact

/-! # `support:entrance` and `support:biased` on the original space

`H_i(x, z)` is the number of completions of `Y_i` with exact support `z` at
the exterior of `x` (`Compression.completions`).

* `entrance` is `support:entrance` for the actual exterior: on a broad island
  the true conditional law gives `Z_i = z` probability at most `β⁻² w_i(z)`.
  It is the library estimate `Endpoint.Support.dense_broad_probability` on the
  induced island (`Order.inside`, `Order.lists`), transferred by
  `Order.pinned_eq`, `Compression.completions_card` and `weight_inside`.
* `biased` is `support:biased`: the biased redraw draws `z` with
  `Q_R(z) ≤ (1 + k(z)) 2^{-(k(z)-127)_+} w_i(z) / w_i(R)`; it is stated
  multiplied by `w_i(R)`. The denominator contains `H_i(R) > 0` since
  `R(R) = R` (`retained_idem`), and `eq:retain` (`retain_count`) bounds `H_i(z)`.
-/
set_option maxRecDepth 8192

open Finset ColoringFiveQuarters Endpoint.External.Compression

namespace Endpoint.External.JointSupport

noncomputable section

variable {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W} [DecidableRel G.Adj]
  {q : ℕ}

/-- Sums of an exterior indicator over a fixed exact support count the completions. -/
private theorem sum_supp_agree (Y : Finset W) (a b : ℕ) (x : St G q) (z : Finset W × Finset W)
    (c : ℝ) :
    ∑ y : St G q with supp Y a b y.1 = z, (if ∀ v, v ∉ Y → y.1 v = x.1 v then c else 0) =
      ((completions G (unifList q) Y a b x.1 z.1 z.2).card : ℝ) * c := by
  rw [Finset.sum_filter]
  have h : ∀ y : St G q, (if supp Y a b y.1 = z then
      (if ∀ v, v ∉ Y → y.1 v = x.1 v then c else 0) else 0) =
      (fun w : W → ℕ => if w ∈ completions G (unifList q) Y a b x.1 z.1 z.2 then c else 0) y.1 := by
    intro y
    simp only [completions, supp, mem_filter, y.2, true_and, Prod.ext_iff]
    by_cases h1 : (Y.filter fun v => y.1 v = a) = z.1 <;>
      by_cases h2 : (Y.filter fun v => y.1 v = b) = z.2 <;>
      by_cases h3 : ∀ v, v ∉ Y → y.1 v = x.1 v <;> simp [h1, h2, h3]
  rw [Finset.sum_congr rfl fun y _ => h y]
  rw [Finset.sum_coe_sort (Ω G (unifList q))
    (fun w : W → ℕ => if w ∈ completions G (unifList q) Y a b x.1 z.1 z.2 then c else 0)]
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr
    (show completions G (unifList q) Y a b x.1 z.1 z.2 ⊆ Ω G (unifList q) from
      Finset.filter_subset _ _), Finset.sum_const, nsmul_eq_mul]

/-- The conditional law of the support: `P(Z_i = z | exterior) = H_i(z) / |pinned|`. -/
theorem condLaw_supp (Y : Finset W) (a b : ℕ) (x : St G q) (z : Finset W × Finset W) :
    ∑ y with supp Y a b y.1 = z, condLaw G q Y x y =
      ((completions G (unifList q) Y a b x.1 z.1 z.2).card : ℝ) /
        (Pinning.pinned G (unifList q) Y x.1).card := by
  have h := sum_supp_agree (G := G) (q := q) Y a b x z
    (1 / ((Pinning.pinned G (unifList q) Y x.1).card : ℝ))
  unfold condLaw
  rw [h, mul_one_div]

/-- The induced island at the exterior of `x` satisfies the library breadth hypotheses for
each colour `c < q` permitted on at least `β q` rows. -/
private theorem broad_inside (D : Data G q) (hS : Scale D) (i : Fin D.F.N) (x : St G q) {c : ℕ}
    (hc : c < q) (hx : beta D * q ≤ ((permits G (D.F.Y i) x.1 c).card : ℝ)) :
    Endpoint.Support.Broad (Order.lists G (unifList q) (D.F.Y i) x.1) q c (beta D) D.F.η
      (2 * wC + 2) where
  q_pos := by have := hS.q_large; omega
  beta_pos := beta_pos D
  eta_nonneg := D.F.ηpos.le
  rows := by
    intro u
    have hsub : range q \ Order.lists G (unifList q) (D.F.Y i) x.1 u ⊆
        (G.neighborFinset (u : W) ∩ (D.F.Y i)ᶜ).image x.1 := by
      intro d hd
      rw [mem_sdiff] at hd
      obtain ⟨hd1, hd2⟩ := hd
      simp only [Order.lists, unifList, mem_filter, not_and, not_forall] at hd2
      obtain ⟨j, hj, hadj, hjd⟩ := hd2 hd1
      exact mem_image.mpr ⟨j, mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj,
        mem_compl.mpr hj⟩, by simpa using hjd⟩
    have h1 := (card_le_card hsub).trans card_image_le
    have h2 := D.F.exterior i u u.2
    unfold Fine.degIn at h2
    calc _ ≤ ((G.neighborFinset (u : W) ∩ (D.F.Y i)ᶜ).card : ℝ) := by exact_mod_cast h1
      _ ≤ _ := h2
  size := by
    have h := D.F.size_hi i
    simpa using h
  column := by
    refine hx.trans ?_
    have hsub : permits G (D.F.Y i) x.1 c ⊆
        (Endpoint.Support.allowedRows (Order.lists G (unifList q) (D.F.Y i) x.1) c).map
          (Function.Embedding.subtype _) := by
      intro v hv
      obtain ⟨hvY, hvp⟩ := mem_filter.mp hv
      refine mem_map.mpr ⟨⟨v, hvY⟩, ?_, rfl⟩
      simp only [Endpoint.Support.allowedRows, Order.lists, unifList, mem_filter, mem_univ,
        true_and, mem_range]
      exact ⟨hc, fun j hj hadj => hvp j hj hadj⟩
    have := (card_le_card hsub).trans (card_map _).le
    exact_mod_cast this
  scale := Endpoint.Support.donor_scale hS.eta_entrance hS.beta_q

/-- `support:entrance` at the actual exterior. -/
theorem entrance (D : Data G q) (hS : Scale D) {a b : ℕ} (hab : a ≠ b) (ha : a < q) (hb : b < q)
    (i : Fin D.F.N) (x : St G q) (hx : Broad G q (beta D) (D.F.Y i) a b x.1)
    (z : Finset W × Finset W) :
    ∑ y with supp (D.F.Y i) a b y.1 = z, condLaw G q (D.F.Y i) x y ≤
      (beta D ^ 2)⁻¹ * weight G q (D.F.Y i) z := by
  rw [condLaw_supp]
  have hβ := beta_pos D
  by_cases hz : z.1 ⊆ D.F.Y i ∧ z.2 ⊆ D.F.Y i
  · obtain ⟨h1, h2⟩ := hz
    rw [weight_inside (D.F.Y i) h1 h2, completions_card _ x.2 a b h1 h2]
    have hpin : ((Pinning.pinned G (unifList q) (D.F.Y i) x.1).card) =
        (Ω (Order.inside G (D.F.Y i)) (Order.lists G (unifList q) (D.F.Y i) x.1)).card := by
      rw [Order.pinned_eq G (unifList q) (D.F.Y i) x.1 x.2,
        card_image_of_injective _ (Order.paste_injective (D.F.Y i) x.1)]
    have hΩ : (Ω (Order.inside G (D.F.Y i)) (Order.lists G (unifList q) (D.F.Y i) x.1)).Nonempty := by
      have h := Pinning.pinned_nonempty x.2 (D.F.Y i)
      rw [Order.pinned_eq G (unifList q) (D.F.Y i) x.1 x.2] at h
      exact Finset.image_nonempty.mp h
    rw [hpin]
    have hd := dense_of_block hS.q_large D.F.degree (D.F.dense i) x.1
    have key := Endpoint.Support.dense_broad_probability (C := wC) hd
      (broad_inside D hS i x ha hx.1) (broad_inside D hS i x hb hx.2)
      (by linarith [beta_le D]) hab (by unfold wC; norm_num) hΩ
      ((D.F.Y i).attach.filter fun v => (v : W) ∈ z.1)
      ((D.F.Y i).attach.filter fun v => (v : W) ∈ z.2)
    unfold finE at key
    rw [Finset.sum_boole] at key
    exact key
  · have he : completions G (unifList q) (D.F.Y i) a b x.1 z.1 z.2 = ∅ := by
      refine eq_empty_of_forall_notMem fun y hy => hz ?_
      obtain ⟨_, _, hya, hyb⟩ := mem_filter.mp hy
      exact ⟨hya ▸ filter_subset _ _, hyb ▸ filter_subset _ _⟩
    rw [he, card_empty, Nat.cast_zero, zero_div]
    exact mul_nonneg (by positivity) (weight_nonneg _ _)

/-- The biased redraw of the support:
`Q_R(z) = (1 + k(z)) H_i(z) / Σ_{u : R(u) = R} (1 + k(u)) H_i(u)` for `R(z) = R`. -/
theorem redrawB_supp (D : Data G q) (a b : ℕ) (i : Fin D.F.N) (x : St G q)
    (z : Finset W × Finset W) :
    ∑ y with supp (D.F.Y i) a b y.1 = z, redrawB D a b i x y =
      if retained G (D.F.Y i) z = retained G (D.F.Y i) (supp (D.F.Y i) a b x.1) then
        (1 + (ksize z : ℝ)) * (completions G (unifList q) (D.F.Y i) a b x.1 z.1 z.2).card /
          biasNorm D a b i x.1
      else 0 := by
  by_cases hR : retained G (D.F.Y i) z = retained G (D.F.Y i) (supp (D.F.Y i) a b x.1)
  · rw [if_pos hR]
    have h : ∀ y ∈ (univ : Finset (St G q)).filter (fun y => supp (D.F.Y i) a b y.1 = z),
        redrawB D a b i x y = if ∀ v, v ∉ D.F.Y i → y.1 v = x.1 v then
          (1 + (ksize z : ℝ)) / biasNorm D a b i x.1 else 0 := by
      intro y hy
      have hyz : supp (D.F.Y i) a b y.1 = z := (mem_filter.mp hy).2
      unfold redrawB
      rw [hyz]
      simp only [hR, and_true]
    rw [Finset.sum_congr rfl h, sum_supp_agree (G := G) (q := q) (D.F.Y i) a b x z]
    ring
  · rw [if_neg hR]
    refine Finset.sum_eq_zero fun y hy => ?_
    have hyz : supp (D.F.Y i) a b y.1 = z := (mem_filter.mp hy).2
    unfold redrawB
    rw [hyz, if_neg fun h => hR h.2]

/-- The normaliser contains the completions of the retained support. -/
theorem biasNorm_ge (D : Data G q) (a b : ℕ) (i : Fin D.F.N) (x : St G q) :
    ((completions G (unifList q) (D.F.Y i) a b x.1
        (retained G (D.F.Y i) (supp (D.F.Y i) a b x.1)).1
        (retained G (D.F.Y i) (supp (D.F.Y i) a b x.1)).2).card : ℝ) ≤ biasNorm D a b i x.1 ∧
      0 < biasNorm D a b i x.1 := by
  have hsub : completions G (unifList q) (D.F.Y i) a b x.1
        (retained G (D.F.Y i) (supp (D.F.Y i) a b x.1)).1
        (retained G (D.F.Y i) (supp (D.F.Y i) a b x.1)).2 ⊆
      (Pinning.pinned G (unifList q) (D.F.Y i) x.1).filter (fun y =>
        retained G (D.F.Y i) (supp (D.F.Y i) a b y) =
          retained G (D.F.Y i) (supp (D.F.Y i) a b x.1)) := by
    intro y hy
    obtain ⟨hyΩ, hagree, hya, hyb⟩ := mem_filter.mp hy
    have hs : supp (D.F.Y i) a b y = retained G (D.F.Y i) (supp (D.F.Y i) a b x.1) :=
      Prod.ext hya hyb
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hyΩ, hagree⟩, ?_⟩
    rw [hs]
    exact retained_idem _ _
  have hnn : ∀ y : W → ℕ, (0 : ℝ) ≤ 1 + (ksize (supp (D.F.Y i) a b y) : ℝ) := fun y => by
    positivity
  refine ⟨?_, ?_⟩
  · unfold biasNorm
    calc ((completions G (unifList q) (D.F.Y i) a b x.1
          (retained G (D.F.Y i) (supp (D.F.Y i) a b x.1)).1
          (retained G (D.F.Y i) (supp (D.F.Y i) a b x.1)).2).card : ℝ)
        = ∑ y ∈ completions G (unifList q) (D.F.Y i) a b x.1
          (retained G (D.F.Y i) (supp (D.F.Y i) a b x.1)).1
          (retained G (D.F.Y i) (supp (D.F.Y i) a b x.1)).2, (1 : ℝ) := by
          rw [sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ∑ y ∈ completions G (unifList q) (D.F.Y i) a b x.1
          (retained G (D.F.Y i) (supp (D.F.Y i) a b x.1)).1
          (retained G (D.F.Y i) (supp (D.F.Y i) a b x.1)).2,
            (1 + (ksize (supp (D.F.Y i) a b y) : ℝ)) :=
          sum_le_sum fun y _ => by
            have : (0 : ℝ) ≤ (ksize (supp (D.F.Y i) a b y) : ℝ) := Nat.cast_nonneg _
            linarith
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => hnn y
  · unfold biasNorm
    have hx : x.1 ∈ (Pinning.pinned G (unifList q) (D.F.Y i) x.1).filter (fun y =>
        retained G (D.F.Y i) (supp (D.F.Y i) a b y) =
          retained G (D.F.Y i) (supp (D.F.Y i) a b x.1)) :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨x.2, fun _ _ => rfl⟩, rfl⟩
    calc (0 : ℝ) < 1 + (ksize (supp (D.F.Y i) a b x.1) : ℝ) := by positivity
      _ ≤ _ := single_le_sum (f := fun y => (1 + (ksize (supp (D.F.Y i) a b y) : ℝ)))
          (fun y _ => hnn y) hx

/-- `support:biased`, multiplied by `w_i(R)`. -/
theorem biased (D : Data G q) (hS : Scale D) {a b : ℕ} (hab : a ≠ b) (i : Fin D.F.N)
    (x : St G q) (z : Finset W × Finset W)
    (hz : retained G (D.F.Y i) z = retained G (D.F.Y i) (supp (D.F.Y i) a b x.1)) :
    (∑ y with supp (D.F.Y i) a b y.1 = z, redrawB D a b i x y) *
        weight G q (D.F.Y i) (retained G (D.F.Y i) z) ≤
      (1 + (ksize z : ℝ)) * ((2 : ℝ) ^ (ksize z - 127))⁻¹ * weight G q (D.F.Y i) z := by
  rw [redrawB_supp, if_pos hz]
  obtain ⟨hle, hpos⟩ := biasNorm_ge D a b i x
  rw [← hz] at hle
  have hwR := weight_nonneg (G := G) (q := q) (D.F.Y i) (retained G (D.F.Y i) z)
  have hk : (0 : ℝ) ≤ 1 + (ksize z : ℝ) := by positivity
  by_cases hv : Valid G (D.F.Y i) z
  · have hret := retain_count hS.q_large D.F.degree (D.F.dense i) x.2 hab z
    rw [weight_retained hv]
    set P := (∏ v ∈ z.1 \ (retained G (D.F.Y i) z).1, price G (D.F.Y i) v) *
        ∏ v ∈ z.2 \ (retained G (D.F.Y i) z).2, price G (D.F.Y i) v with hPdef
    set w := weight G q (D.F.Y i) (retained G (D.F.Y i) z) with hwdef
    have hP : 0 ≤ (∏ v ∈ z.1 \ (retained G (D.F.Y i) z).1, price G (D.F.Y i) v) *
        ∏ v ∈ z.2 \ (retained G (D.F.Y i) z).2, price G (D.F.Y i) v :=
      mul_nonneg (prod_nonneg fun v _ => by unfold price wC; positivity)
        (prod_nonneg fun v _ => by unfold price wC; positivity)
    have h2 : (0 : ℝ) < 2 ^ (ksize z - 127) := by positivity
    have hH : ((completions G (unifList q) (D.F.Y i) a b x.1 z.1 z.2).card : ℝ) /
        biasNorm D a b i x.1 ≤ (∏ v ∈ z.1 \ (retained G (D.F.Y i) z).1, price G (D.F.Y i) v) *
          ∏ v ∈ z.2 \ (retained G (D.F.Y i) z).2, price G (D.F.Y i) v := by
      rw [div_le_iff₀ hpos]
      exact hret.trans (mul_le_mul_of_nonneg_left hle hP)
    calc (1 + (ksize z : ℝ)) * ((completions G (unifList q) (D.F.Y i) a b x.1 z.1 z.2).card : ℝ) /
          biasNorm D a b i x.1 * weight G q (D.F.Y i) (retained G (D.F.Y i) z)
        = (1 + (ksize z : ℝ)) * (((completions G (unifList q) (D.F.Y i) a b x.1 z.1 z.2).card : ℝ) /
          biasNorm D a b i x.1) * weight G q (D.F.Y i) (retained G (D.F.Y i) z) := by ring
      _ ≤ (1 + (ksize z : ℝ)) * ((∏ v ∈ z.1 \ (retained G (D.F.Y i) z).1, price G (D.F.Y i) v) *
          ∏ v ∈ z.2 \ (retained G (D.F.Y i) z).2, price G (D.F.Y i) v) *
            weight G q (D.F.Y i) (retained G (D.F.Y i) z) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH hk) hwR
      _ = _ := by
        have ht : ((2 : ℝ) ^ (ksize z - 127))⁻¹ * (2 : ℝ) ^ (ksize z - 127) = 1 :=
          inv_mul_cancel₀ h2.ne'
        linear_combination (-(1 + (ksize z : ℝ)) * P * w) * ht
  · have he : completions G (unifList q) (D.F.Y i) a b x.1 z.1 z.2 = ∅ := by
      refine eq_empty_of_forall_notMem fun y hy => hv ?_
      obtain ⟨hyΩ, _, hya, hyb⟩ := mem_filter.mp hy
      have hp := ((mem_Ω_iff _ _ _).mp hyΩ).2
      unfold Valid
      rw [← hya, ← hyb]
      refine ⟨filter_subset _ _, filter_subset _ _,
        disjoint_filter.mpr fun v _ h1 h2 => hab (h1.symm.trans h2), ?_, ?_⟩
      · intro u hu v hv' huv
        exact hp u v huv ((mem_filter.mp hu).2.trans (mem_filter.mp hv').2.symm)
      · intro u hu v hv' huv
        exact hp u v huv ((mem_filter.mp hu).2.trans (mem_filter.mp hv').2.symm)
    rw [he, card_empty, Nat.cast_zero, mul_zero, zero_div, zero_mul]
    exact mul_nonneg (mul_nonneg hk (by positivity)) (weight_nonneg _ _)

end

end Endpoint.External.JointSupport
