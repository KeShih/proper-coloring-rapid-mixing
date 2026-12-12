import Endpoint.Pinning

/-!
# From the pair bound to weighted hereditary spectral independence

On a finite uniform space the minimum of two counts is a sum of products
of threshold indicators. This gives the positive kernel in (4) directly.
The duality argument uses only finite conditional expectations.
-/

open Finset ColoringFiveQuarters

namespace Endpoint.Pinning

section Marginals

variable {α C : Type*}

private lemma min_count_psd (A : Finset C) (u : C → ℝ) (n : ℕ) (m : C → ℕ)
    (hm : ∀ a, m a ≤ n) :
    0 ≤ ∑ a ∈ A, ∑ b ∈ A, (min (m a) (m b) : ℕ) * u a * u b := by
  induction n generalizing m with
  | zero =>
    have h : ∀ a, m a = 0 := fun a => Nat.eq_zero_of_le_zero (hm a)
    simp [h]
  | succ n ih =>
    let d := fun a => m a - 1
    let w := fun a => if m a = 0 then 0 else u a
    have h (a b : C) : (min (m a) (m b) : ℕ) * u a * u b =
        (min (d a) (d b) : ℕ) * u a * u b + w a * w b := by
      unfold d w
      cases m a <;> cases m b <;> simp
      ring
    simp_rw [h, sum_add_distrib, ← mul_sum, ← sum_mul]
    exact add_nonneg (ih d fun a => Nat.sub_le_iff_le_add.mpr (hm a))
      (mul_self_nonneg _)

variable [DecidableEq C]

/-- Color mass under the uniform law on a fiber. -/
noncomputable def mass (T : Finset α) (X : α → C) (a : C) : ℝ :=
  ((T.filter fun x => X x = a).card : ℝ) / T.card

lemma min_mass_psd (T : Finset α) (X : α → C) (A : Finset C) (u : C → ℝ) :
    0 ≤ ∑ a ∈ A, ∑ b ∈ A, min (mass T X a) (mass T X b) * u a * u b := by
  let m := fun a => (T.filter fun x => X x = a).card
  have h (a b : C) : min (mass T X a) (mass T X b) * u a * u b =
      ((min (m a) (m b) : ℕ) * u a * u b) / T.card := by
    change min ((m a : ℝ) / T.card) ((m b : ℝ) / T.card) * u a * u b = _
    rw [Nat.cast_min, ← div_mul_eq_mul_div, ← div_mul_eq_mul_div]
    rcases le_total (m a : ℝ) (m b) with hab | hab
    · rw [min_eq_left hab, min_eq_left (div_le_div_of_nonneg_right hab (by positivity))]
    · rw [min_eq_right hab, min_eq_right (div_le_div_of_nonneg_right hab (by positivity))]
  simp_rw [h, ← sum_div]
  exact div_nonneg (min_count_psd A u T.card m fun _ => card_filter_le _ _) (by positivity)

lemma mass_sum (T : Finset α) (X : α → C) (A : Finset C)
    (h : ∀ x ∈ T, X x ∈ A) (g : C → ℝ) :
    ∑ a ∈ A, mass T X a * g a = finE T (fun x => g (X x)) := by
  unfold mass finE
  simp_rw [div_mul_eq_mul_div, ← sum_div]
  rw [← sum_fiberwise_of_maps_to' h g]
  simp

/-- The ordered color-pair energy used in (4). -/
noncomputable def pairCost (T : Finset α) (X : α → C) (A : Finset C) (u : C → ℝ) : ℝ :=
  ∑ a ∈ A, ∑ b ∈ A, min (mass T X a) (mass T X b) * (u a - u b) ^ 2

lemma pairCost_le (T : Finset α) (X : α → C) (A : Finset C)
    (h : ∀ x ∈ T, X x ∈ A) (u : C → ℝ) :
    pairCost T X A u ≤ 2 * A.card * finNormSq T (fun x => u (X x)) := by
  let K := fun a b => min (mass T X a) (mass T X b)
  let w := fun a => mass T X a * (u a * u a)
  have hb (a b : C) : K a b * (u a - u b) ^ 2 + 2 * (K a b * u a * u b)
      ≤ w a + w b := by
    have ha : K a b ≤ mass T X a := min_le_left _ _
    have hb : K a b ≤ mass T X b := min_le_right _ _
    unfold w
    nlinarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg (u a)),
      mul_le_mul_of_nonneg_right hb (sq_nonneg (u b))]
  have hsum := sum_le_sum (s := A) fun a _ => sum_le_sum (s := A) fun b _ => hb a b
  simp_rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at hsum
  have hw : ∑ a ∈ A, w a = finNormSq T (fun x => u (X x)) :=
    mass_sum T X A h (fun a => u a * u a)
  rw [← mul_sum, hw] at hsum
  have hp : 0 ≤ ∑ a ∈ A, ∑ b ∈ A, K a b * u a * u b := min_mass_psd T X A u
  change ∑ a ∈ A, ∑ b ∈ A, K a b * (u a - u b) ^ 2 ≤ _
  linarith

end Marginals

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
  (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)

/-- Delete the colors assigned to pinned neighbors. -/
def residual (s : Finset V) (σ : V → C) (i : V) : Finset C :=
  L i \ ((G.neighborFinset i \ s).image σ)

/-- Residual list size minus residual degree. -/
noncomputable def spare (s : Finset V) (σ : V → C) (i : V) : ℝ :=
  ((residual G L s σ i).card : ℝ) - liveDeg G s i

/-- Inequality (4) on actual pinned spaces, with both orders of each pair. -/
def PairBound : Prop :=
  ∀ (s : Finset V) (σ : V → C), σ ∈ Ω G L → ∀ u : V → C → ℝ,
    finVar (pinned G L s σ) (fun τ => ∑ i ∈ s, u i (τ i)) ≤
      ∑ i ∈ s, pairCost (pinned G L s σ) (fun τ => τ i) (residual G L s σ i) (u i) /
        (2 * spare G L s σ i)

variable {G L}

lemma mem_residual {s : Finset V} {σ τ : V → C} (hτ : τ ∈ pinned G L s σ) (i : V) :
    τ i ∈ residual G L s σ i := by
  obtain ⟨hτΩ, hτfix⟩ := mem_filter.mp hτ
  rw [mem_Ω_iff] at hτΩ
  refine mem_sdiff.mpr ⟨hτΩ.1 i, ?_⟩
  intro h
  obtain ⟨j, hj, he⟩ := mem_image.mp h
  obtain ⟨hji, hjs⟩ := mem_sdiff.mp hj
  exact hτΩ.2 i j ((G.mem_neighborFinset i j).mp hji) ((hτfix j hjs).trans he).symm

lemma two_le_spare (hL : ∀ i, G.degree i + 2 ≤ (L i).card) (s : Finset V)
    (σ : V → C) (i : V) : 2 ≤ spare G L s σ i := by
  have hn : G.neighborFinset i ∩ s = s.filter (G.Adj i) := by
    ext; simp [and_comm]
  have hc := card_sdiff_add_card_inter (G.neighborFinset i) s
  rw [hn, SimpleGraph.card_neighborFinset_eq_degree] at hc
  have hd : liveDeg G s i + 2 ≤ (residual G L s σ i).card := by
    unfold residual liveDeg
    have hi : ((G.neighborFinset i \ s).image σ).card ≤ (G.neighborFinset i \ s).card :=
      card_image_le
    have hb := le_card_sdiff ((G.neighborFinset i \ s).image σ) (L i)
    have := hL i
    omega
  rw [spare, le_sub_iff_add_le, add_comm]
  exact_mod_cast hd

lemma rate_mul_card_le_spare (hL : ∀ i, G.degree i + 2 ≤ (L i).card) (s : Finset V)
    (σ : V → C) (i : V) :
    rate G s i * (residual G L s σ i).card ≤ spare G L s σ i := by
  rw [rate, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have h := mul_le_mul_of_nonneg_right (two_le_spare hL s σ i)
    (Nat.cast_nonneg (liveDeg G s i) : (0 : ℝ) ≤ _)
  unfold spare at *
  linarith

/-- Sharp variance bound for additive functions on a pinned space. -/
theorem additive_of_pairBound (hL : ∀ i, G.degree i + 2 ≤ (L i).card) (h : PairBound G L)
    (s : Finset V) {σ : V → C} (hσ : σ ∈ Ω G L) (u : V → C → ℝ) :
    finVar (pinned G L s σ) (fun τ => ∑ i ∈ s, u i (τ i)) ≤
      ∑ i ∈ s, ((residual G L s σ i).card : ℝ) / spare G L s σ i *
        finVar (pinned G L s σ) (fun τ => u i (τ i)) := by
  refine (h s σ hσ u).trans (sum_le_sum fun i _ => ?_)
  let T := pinned G L s σ
  let X := fun τ : V → C => τ i
  let A := residual G L s σ i
  let c := finE T (fun τ => u i (τ i))
  have he : pairCost T X A (u i) = pairCost T X A (fun a => u i a - c) := by
    unfold pairCost
    simp only [sub_sub_sub_cancel_right]
  have hpos : 0 < spare G L s σ i := lt_of_lt_of_le (by norm_num) (two_le_spare hL s σ i)
  rw [he]
  refine (div_le_div_of_nonneg_right
    (pairCost_le T X A (fun _ hτ => mem_residual hτ i) (fun a => u i a - c))
    (by positivity)).trans ?_
  change 2 * (A.card : ℝ) * finVar T (fun τ => u i (τ i)) / (2 * spare G L s σ i) ≤ _
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hpos]
  dsimp [A, T]
  exact le_of_eq (by ring)

section Duality

variable {α β : Type*} [DecidableEq β]

private lemma inner_given (T : Finset α) (X : α → β) (f : α → ℝ) :
    finInner T (fun x => f x - finE T f) (fun x => given T X f x - finE T f) =
      finVar T (given T X f) := by
  unfold finVar finNormSq finInner
  rw [finE_given, ← finE_given T X (fun x =>
    (f x - finE T f) * (given T X f x - finE T f))]
  refine finE_congr _ fun x hx => ?_
  let S := T.filter (fun y => X y = X x)
  have hS : S.Nonempty := ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩
  have h : ∀ y ∈ S, (f y - finE T f) * (given T X f y - finE T f) =
      (given T X f x - finE T f) * (f y - finE T f) := by
    intro y hy
    unfold given
    rw [(mem_filter.mp hy).2, mul_comm]
  change finE S (fun y => (f y - finE T f) * (given T X f y - finE T f)) = _
  rw [finE_congr _ h, finE_smul, finE_sub, finE_const _ hS]
  rfl

private lemma expect_sum {I : Type*} (T : Finset α) (s : Finset I) (F : I → α → ℝ) :
    finE T (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, finE T (F i) := by
  unfold finE
  rw [sum_comm, sum_div]

private lemma variance_smul (T : Finset α) (r : ℝ) (f : α → ℝ) :
    finVar T (fun x => r * f x) = r ^ 2 * finVar T f := by
  unfold finVar finNormSq finInner
  rw [finE_smul, ← finE_smul T (r ^ 2)]
  exact finE_congr _ fun _ _ => by ring

/-- Finite duality, using an additive test function built from the one-site
conditional expectations. The coefficients can be weakened site by site. -/
theorem dual_of_additive {I : Type*} (T : Finset α) (s : Finset I) (X : I → α → β)
    (r t : I → ℝ) (hr : ∀ i ∈ s, 0 ≤ r i) (hrt : ∀ i ∈ s, t i * r i ≤ 1)
    (h : ∀ u : I → β → ℝ, finVar T (fun x => ∑ i ∈ s, u i (X i x)) ≤
      ∑ i ∈ s, t i * finVar T (fun x => u i (X i x))) (f : α → ℝ) :
    ∑ i ∈ s, r i * finVar T (given T (X i) f) ≤ finVar T f := by
  let P := fun i => given T (X i) f
  let B := ∑ i ∈ s, r i * finVar T (P i)
  let g := fun x => ∑ i ∈ s, r i * P i x
  have hvar : finVar T g ≤ B := by
    refine (h (fun i b => r i * finE (T.filter fun y => X i y = b) f)).trans
      (sum_le_sum fun i hi => ?_)
    change t i * finVar T (fun x => r i * P i x) ≤ r i * finVar T (P i)
    rw [variance_smul, ← mul_assoc, sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (hr i hi) (hrt i hi))
      (finVar_nonneg _ _)
  have hm : finE T g = ∑ i ∈ s, r i * finE T f := by
    rw [expect_sum T s (fun i x => r i * P i x)]
    exact sum_congr rfl fun i _ => by rw [finE_smul]; simp only [P, finE_given]
  have hc : finInner T (fun x => f x - finE T f) (fun x => g x - finE T g) = B := by
    have hfold (x : α) : (f x - finE T f) * (g x - finE T g) =
        ∑ i ∈ s, r i * ((f x - finE T f) * (P i x - finE T f)) := by
      rw [hm, show g x = ∑ i ∈ s, r i * P i x from rfl, ← sum_sub_distrib, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    unfold finInner
    simp_rw [hfold]
    rw [expect_sum T s (fun i x => r i * ((f x - finE T f) * (P i x - finE T f)))]
    refine sum_congr rfl fun i _ => ?_
    rw [finE_smul]
    exact congrArg (r i * ·) (inner_given T (X i) f)
  have hs : B ^ 2 ≤ finVar T f * B := by
    calc
      _ ≤ finVar T f * finVar T g := by rw [← hc]; exact finInner_sq_le _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hvar (finVar_nonneg _ _)
  change B ≤ finVar T f
  nlinarith [finVar_nonneg T f]

end Duality

/-- The sharp diagonal form (2) with residual weights. -/
theorem sharpSI_of_pairBound (hL : ∀ i, G.degree i + 2 ≤ (L i).card) (h : PairBound G L)
    (s : Finset V) {σ : V → C} (hσ : σ ∈ Ω G L) (f : (V → C) → ℝ) :
    ∑ i ∈ s, spare G L s σ i / (residual G L s σ i).card *
      finVar (pinned G L s σ) (given (pinned G L s σ) (fun τ => τ i) f) ≤
      finVar (pinned G L s σ) f := by
  refine dual_of_additive (pinned G L s σ) s (fun i τ => τ i)
    (fun i => spare G L s σ i / (residual G L s σ i).card)
    (fun i => (residual G L s σ i).card / spare G L s σ i) ?_ ?_
    (additive_of_pairBound hL h s hσ) f
  · intro i _
    exact div_nonneg (le_trans (by norm_num) (two_le_spare hL s σ i)) (by positivity)
  · intro i _
    have hp : 0 < spare G L s σ i := lt_of_lt_of_le (by norm_num) (two_le_spare hL s σ i)
    have hc : 0 < ((residual G L s σ i).card : ℝ) := by
      unfold spare at hp
      linarith [Nat.cast_nonneg (α := ℝ) (liveDeg G s i)]
    exact le_of_eq (by field_simp)

/-- The graph-only weights used by the physical single-site induction. -/
theorem hereditarySI_of_pairBound (hL : ∀ i, G.degree i + 2 ≤ (L i).card)
    (h : PairBound G L) : HereditarySI G L := by
  intro s σ hσ f
  refine le_trans (sum_le_sum fun i _ => ?_) (sharpSI_of_pairBound hL h s hσ f)
  have hc : 0 < ((residual G L s σ i).card : ℝ) := by
    have hp := two_le_spare hL s σ i
    unfold spare at hp
    linarith [Nat.cast_nonneg (α := ℝ) (liveDeg G s i)]
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hc).mpr (rate_mul_card_le_spare hL s σ i))
    (finVar_nonneg _ _)

/-- Physical gap with only (4) as the probabilistic input. -/
theorem gap_of_pairBound [Nonempty V] (hL : ∀ i, G.degree i + 2 ≤ (L i).card)
    (h : PairBound G L) {Δ : ℕ} (hΔ : ∀ i, G.degree i ≤ Δ) :
    HasUnitRateGap G L (1 / ((Fintype.card V : ℝ) * 2 ^ Δ)) :=
  gap_of_hereditarySI hL (hereditarySI_of_pairBound hL h) hΔ

end Endpoint.Pinning
