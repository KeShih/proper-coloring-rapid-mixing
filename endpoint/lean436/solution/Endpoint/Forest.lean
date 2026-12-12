import ColoringFiveQuarters.Defs

/-! # Finite current comparison for the weighted forest generator

The rows of `ψ` are individual normalized Walsh modes in counting measure.
The argument allows linear dependencies among rows, including dependencies
between different colour pairs. It works directly at zero mass.
-/

namespace Endpoint.Forest

open Finset

noncomputable section

section Currents

variable {K S : Type*} [Fintype K] [Fintype S]

/-- Sum of the currents in state coordinates. -/
def total (ψ : K → S → ℝ) (x : K → ℝ) (i : S) : ℝ := ∑ k, ψ k i * x k

/-- Walsh coefficient of a potential, including the counting normalization. -/
def coeff (ψ : K → S → ℝ) (f : S → ℝ) (k : K) : ℝ := ∑ i, ψ k i * f i

/-- Either a quadratic cost (mass weights) or a penalty (spare weights). -/
def cost (a x : K → ℝ) : ℝ := ∑ k, a k * (x k) ^ 2

theorem pairing (ψ : K → S → ℝ) (f : S → ℝ) (x : K → ℝ) :
    ∑ k, coeff ψ f k * x k = ∑ i, total ψ x i * f i := by
  simp only [coeff, total, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => mul_right_comm _ _ _

private theorem coordinates (L : (K → ℝ) →ₗ[ℝ] ℝ) :
    ∃ p : K → ℝ, ∀ y : K → ℝ, L y = ∑ k, p k * y k := by
  classical
  refine ⟨fun k => L (Pi.single k 1), fun y => ?_⟩
  calc
    L y = L (∑ k, Pi.single k (y k)) := by rw [univ_sum_single]
    _ = _ := by
      rw [map_sum]
      refine sum_congr rfl fun k _ => ?_
      have h : (Pi.single k (y k) : K → ℝ) = y k • Pi.single k 1 := by
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      rw [h, map_smul, smul_eq_mul, mul_comm]

private def equations (ψ : K → S → ℝ) (b : K → ℝ) :
    ((K → ℝ) × (S → ℝ)) →ₗ[ℝ] ((K → ℝ) × (S → ℝ)) where
  toFun u := (fun k => b k * u.1 k - coeff ψ u.2 k, total ψ u.1)
  map_add' u v := by
    ext i <;> simp [total, coeff, mul_add, sum_add_distrib]
    ring
  map_smul' c u := by
    ext i <;> simp [total, coeff, mul_left_comm (c : ℝ), mul_sum, mul_sub]

/-- Existence at the boundary. Any functional annihilating the equations
annihilates the target. Testing the functional on its own coordinates forces
its current coordinates to vanish wherever the mass is positive. -/
theorem exists_boundary (ψ : K → S → ℝ) (b x : K → ℝ) (hb : ∀ k, 0 ≤ b k) :
    ∃ (y : K → ℝ) (f : S → ℝ), total ψ y = total ψ x ∧
      ∀ k, b k * y k = coeff ψ f k := by
  let M := equations ψ b
  let u : (K → ℝ) × (S → ℝ) := (0, total ψ x)
  suffices h : u ∈ M.range by
    obtain ⟨⟨y, f⟩, he⟩ := h
    refine ⟨y, f, congrArg Prod.snd he, fun k => sub_eq_zero.mp ?_⟩
    exact congrFun (congrArg Prod.fst he) k
  by_contra h
  have hq : M.range.mkQ u ≠ 0 := (Submodule.Quotient.mk_eq_zero M.range).not.mpr h
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_ne_zero ℝ hq
  let L := ℓ.comp M.range.mkQ
  obtain ⟨p, hp⟩ := coordinates (L.comp (LinearMap.inl ℝ (K → ℝ) (S → ℝ)))
  obtain ⟨q, hq'⟩ := coordinates (L.comp (LinearMap.inr ℝ (K → ℝ) (S → ℝ)))
  have repr (y : K → ℝ) (f : S → ℝ) :
      L (y, f) = (∑ k, p k * y k) + ∑ i, q i * f i := by
    rw [← hp, ← hq']
    simp only [LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply]
    simp [← map_add, Prod.mk_add_mk]
  have vanish (y : K → ℝ) (f : S → ℝ) :
      (∑ k, p k * (b k * y k - coeff ψ f k)) + (∑ i, q i * total ψ y i) = 0 := by
    rw [← repr]
    change ℓ (M.range.mkQ (M (y, f))) = 0
    rw [show M.range.mkQ (M (y, f)) = 0 from
      (Submodule.Quotient.mk_eq_zero M.range).mpr ⟨_, rfl⟩, map_zero]
  have cross : ∑ i, q i * total ψ p i = 0 := by
    have h0 := vanish 0 q
    simp only [Pi.zero_apply, mul_zero, zero_sub, mul_neg, sum_neg_distrib, total,
      sum_const_zero, add_zero, neg_eq_zero] at h0
    simpa only [mul_comm (q _), ← pairing, mul_comm (p _)] using h0
  have hp0 : ∑ k, b k * (p k) ^ 2 = 0 := by
    have h0 := vanish p 0
    rw [cross, add_zero] at h0
    simpa [coeff, sq, mul_left_comm (p _)] using h0
  have hp1 := (sum_eq_zero_iff_of_nonneg
    (fun k _ => mul_nonneg (hb k) (sq_nonneg (p k)))).mp hp0
  have hp2 : ∑ k, p k * (b k * x k - coeff ψ 0 k) = 0 := by
    refine sum_eq_zero fun k hk => ?_
    rcases mul_eq_zero.mp (hp1 k hk) with h' | h'
    · simp [h', coeff]
    · rw [sq_eq_zero_iff.mp h', zero_mul]
  apply hℓ
  change L (0, total ψ x) = 0
  rw [repr]
  simpa [hp2] using vanish x 0

/-- The potential equations imply minimality even for semidefinite costs. -/
theorem minimal_cost {ψ : K → S → ℝ} {a x y : K → ℝ} {f : S → ℝ}
    (ha : ∀ k, 0 ≤ a k) (hx : ∀ k, a k * x k = coeff ψ f k)
    (he : total ψ y = total ψ x) : cost a x ≤ cost a y := by
  have h : ∑ k, coeff ψ f k * y k = ∑ k, coeff ψ f k * x k := by
    rw [pairing, pairing, he]
  suffices h' : cost a x + 2 * (∑ k, coeff ψ f k * y k) ≤
      cost a y + 2 * (∑ k, coeff ψ f k * x k) by
    rw [h] at h'
    exact le_of_add_le_add_right h'
  unfold cost
  rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  rw [← hx]
  linarith only [mul_nonneg (ha k) (sq_nonneg (x k - y k))]

/-- At each mode compare the costs of the two winning components along the
ray. The spares `c` and `d` can have either sign. -/
theorem current_comparison {ψ : K → S → ℝ} {a b c d x y : K → ℝ}
    {f f₀ : S → ℝ} {t : ℝ}
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k)
    (hc : ∀ k, b k ≤ a k - t * c k) (hd : ∀ k, a k ≤ b k + t * d k)
    (hx : ∀ k, a k * x k = coeff ψ f k) (hy : ∀ k, b k * y k = coeff ψ f₀ k)
    (he : total ψ y = total ψ x) :
    t * cost c x ≤ cost a x - cost b y ∧ cost a x - cost b y ≤ t * cost d y := by
  have h₁ := minimal_cost ha hx he
  have h₂ := minimal_cost hb hy he.symm
  constructor
  · refine le_trans ?_ (sub_le_sub_left h₂ (cost a x))
    unfold cost
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_le_sum fun k _ => by
      linarith only [mul_le_mul_of_nonneg_right (hc k) (sq_nonneg (x k))]
  · refine le_trans (sub_le_sub h₁ (le_refl (cost b y))) ?_
    unfold cost
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_le_sum fun k _ => by
      linarith only [mul_le_mul_of_nonneg_right (hd k) (sq_nonneg (y k))]

/-- Rows for the fast modes only. -/
def fast (ψ : K → S → ℝ) (b : K → ℝ) (k : K) : S → ℝ :=
  if b k = 0 then ψ k else 0

/-- A second, unit-cost minimization determines the fast currents by a
potential as well. This preserves the total and the slow currents. -/
theorem exists_canonical (ψ : K → S → ℝ) (b x : K → ℝ) (hb : ∀ k, 0 ≤ b k) :
    ∃ (y : K → ℝ) (f h : S → ℝ), total ψ y = total ψ x ∧
      (∀ k, b k * y k = coeff ψ f k) ∧ (∀ k, b k = 0 → y k = coeff ψ h k) := by
  obtain ⟨u, f, hu, hf⟩ := exists_boundary ψ b x hb
  obtain ⟨z, h, hz, hh⟩ := exists_boundary (fast ψ b) (fun _ => 1) u (fun _ => zero_le_one)
  let y := fun k => if b k = 0 then z k else u k
  refine ⟨y, f, h, ?_, ?_, ?_⟩
  · rw [← hu]
    funext i
    have e : total ψ y i - total ψ u i =
        total (fast ψ b) z i - total (fast ψ b) u i := by
      simp only [total, ← sum_sub_distrib]
      exact sum_congr rfl fun k _ => by by_cases hk : b k = 0 <;> simp [fast, y, hk]
    exact sub_eq_zero.mp (by rw [e, hz, sub_self])
  · intro k
    rw [← hf k]
    by_cases hk : b k = 0 <;> simp [y, hk]
  · intro k hk
    simpa [y, fast, coeff, hk] using hh k

/-- A minimum-mass marked component in every mode. -/
def Wins {C : Type*} (T : K → Finset C) (W : C → ℝ) (c : K → C) : Prop :=
  ∀ k, c k ∈ T k ∧ ∀ i ∈ T k, W (c k) ≤ W i

/-- Finite replacement for the differentiation and limiting argument.
All intermediate changes of winners are immaterial, even in the presence
of ties. The last inequality compares the two penalties. -/
theorem boundary_comparison {C : Type*} (ψ : K → S → ℝ) (f : S → ℝ)
    {T : K → Finset C} {W σ : C → ℝ} {c d : K → C} {t : ℝ}
    (ht : 0 < t) (hW : ∀ k, ∀ i ∈ T k, 0 < W i)
    (hB : ∀ k, ∀ i ∈ T k, 0 ≤ W i - t * σ i)
    (hc : Wins T W c) (hd : Wins T (fun i => W i - t * σ i) d) :
    let a := fun k => W (c k)
    let b := fun k => W (d k) - t * σ (d k)
    let x := fun k => coeff ψ f k / a k
    ∃ (y : K → ℝ) (f₀ h : S → ℝ), total ψ y = total ψ x ∧
      (∀ k, b k * y k = coeff ψ f₀ k) ∧
      (∀ k, b k = 0 → y k = coeff ψ h k) ∧
      cost (σ ∘ c) x ≤ cost (σ ∘ d) y := by
  intro a b x
  have ha (k) : 0 < a k := hW k _ (hc k).1
  have hb (k) : 0 ≤ b k := hB k _ (hd k).1
  have h₁ (k) : b k ≤ a k - t * (σ ∘ c) k := (hd k).2 _ (hc k).1
  have h₂ (k) : a k ≤ b k + t * (σ ∘ d) k := by
    simpa only [b, Function.comp_apply, sub_add_cancel] using (hc k).2 _ (hd k).1
  have hx (k) : a k * x k = coeff ψ f k := by
    exact mul_div_cancel₀ _ (ha k).ne'
  obtain ⟨y, f₀, h, he, hy, hh⟩ := exists_canonical ψ b x hb
  obtain ⟨lo, hi⟩ := current_comparison (fun k => (ha k).le) hb h₁ h₂ hx hy he
  exact ⟨y, f₀, h, he, hy, hh, le_of_mul_le_mul_left (lo.trans hi) ht⟩

end Currents

section TwoBits

/-- The available squared current of a component of mass `s`, coefficient
`u`, and competing rate `ρ`. The convention at a tie favours the competitor. -/
def win (s ρ u : ℝ) : ℝ := if ρ < s⁻¹ then (s⁻¹ * u) ^ 2 else 0

/-- The entire cost of pinning one marked orientation can be charged to
the winning current of that bit. -/
theorem pinning {s ρ : ℝ} (hρ : 0 ≤ ρ) (u : ℝ) :
    (max ρ s⁻¹ * u - ρ * u) ^ 2 ≤ win s ρ u := by
  unfold win
  split_ifs with h
  · rw [max_eq_right h.le, ← sub_mul, mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (sub_nonneg.mpr h.le) (sub_le_self _ hρ) _) (sq_nonneg _)
  · simp [max_eq_left (not_lt.mp h)]

private theorem convex_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1)
    (x y : ℝ) : (a * x + b * y) ^ 2 ≤ x ^ 2 + y ^ 2 := by
  calc
    _ ≤ (a + b) * (a * x ^ 2 + b * y ^ 2) := by
      linarith only [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]
    _ ≤ 1 * (a * x ^ 2 + b * y ^ 2) := by gcongr
    _ ≤ _ := by
      rw [one_mul]
      exact add_le_add (mul_le_of_le_one_left (sq_nonneg _) (by linarith))
        (mul_le_of_le_one_left (sq_nonneg _) (by linarith))

private theorem joined_sq {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (b c : ℝ) :
    (s⁻¹ * b + t⁻¹ * c - (s + t)⁻¹ * (b + c)) ^ 2 + ((s + t)⁻¹ * (b + c)) ^ 2 ≤
      (s⁻¹ * b) ^ 2 + (t⁻¹ * c) ^ 2 := by
  have e :
      (s⁻¹ * b) ^ 2 + (t⁻¹ * c) ^ 2 -
        ((s⁻¹ * b + t⁻¹ * c - (s + t)⁻¹ * (b + c)) ^ 2 + ((s + t)⁻¹ * (b + c)) ^ 2) =
      2 * s * t * ((s⁻¹ * b - t⁻¹ * c) / (s + t)) ^ 2 := by
    field_simp
    ring
  exact sub_nonneg.mp (e.symm ▸ (by positivity : 0 ≤
    2 * s * t * ((s⁻¹ * b - t⁻¹ * c) / (s + t)) ^ 2))

private theorem signed_sq {s t ρ : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (hρ : 0 ≤ ρ) (b c : ℝ) :
    (max ρ s⁻¹ * b + max ρ t⁻¹ * c - max ρ (s + t)⁻¹ * (b + c)) ^ 2 +
      win (s + t) ρ (b + c) ≤ win s ρ b + win t ρ c := by
  have ht := hs.trans_le hst
  have hst' : t⁻¹ ≤ s⁻¹ := inv_anti₀ hs hst
  have hj : (s + t)⁻¹ ≤ t⁻¹ := inv_anti₀ ht (by linarith)
  by_cases h : t⁻¹ ≤ ρ
  · rw [max_eq_left h, max_eq_left (hj.trans h), mul_add ρ, add_sub_add_right_eq_sub]
    simpa [win, not_lt.mpr h, not_lt.mpr (hj.trans h)] using pinning (s := s) hρ b
  have h₁ := lt_of_not_ge h
  have h₂ := h₁.trans_le hst'
  rw [max_eq_right h₁.le, max_eq_right h₂.le]
  by_cases h₃ : ρ < (s + t)⁻¹
  · rw [max_eq_right h₃.le]
    simpa [win, h₁, h₂, h₃] using joined_sq hs ht b c
  rw [max_eq_left (not_lt.mp h₃)]
  simp only [win, if_pos h₁, if_pos h₂, if_neg h₃, add_zero]
  have p : 0 ≤ 1 - ρ * s := sub_nonneg.mpr ((le_div_iff₀ hs).mp (by simpa using h₂.le))
  have q : 0 ≤ 1 - ρ * t := sub_nonneg.mpr ((le_div_iff₀ ht).mp (by simpa using h₁.le))
  have r : 1 - ρ * s + (1 - ρ * t) ≤ 1 := by
    linarith only [(inv_le_iff_one_le_mul₀ (by positivity : 0 < s + t)).mp (not_lt.mp h₃)]
  have he : s⁻¹ * b + t⁻¹ * c - ρ * (b + c) =
      (1 - ρ * s) * (s⁻¹ * b) + (1 - ρ * t) * (t⁻¹ * c) := by field_simp; ring
  rw [he]
  exact convex_sq p q r _ _

/-- Inequality (12) for one Walsh subset on the other bits. `ρ` is its
rate, including zero for the empty subset. The first two terms on the left
are the squared even and odd differences on the equal half. The third is
the winning current of the contracted component. -/
theorem two_bit {s t ρ : ℝ} (hs : 0 < s) (hst : s ≤ t) (hρ : 0 ≤ ρ) (b c d : ℝ) :
    (max ρ s⁻¹ * d - ρ * d) ^ 2 +
      (max ρ s⁻¹ * b + max ρ t⁻¹ * c - max ρ (s + t)⁻¹ * (b + c)) ^ 2 +
      win (s + t) ρ (b + c) ≤ win s ρ d + win s ρ b + win t ρ c := by
  rw [add_assoc, add_assoc (win s ρ d)]
  exact add_le_add (pinning hρ d) (signed_sq hs hst hρ b c)


end TwoBits


section Fibers

variable {S : Type*}

/-- Centering of the complete-graph current on an extension fiber. -/
theorem fast_centered {F : Finset S} {h z : S → ℝ}
    (hz : ∀ i ∈ F, z i = (F.card * h i - ∑ j ∈ F, h j) / 2) :
    ∑ i ∈ F, z i = 0 := by
  rw [sum_congr rfl hz, ← sum_div, sum_sub_distrib, ← mul_sum]
  simp

/-- Energy of a complete-graph current, with counting measure. -/
theorem fast_energy {F : Finset S} {h z : S → ℝ}
    (hz : ∀ i ∈ F, z i = (F.card * h i - ∑ j ∈ F, h j) / 2) :
    ∑ i ∈ F, z i * h i = 2 / (F.card : ℝ) * ∑ i ∈ F, (z i) ^ 2 := by
  rcases F.eq_empty_or_nonempty with he | hn
  · simp [he]
  have hp : (0 : ℝ) < F.card := by exact_mod_cast card_pos.mpr hn
  have he : (F.card : ℝ) * (∑ i ∈ F, z i * h i) -
      (∑ i ∈ F, z i) * (∑ j ∈ F, h j) = 2 * ∑ i ∈ F, (z i) ^ 2 := by
    rw [mul_sum, sum_mul, ← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun i hi => by rw [hz i hi]; ring
  rw [fast_centered hz, zero_mul, sub_zero] at he
  rw [div_mul_eq_mul_div, eq_div_iff hp.ne', mul_comm]
  exact he

/-- Bracket in (7) on fibers with a constant slow current. -/
theorem constant_fiber {F : Finset S} {z : S → ℝ} (hz : ∑ i ∈ F, z i = 0)
    (g : ℝ) {σ : ℝ} (hσ : σ ≤ F.card) :
    2 * (∑ _i ∈ F, g ^ 2) ≤
      2 * (∑ i ∈ F, (g + z i) ^ 2) - 2 * σ / F.card * ∑ i ∈ F, (z i) ^ 2 := by
  rcases F.eq_empty_or_nonempty with he | hn
  · simp [he]
  have hp : (0 : ℝ) < F.card := by exact_mod_cast card_pos.mpr hn
  have h : 2 * σ / F.card ≤ 2 := (div_le_iff₀ hp).mpr (by linarith)
  have e : ∑ i ∈ F, (g + z i) ^ 2 = (∑ _i ∈ F, g ^ 2) + ∑ i ∈ F, (z i) ^ 2 := by
    simp only [add_sq, sum_add_distrib, ← mul_sum, hz, mul_zero, add_zero]
  rw [e]
  linarith only [mul_le_mul_of_nonneg_right h
    (sum_nonneg (s := F) (fun i _ => sq_nonneg (z i)))]

/-- Equations (7)–(8) for two extensions and spare one, including the
loss paid by the pinning or contraction estimates. -/
theorem double_fiber (g d₁ d₂ z : ℝ) :
    2 * g ^ 2 + 2 * (g + d₁ + d₂) ^ 2 - 2 * (d₁ ^ 2 + d₂ ^ 2) ≤
      2 * ((g + d₁ + z) ^ 2 + (g + d₂ - z) ^ 2) - (z ^ 2 + (-z) ^ 2) := by
  linarith only [sq_nonneg (z + d₁ - d₂)]

end Fibers


section Splitting

variable {K S I : Type*} [Fintype K] [Fintype S] [DecidableEq I]

def fiber (π : S → I) (j : I) : Finset S := univ.filter fun i => π i = j

/-- The combinatorial input for the fast modes. On each extension fiber
the sum of their projections is the complete graph Laplacian divided by two. -/
def SingletonFrame (ψ : K → S → ℝ) (b : K → ℝ) (π : S → I) : Prop :=
  ∀ (h : S → ℝ) (j : I), ∀ i ∈ fiber π j,
    total (fast ψ b) (coeff (fast ψ b) h) i =
      ((fiber π j).card * h i - ∑ r ∈ fiber π j, h r) / 2

/-- The boundary potential descends to the deletion problem. -/
theorem descends {ψ : K → S → ℝ} {b y : K → ℝ} {π : S → I} {f : S → ℝ}
    (hf : ∀ k, b k * y k = coeff ψ f k) (hF : SingletonFrame ψ b π) :
    ∃ f' : I → ℝ, ∀ i, f i = f' (π i) := by
  have hz : coeff (fast ψ b) f = 0 := by
    funext k
    by_cases hk : b k = 0
    · simpa [fast, coeff, hk] using (hf k).symm
    · simp [fast, coeff, hk]
  refine ⟨fun j => (∑ r ∈ fiber π j, f r) / (fiber π j).card, fun i => ?_⟩
  have hi : i ∈ fiber π (π i) := by simp [fiber]
  have h := hF f _ i hi
  rw [hz, show total (fast ψ b) 0 i = 0 by simp [total]] at h
  have hp : (0 : ℝ) < (fiber π (π i)).card := by
    exact_mod_cast card_pos.mpr ⟨_, hi⟩
  rw [eq_div_iff hp.ne']
  linarith only [h]

/-- Summed version of (6). Fast rows need not be supported on a single
fiber. The unit-cost minimizer yields precisely the required energy. -/
theorem fast_penalty [Fintype I] {ψ : K → S → ℝ} {b y : K → ℝ} {π : S → I}
    {h : S → ℝ} (hy : ∀ k, b k = 0 → y k = coeff ψ h k)
    (hF : SingletonFrame ψ b π) (σ : ℝ) :
    let z := total (fast ψ b) y
    (∀ j, ∑ i ∈ fiber π j, z i = 0) ∧
    (∑ k with b k = 0, σ * (y k) ^ 2) =
      ∑ j, 2 * σ / (fiber π j).card * ∑ i ∈ fiber π j, (z i) ^ 2 := by
  intro z
  have he : total (fast ψ b) (coeff (fast ψ b) h) = z := by
    funext i
    refine sum_congr rfl fun k _ => ?_
    by_cases hk : b k = 0
    · simp [coeff, fast, hk, hy k hk]
    · simp [fast, hk]
  have hz := hF h
  rw [he] at hz
  refine ⟨fun j => fast_centered (hz j), ?_⟩
  calc
    _ = σ * ∑ k, coeff (fast ψ b) h k * y k := by
      rw [sum_filter, mul_sum]
      refine sum_congr rfl fun k _ => ?_
      by_cases hk : b k = 0
      · simp [fast, coeff, hk, hy k hk, sq]
      · simp [fast, coeff, hk]
    _ = σ * ∑ i, z i * h i := by rw [pairing]
    _ = _ := by
      rw [← sum_fiberwise univ π (fun i => z i * h i), mul_sum]
      refine sum_congr rfl fun j _ => ?_
      change σ * (∑ i ∈ fiber π j, z i * h i) = _
      rw [fast_energy (hz j)]
      ring

/-- The slow currents only. Division by zero in Lean gives zero on fast rows. -/
def slow (ψ : K → S → ℝ) (b : K → ℝ) (f : S → ℝ) (k : K) : ℝ :=
  coeff ψ f k / b k

theorem split_total {ψ : K → S → ℝ} {b y : K → ℝ} {f : S → ℝ}
    (hf : ∀ k, b k * y k = coeff ψ f k) (i : S) :
    total ψ (slow ψ b f) i + total (fast ψ b) y i = total ψ y i := by
  unfold total
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  by_cases hk : b k = 0 <;> simp [fast, slow, ← hf, hk]

theorem split_cost {ψ : K → S → ℝ} {b d y : K → ℝ} {f : S → ℝ} {σ : ℝ}
    (hf : ∀ k, b k * y k = coeff ψ f k) (hd : ∀ k, b k = 0 → d k = σ) :
    cost d y = cost d (slow ψ b f) + ∑ k with b k = 0, σ * (y k) ^ 2 := by
  unfold cost
  rw [sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  by_cases hk : b k = 0
  · simp [slow, hk, hd k hk]
  · simp [slow, ← hf, hk]

/-- Equation (7), stated just for potentials on the deletion space and
arbitrary centered fast currents. -/
def Bracket [Fintype I] (ψ : K → S → ℝ) (b d : K → ℝ) (π : S → I) (σ : ℝ) : Prop :=
  ∀ (u : I → ℝ) (z : S → ℝ), (∀ j, ∑ i ∈ fiber π j, z i = 0) →
    let v := slow ψ b (u ∘ π)
    cost d v ≤ 2 * (∑ i, (total ψ v i + z i) ^ 2) -
      ∑ j, 2 * σ / (fiber π j).card * ∑ i ∈ fiber π j, (z i) ^ 2

/-- Reduction of (2) to (7). The singleton frame and the common spare of
all fast modes are the local inputs from the orientation cubes. -/
theorem curvature_of_bracket [Fintype I] {C : Type*} (ψ : K → S → ℝ) (f : S → ℝ)
    {T : K → Finset C} {W σ : C → ℝ} {c d : K → C} {t τ : ℝ} {π : S → I}
    (ht : 0 < t) (hW : ∀ k, ∀ i ∈ T k, 0 < W i)
    (hB : ∀ k, ∀ i ∈ T k, 0 ≤ W i - t * σ i)
    (hc : Wins T W c) (hd : Wins T (fun i => W i - t * σ i) d) :
    let b := fun k => W (d k) - t * σ (d k)
    let x := fun k => coeff ψ f k / W (c k)
    (∀ k, b k = 0 → σ (d k) = τ) →
    SingletonFrame ψ b π → Bracket ψ b (σ ∘ d) π τ →
      cost (σ ∘ c) x ≤ 2 * ∑ i, (total ψ x i) ^ 2 := by
  intro b x hτ hF hbr
  obtain ⟨y, f₀, h, he, hy, hh, hle⟩ := boundary_comparison ψ f ht hW hB hc hd
  change ∀ k, b k * y k = coeff ψ f₀ k at hy
  change ∀ k, b k = 0 → y k = coeff ψ h k at hh
  obtain ⟨u, hu⟩ := descends hy hF
  obtain ⟨hz, hp⟩ := fast_penalty hh hF τ
  have h₀ : f₀ = u ∘ π := funext hu
  have h₁ := hbr u _ hz
  dsimp only at h₁
  rw [← h₀, ← hp] at h₁
  simp_rw [split_total hy, he] at h₁
  apply hle.trans
  rw [split_cost hy (d := σ ∘ d) hτ]
  exact le_sub_iff_add_le.mp h₁

end Splitting

end

end Endpoint.Forest
