import Potts.Mixing.Defs

/-! # Unnormalized conditional variances

For a nonnegative weight `π` on a finite set of states `Ω`, `cvar Ω π f U`
is the unnormalized expected conditional variance of `f` given the labels
on `U`: `Σ_x π x (f x - E[f | X_U](x))²`. With `U = ∅` it is the
unnormalized variance `(Σ π) · Var_π f`.

The basic facts are the tower property (`sum_mul_condE`), the minimizing
property of the conditional mean (`cvar_le_of_uconst`), the law of total
variance (`cvar_empty_eq`) and superadditivity in the weight
(`sum_cvar_le`). All of them are finite-sum identities.
-/

open Finset

namespace Potts.Loc

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Unnormalized expected conditional variance of `f` given the labels on `U`. -/
def cvar (Ω : Finset (V → ℕ)) (π f : (V → ℕ) → ℝ) (U : Finset V) : ℝ :=
  ∑ x ∈ Ω, π x * (f x - condE Ω π f U x) ^ 2

/-- `g` depends only on the labels on `U`, within `Ω`. -/
def UConst (Ω : Finset (V → ℕ)) (U : Finset V) (g : (V → ℕ) → ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ y ∈ Ω, (∀ i ∈ U, x i = y i) → g x = g y

section Basic

variable (Ω : Finset (V → ℕ)) (π f : (V → ℕ) → ℝ) (U : Finset V)

theorem condE_congr {x y : V → ℕ} (hxy : ∀ i ∈ U, x i = y i) :
    condE Ω π f U x = condE Ω π f U y := by
  unfold condE
  have : Ω.filter (fun z => ∀ i ∈ U, z i = x i) = Ω.filter (fun z => ∀ i ∈ U, z i = y i) := by
    refine filter_congr fun z _ => ?_
    exact forall₂_congr fun i hi => by rw [hxy i hi]
  rw [this]

theorem uconst_condE : UConst Ω U (condE Ω π f U) :=
  fun _ _ _ _ hxy => condE_congr Ω π f U hxy

theorem condE_empty (x : V → ℕ) : condE Ω π f ∅ x = wE Ω π f := by
  simp [condE, wE]

omit [Fintype V] [DecidableEq V] in
theorem wE_const (c : ℝ) (hZ : ∑ x ∈ Ω, π x ≠ 0) : wE Ω π (fun _ => c) = c := by
  unfold wE
  rw [← sum_mul, mul_div_cancel_left₀ _ hZ]

theorem cvar_nonneg (hπ : ∀ x ∈ Ω, 0 ≤ π x) : 0 ≤ cvar Ω π f U :=
  sum_nonneg fun x hx => mul_nonneg (hπ x hx) (sq_nonneg _)

/-- Scaling the weight does not change conditional means. -/
theorem condE_smul (c : ℝ) (hc : c ≠ 0) (x : V → ℕ) :
    condE Ω (fun y => c * π y) f U x = condE Ω π f U x := by
  unfold condE
  simp only [mul_assoc, ← mul_sum]
  rw [mul_div_mul_left _ _ hc]

theorem cvar_smul (c : ℝ) : cvar Ω (fun y => c * π y) f U = c * cvar Ω π f U := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [cvar]
  · unfold cvar
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [condE_smul Ω π f U c hc]
    ring

end Basic

section Tower

variable {Ω : Finset (V → ℕ)} {π : (V → ℕ) → ℝ} (f : (V → ℕ) → ℝ) {U : Finset V}

/-- Tower property: integrating a `U`-measurable function against the
conditional mean is the same as integrating it against `f`. -/
theorem sum_mul_condE (hπ : ∀ x ∈ Ω, 0 ≤ π x) {g : (V → ℕ) → ℝ} (hg : UConst Ω U g) :
    ∑ x ∈ Ω, π x * g x * condE Ω π f U x = ∑ x ∈ Ω, π x * g x * f x := by
  set Z : (V → ℕ) → ℝ := fun x => ∑ y ∈ Ω.filter (fun y => ∀ i ∈ U, y i = x i), π y with hZdef
  have hZpos : ∀ y ∈ Ω, Z y = 0 → π y = 0 := by
    intro y hy h0
    have : π y ≤ Z y :=
      single_le_sum (f := π) (fun z hz => hπ z (mem_filter.1 hz).1)
        (mem_filter.2 ⟨hy, fun i _ => rfl⟩)
    linarith [hπ y hy]
  have hZcongr : ∀ x y : V → ℕ, (∀ i ∈ U, y i = x i) → Z x = Z y := by
    intro x y hxy
    simp only [hZdef]
    refine sum_congr (filter_congr fun z _ => ?_) fun _ _ => rfl
    exact forall₂_congr fun i hi => by rw [hxy i hi]
  have step1 : ∀ x ∈ Ω, π x * g x * condE Ω π f U x =
      ∑ y ∈ Ω, if (∀ i ∈ U, y i = x i) then π x * g x * (π y * f y) / Z x else 0 := by
    intro x _
    unfold condE
    rw [← sum_filter, mul_div_assoc', mul_sum, sum_div]
  rw [sum_congr rfl step1, sum_comm]
  refine sum_congr rfl fun y hy => ?_
  have step2 : ∀ x ∈ Ω, (if (∀ i ∈ U, y i = x i) then π x * g x * (π y * f y) / Z x else 0) =
      (if (∀ i ∈ U, x i = y i) then π x else 0) * (g y * π y * f y / Z y) := by
    intro x hx
    by_cases hxy : ∀ i ∈ U, y i = x i
    · have hxy' : ∀ i ∈ U, x i = y i := fun i hi => (hxy i hi).symm
      rw [if_pos hxy, if_pos hxy', hg x hx y hy hxy', hZcongr x y hxy]
      ring
    · have hxy' : ¬ ∀ i ∈ U, x i = y i := fun h => hxy fun i hi => (h i hi).symm
      rw [if_neg hxy, if_neg hxy', zero_mul]
  rw [sum_congr rfl step2, ← sum_mul, ← sum_filter]
  change Z y * (g y * π y * f y / Z y) = _
  by_cases h0 : Z y = 0
  · rw [hZpos y hy h0]; simp
  · field_simp

/-- The conditional mean minimizes the weighted square distance among
`U`-measurable functions. -/
theorem cvar_le_of_uconst (hπ : ∀ x ∈ Ω, 0 ≤ π x) {c : (V → ℕ) → ℝ} (hc : UConst Ω U c) :
    cvar Ω π f U ≤ ∑ x ∈ Ω, π x * (f x - c x) ^ 2 := by
  have hg : UConst Ω U (fun x => condE Ω π f U x - c x) := fun x hx y hy hxy => by
    simp only [uconst_condE Ω π f U x hx y hy hxy, hc x hx y hy hxy]
  have ht := sum_mul_condE f hπ hg
  have hexp : ∀ x ∈ Ω, π x * (f x - c x) ^ 2 =
      π x * (f x - condE Ω π f U x) ^ 2 +
        (2 * (π x * (condE Ω π f U x - c x) * f x) -
          2 * (π x * (condE Ω π f U x - c x) * condE Ω π f U x)) +
        π x * (condE Ω π f U x - c x) ^ 2 := by
    intros; ring
  rw [sum_congr rfl hexp, sum_add_distrib, sum_add_distrib, sum_sub_distrib, ← mul_sum,
    ← mul_sum, ht, sub_self, add_zero]
  unfold cvar
  linarith [sum_nonneg fun x hx => mul_nonneg (hπ x hx) (sq_nonneg (condE Ω π f U x - c x))]

/-- Conditional expectation contracts the weighted second moment. -/
theorem sum_sq_condE_le (hπ : ∀ x ∈ Ω, 0 ≤ π x) :
    ∑ x ∈ Ω, π x * condE Ω π f U x ^ 2 ≤ ∑ x ∈ Ω, π x * f x ^ 2 := by
  have ht := sum_mul_condE f hπ (uconst_condE Ω π f U)
  have hexp : ∀ x ∈ Ω, π x * (f x - condE Ω π f U x) ^ 2 =
      π x * f x ^ 2 - 2 * (π x * condE Ω π f U x * f x) +
        π x * condE Ω π f U x ^ 2 := by
    intros; ring
  have hexp2 : ∀ x ∈ Ω, π x * condE Ω π f U x * condE Ω π f U x =
      π x * condE Ω π f U x ^ 2 := by
    intros; ring
  have hc : 0 ≤ cvar Ω π f U := cvar_nonneg Ω π f U hπ
  unfold cvar at hc
  rw [sum_congr rfl hexp, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← ht,
    sum_congr rfl hexp2] at hc
  linarith

/-- The mean of the conditional mean. -/
theorem sum_condE (hπ : ∀ x ∈ Ω, 0 ≤ π x) :
    ∑ x ∈ Ω, π x * condE Ω π f U x = ∑ x ∈ Ω, π x * f x := by
  have h := sum_mul_condE (Ω := Ω) (U := U) f hπ (g := fun _ => 1) (fun _ _ _ _ _ => rfl)
  simpa using h

theorem wE_condE (hπ : ∀ x ∈ Ω, 0 ≤ π x) : wE Ω π (condE Ω π f U) = wE Ω π f := by
  unfold wE
  rw [sum_condE f hπ]

/-- Law of total variance, unnormalized. -/
theorem cvar_empty_eq (hπ : ∀ x ∈ Ω, 0 ≤ π x) :
    cvar Ω π f ∅ = cvar Ω π f U + cvar Ω π (condE Ω π f U) ∅ := by
  have hm : wE Ω π (condE Ω π f U) = wE Ω π f := wE_condE f hπ
  have hg : UConst Ω U (fun x => condE Ω π f U x - wE Ω π f) := fun x hx y hy hxy => by
    simp only [uconst_condE Ω π f U x hx y hy hxy]
  have ht := sum_mul_condE f hπ hg
  unfold cvar
  simp only [condE_empty, hm]
  have hexp : ∀ x ∈ Ω, π x * (f x - wE Ω π f) ^ 2 =
      π x * (f x - condE Ω π f U x) ^ 2 +
        (2 * (π x * (condE Ω π f U x - wE Ω π f) * f x) -
          2 * (π x * (condE Ω π f U x - wE Ω π f) * condE Ω π f U x)) +
        π x * (condE Ω π f U x - wE Ω π f) ^ 2 := by
    intros; ring
  rw [sum_congr rfl hexp, sum_add_distrib, sum_add_distrib, sum_sub_distrib, ← mul_sum,
    ← mul_sum, ht, sub_self, add_zero]

/-- Superadditivity of the expected conditional variance in the weight. -/
theorem sum_cvar_le {ι : Type*} (K : Finset ι) (πk : ι → (V → ℕ) → ℝ)
    (hπk : ∀ k ∈ K, ∀ x ∈ Ω, 0 ≤ πk k x) (hsum : ∀ x ∈ Ω, π x = ∑ k ∈ K, πk k x) :
    ∑ k ∈ K, cvar Ω (πk k) f U ≤ cvar Ω π f U := by
  have hπ : ∀ x ∈ Ω, 0 ≤ π x := fun x hx => by
    rw [hsum x hx]; exact sum_nonneg fun k hk => hπk k hk x hx
  have h1 : cvar Ω π f U =
      ∑ k ∈ K, ∑ x ∈ Ω, πk k x * (f x - condE Ω π f U x) ^ 2 := by
    unfold cvar
    rw [sum_comm]
    refine sum_congr rfl fun x hx => ?_
    rw [hsum x hx, sum_mul]
  rw [h1]
  exact sum_le_sum fun k hk =>
    cvar_le_of_uconst f (hπk k hk) (uconst_condE Ω π f U)

end Tower

/-- Normalized and unnormalized variances. -/
theorem sum_mul_wVar (Ω : Finset (V → ℕ)) (π f : (V → ℕ) → ℝ) (hπ : ∀ x ∈ Ω, 0 ≤ π x) :
    (∑ x ∈ Ω, π x) * wVar Ω π f = cvar Ω π f ∅ := by
  unfold cvar wVar
  simp only [condE_empty]
  by_cases hZ : ∑ x ∈ Ω, π x = 0
  · have h0 : ∀ x ∈ Ω, π x = 0 := (sum_eq_zero_iff_of_nonneg hπ).1 hZ
    rw [hZ, zero_mul]
    exact (sum_eq_zero fun x hx => by rw [h0 x hx, zero_mul]).symm
  · unfold wE
    rw [mul_div_cancel₀ _ hZ]

/-- Restricting the state space to a set carrying all the weight changes nothing. -/
theorem condE_subset {Ω₁ Ω₂ : Finset (V → ℕ)} (h : Ω₁ ⊆ Ω₂) {π : (V → ℕ) → ℝ}
    (h0 : ∀ x ∈ Ω₂, x ∉ Ω₁ → π x = 0) (f : (V → ℕ) → ℝ) (U : Finset V) (x : V → ℕ) :
    condE Ω₂ π f U x = condE Ω₁ π f U x := by
  unfold condE
  have hs : ∀ g : (V → ℕ) → ℝ, (∀ y, π y = 0 → g y = 0) →
      ∑ y ∈ Ω₂.filter (fun y => ∀ i ∈ U, y i = x i), g y =
        ∑ y ∈ Ω₁.filter (fun y => ∀ i ∈ U, y i = x i), g y := by
    intro g hg
    refine (sum_subset (filter_subset_filter _ h) fun y hy hy1 => hg y ?_).symm
    refine h0 y (mem_filter.1 hy).1 fun hy' => hy1 (mem_filter.2 ⟨hy', (mem_filter.1 hy).2⟩)
  rw [hs (fun y => π y * f y) (fun y hy => by simp [hy]), hs π (fun y hy => hy)]

theorem wE_subset {Ω₁ Ω₂ : Finset (V → ℕ)} (h : Ω₁ ⊆ Ω₂) {π : (V → ℕ) → ℝ}
    (h0 : ∀ x ∈ Ω₂, x ∉ Ω₁ → π x = 0) (f : (V → ℕ) → ℝ) :
    wE Ω₂ π f = wE Ω₁ π f := by
  have := condE_subset h h0 f ∅ (fun _ => 0)
  rwa [condE_empty, condE_empty] at this

theorem wVar_subset {Ω₁ Ω₂ : Finset (V → ℕ)} (h : Ω₁ ⊆ Ω₂) {π : (V → ℕ) → ℝ}
    (h0 : ∀ x ∈ Ω₂, x ∉ Ω₁ → π x = 0) (f : (V → ℕ) → ℝ) :
    wVar Ω₂ π f = wVar Ω₁ π f := by
  unfold wVar
  rw [wE_subset h h0 f, wE_subset h h0]

theorem cvar_subset {Ω₁ Ω₂ : Finset (V → ℕ)} (h : Ω₁ ⊆ Ω₂) {π : (V → ℕ) → ℝ}
    (h0 : ∀ x ∈ Ω₂, x ∉ Ω₁ → π x = 0) (f : (V → ℕ) → ℝ) (U : Finset V) :
    cvar Ω₂ π f U = cvar Ω₁ π f U := by
  unfold cvar
  rw [← sum_subset h (fun x hx hx1 => by rw [h0 x hx hx1, zero_mul])]
  exact sum_congr rfl fun x _ => by rw [condE_subset h h0]

/-- `cvar` only sees the weight on `Ω`. -/
theorem cvar_congr {Ω : Finset (V → ℕ)} {π π' : (V → ℕ) → ℝ} (h : ∀ x ∈ Ω, π x = π' x)
    (f : (V → ℕ) → ℝ) (U : Finset V) : cvar Ω π f U = cvar Ω π' f U := by
  have hc : ∀ x, condE Ω π f U x = condE Ω π' f U x := by
    intro x
    unfold condE
    rw [sum_congr rfl fun y hy => by rw [h y (mem_filter.1 hy).1],
      sum_congr rfl fun y hy => h y (mem_filter.1 hy).1]
  unfold cvar
  exact sum_congr rfl fun x hx => by rw [h x hx, hc]

/-- A weight carried by a single state has no conditional variance. -/
theorem cvar_eq_zero_of_single {Ω : Finset (V → ℕ)} {π : (V → ℕ) → ℝ} {x₀ : V → ℕ}
    (h0 : ∀ x ∈ Ω, x ≠ x₀ → π x = 0) (f : (V → ℕ) → ℝ) (U : Finset V) :
    cvar Ω π f U = 0 := by
  refine sum_eq_zero fun x hx => ?_
  by_cases hx0 : x = x₀
  · subst hx0
    by_cases hπ0 : π x = 0
    · rw [hπ0, zero_mul]
    · have hc : condE Ω π f U x = f x := by
        unfold condE
        have hmem : x ∈ Ω.filter (fun y => ∀ i ∈ U, y i = x i) :=
          mem_filter.2 ⟨hx, fun _ _ => rfl⟩
        rw [sum_eq_single_of_mem x hmem fun y hy hyx => by
              rw [h0 y (mem_filter.1 hy).1 hyx, zero_mul],
          sum_eq_single_of_mem x hmem fun y hy hyx => h0 y (mem_filter.1 hy).1 hyx]
        field_simp
      rw [hc, sub_self]; ring
  · rw [h0 x hx hx0, zero_mul]

end

end Potts.Loc
