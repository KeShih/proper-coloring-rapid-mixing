import Potts.Hardness.Ports.AsymMomentsAuxSwitch
import Potts.Hardness.Ports.AsymMomentsAuxUpper

/-!
# The simple first moment (01 (4), first part)

`firstMoment_simple_proof`: `Σ_σ 1_simple(σ) Z(σ) ≥ (nΔ)! e^{n(M - η)}` for all large `n`.

Proof (PORTS §2). Take a maximizing pair `(α, β)` of `K` and its table `Q_s`, so
`Φ_K(Q_s) = M` and the right marginal of `Q_s` is `β^Δ > 0` (`IsMaxPair.Kt_pos`). Round
`n Q_s` on its support to an integer table `P` with total `n` (`exists_round`) and put
`N = Δ P`, `A, D` the marginals of `P`. For left spins `x` of type `A` and right spins `y` of
type `D`, every right class has at least `ξ n` vertices, so the switching bound
`simple_fraction_ge` (applied to `σ ↦ cfgWeight B σ x y`) loses only a constant factor; the
configurations with table `N` number exactly `∏(ΔA)! ∏(ΔD)! / ∏ N!` (`card_cfg_table_eq`),
the spin assignments of type `(A, D)` number `n!²/(∏A! ∏D!)` (`card_type_eq`), and
`type_lower` gives `(nΔ)! e^{n Φ(P/n)} / poly(n)`; finally `Φ(P/n) → M` by continuity.
-/

open Finset Real Filter Topology
open scoped Classical

namespace Potts.Hardness.Ports.AsymMoments

open Potts.Hardness Potts.Hardness.Ports

noncomputable section

set_option linter.unusedSectionVars false

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem continuous_Phi (T : ι → κ → ℝ) (d : ℕ) :
    Continuous fun Q : ι → κ → ℝ => Phi T Q d := by
  unfold Phi ent ent2 rowM colM
  fun_prop

/-- **Rounding** `n Q` on its support to an integer table with total `n`. -/
theorem exists_round (Q : ι → κ → ℝ) (hQ0 : ∀ i j, 0 ≤ Q i j) (hQ1 : ∑ i, ∑ j, Q i j = 1)
    (n : ℕ) :
    ∃ P : ι → κ → ℕ, ∑ i, ∑ j, P i j = n ∧ (∀ i j, 0 < P i j → 0 < Q i j) ∧
      ∀ i j, |(P i j : ℝ) - n * Q i j| ≤ Fintype.card ι * Fintype.card κ + 1 := by
  obtain ⟨i₀, j₀, hpos⟩ : ∃ i j, 0 < Q i j := by
    by_contra hne
    push Not at hne
    have : ∑ i, ∑ j, Q i j = 0 := Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
      le_antisymm (hne i j) (hQ0 i j)
    rw [hQ1] at this; exact one_ne_zero this
  set F : ι → κ → ℕ := fun i j => ⌊(n : ℝ) * Q i j⌋₊
  have hF1 : ∀ i j, (F i j : ℝ) ≤ n * Q i j := fun i j =>
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (hQ0 i j))
  have hF2 : ∀ i j, (n : ℝ) * Q i j < F i j + 1 := fun i j => Nat.lt_floor_add_one _
  have hsumF : (∑ i, ∑ j, (F i j : ℝ)) ≤ n := by
    calc (∑ i, ∑ j, (F i j : ℝ)) ≤ ∑ i, ∑ j, (n : ℝ) * Q i j :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hF1 i j
      _ = n := by simp_rw [← Finset.mul_sum]; rw [hQ1, mul_one]
  have hsumFn : ∑ i, ∑ j, F i j ≤ n := by exact_mod_cast hsumF
  set R := n - ∑ i, ∑ j, F i j
  have hR : (R : ℝ) = n - ∑ i, ∑ j, (F i j : ℝ) := by
    rw [Nat.cast_sub hsumFn]; push_cast; rfl
  have hRle : (R : ℝ) ≤ Fintype.card ι * Fintype.card κ := by
    rw [hR]
    have : (n : ℝ) - ∑ i, ∑ j, (F i j : ℝ) = ∑ i, ∑ j, ((n : ℝ) * Q i j - F i j) := by
      simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; rw [hQ1, mul_one]
    rw [this]
    calc ∑ i, ∑ j, ((n : ℝ) * Q i j - F i j) ≤ ∑ _i : ι, ∑ _j : κ, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by linarith [hF2 i j]
      _ = Fintype.card ι * Fintype.card κ := by simp
  refine ⟨fun i j => F i j + if i = i₀ then (if j = j₀ then R else 0) else 0, ?_, ?_, ?_⟩
  · have hite : ∑ i, ∑ j, (if i = i₀ then (if j = j₀ then R else 0) else 0) = R := by
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (mem_univ _) h
    simp only [Finset.sum_add_distrib]
    rw [hite]
    omega
  · intro i j hij
    by_cases h : i = i₀ ∧ j = j₀
    · rw [h.1, h.2]; exact hpos
    · have hF : 0 < F i j := by
        by_cases hi : i = i₀
        · have hj : j ≠ j₀ := fun hj => h ⟨hi, hj⟩
          simpa [hi, hj] using hij
        · simpa [hi] using hij
      have h1 : (1 : ℝ) ≤ F i j := by exact_mod_cast hF
      have h2 := hF1 i j
      have hn : (0 : ℝ) < n * Q i j := by linarith
      exact pos_of_mul_pos_right hn (Nat.cast_nonneg n)
  · intro i j
    have hRnn : (0 : ℝ) ≤ R := Nat.cast_nonneg R
    have hcard : (0 : ℝ) ≤ Fintype.card ι * Fintype.card κ := by positivity
    have e : (((F i j + if i = i₀ then (if j = j₀ then R else 0) else 0 : ℕ)) : ℝ) =
        F i j + if i = i₀ ∧ j = j₀ then (R : ℝ) else 0 := by
      by_cases hi : i = i₀ <;> by_cases hj : j = j₀ <;> simp [hi, hj]
    rw [e, abs_le]
    have := hF1 i j
    have := hF2 i j
    constructor
    · split_ifs <;> linarith
    · split_ifs <;> linarith

theorem cfgWeight_swap {n Δ q : ℕ} {B : ℝ} (σ : Cfg n Δ) (x y : Fin n → Fin q)
    {a b : Fin n × Fin Δ} (hab : y a.1 = y b.1) :
    cfgWeight B (σ.trans (Equiv.swap a b)) x y = cfgWeight B σ x y := by
  unfold cfgWeight
  refine Finset.prod_congr rfl fun s _ => ?_
  simp only [Equiv.trans_apply]
  rcases eq_or_ne (σ s) a with h | h
  · rw [h, Equiv.swap_apply_left, hab]
  rcases eq_or_ne (σ s) b with h' | h'
  · rw [h', Equiv.swap_apply_right, hab]
  · rw [Equiv.swap_apply_of_ne_of_ne h h']

theorem cfgWeight_nonneg' {n Δ q : ℕ} {B : ℝ} (hB : 0 ≤ B) (σ : Cfg n Δ)
    (x y : Fin n → Fin q) : 0 ≤ cfgWeight B σ x y :=
  Finset.prod_nonneg fun _ _ => K_nonneg hB _ _

/-- **Lower bound for one table** `N = Δ P`: the simple first moment is at least
`c (nΔ)! e^{n Φ(P/n)} / poly(n)`. -/
theorem simple_sum_ge_table {q d : ℕ} {B : ℝ} (hB : 0 ≤ B) (n : ℕ) (hn : 0 < n)
    (P : Fin q → Fin q → ℕ) (hP : ∑ i, ∑ j, P i j = n)
    (hsupp : ∀ i j, 0 < P i j → 0 < Kt q B i j) (ξ c : ℝ)
    (hcls : ∀ j, ξ * n ≤ ∑ i, (P i j : ℝ))
    (hsw : ∀ (y : Fin n → Fin q) (w : Cfg n (d + 1) → ℝ), (∀ σ, 0 ≤ w σ) →
      (∀ (σ : Cfg n (d + 1)) a b, y a.1 = y b.1 → w (σ.trans (Equiv.swap a b)) = w σ) →
      (∀ v, ξ * n ≤ #{u | y u = y v}) →
      c * ∑ σ, w σ ≤ ∑ σ, if IsSimpleCfg σ then w σ else 0) (hc : 0 ≤ c) :
    c * ((n * (d + 1)).factorial : ℝ) *
        Real.exp (n * Phi (Kt q B) (Qt n d (fun i j => (d + 1) * P i j)) d) ≤
      (Real.exp 1 * (((n * (d + 1) : ℕ) : ℝ) + 1)) ^ (q + q + q * q + 1) *
        ∑ σ : Cfg n (d + 1), if IsSimpleCfg σ then cfgZ q B σ else 0 := by
  set T := Kt q B
  set N : Fin q → Fin q → ℕ := fun i j => (d + 1) * P i j
  set A : Fin q → ℕ := fun i => ∑ j, P i j
  set D : Fin q → ℕ := fun j => ∑ i, P i j
  have hrow : ∀ i, ∑ j, N i j = (d + 1) * A i := fun i => by simp [N, A, Finset.mul_sum]
  have hcol : ∀ j, ∑ i, N i j = (d + 1) * D j := fun j => by simp [N, D, Finset.mul_sum]
  have hA : ∑ i, A i = n := hP
  have hD : ∑ j, D j = n := by simp only [D]; rw [Finset.sum_comm]; exact hP
  have hTsupp : ∀ i j, 0 < N i j → 0 < T i j := fun i j h =>
    hsupp i j (Nat.pos_of_mul_pos_left h)
  have hT0 : ∀ i j, 0 ≤ T i j := Kt_nonneg hB
  have hXc := card_type_eq (S := Fin n) A (by rw [Fintype.card_fin]; exact hA)
  have hYc := card_type_eq (S := Fin n) D (by rw [Fintype.card_fin]; exact hD)
  rw [Fintype.card_fin] at hXc hYc
  obtain ⟨XA, hXAm, hXAc⟩ : ∃ XA : Finset (Fin n → Fin q),
      (∀ x, x ∈ XA ↔ ∀ a, #{v | x v = a} = A a) ∧
        #XA * ∏ a, (A a).factorial = n.factorial := ⟨_, fun x => by simp, hXc⟩
  obtain ⟨YD, hYDm, hYDc⟩ : ∃ YD : Finset (Fin n → Fin q),
      (∀ y, y ∈ YD ↔ ∀ b, #{v | y v = b} = D b) ∧
        #YD * ∏ b, (D b).factorial = n.factorial := ⟨_, fun y => by simp, hYc⟩
  set cnt : Cfg n (d + 1) → (Fin n → Fin q) → (Fin n → Fin q) → Fin q → Fin q → ℕ :=
    fun σ x y => jc (fun s : Fin n × Fin (d + 1) => x s.1)
      ((fun s : Fin n × Fin (d + 1) => y s.1) ∘ ⇑σ)
  set TN := ∏ a, ∏ b, T a b ^ N a b
  have hTN : 0 ≤ TN := Finset.prod_nonneg fun a _ => Finset.prod_nonneg fun b _ =>
    pow_nonneg (hT0 a b) _
  set KA := ∏ a, ((d + 1) * A a).factorial
  set KD := ∏ b, ((d + 1) * D b).factorial
  set PN := ∏ a, ∏ b, (N a b).factorial
  -- exact configuration count for spins of type `(A, D)`
  have hexact : ∀ x ∈ XA, ∀ y ∈ YD, #{σ : Cfg n (d + 1) | cnt σ x y = N} * PN = KA * KD := by
    intro x hx y hy
    have hx' := (hXAm x).1 hx
    have hy' := (hYDm y).1 hy
    have e1 : ∀ a, #{s : Fin n × Fin (d + 1) | x s.1 = a} = (d + 1) * A a := fun a => by
      rw [card_stubs, hx']
    have e2 : ∀ b, #{s : Fin n × Fin (d + 1) | y s.1 = b} = (d + 1) * D b := fun b => by
      rw [card_stubs, hy']
    have h := card_cfg_table_eq (fun s : Fin n × Fin (d + 1) => x s.1)
      (fun s : Fin n × Fin (d + 1) => y s.1) N
      (fun a => by
        show ∑ b, N a b = #{s : Fin n × Fin (d + 1) | x s.1 = a}
        rw [hrow, e1])
      (fun b => by
        show ∑ a, N a b = #{s : Fin n × Fin (d + 1) | y s.1 = b}
        rw [hcol, e2])
    simp only [e1, e2] at h
    exact h
  -- the weight equals `T^N` on configurations with table `N`
  have hweight : ∀ σ x y, cnt σ x y = N → cfgWeight B σ x y = TN := by
    intro σ x y h
    have h1 := prod_eq_prod_pow_jc T (fun s : Fin n × Fin (d + 1) => x s.1)
      ((fun s : Fin n × Fin (d + 1) => y s.1) ∘ ⇑σ)
    simp only [Function.comp_apply] at h1
    unfold cfgWeight
    exact h1.trans (by rw [show jc (fun s : Fin n × Fin (d + 1) => x s.1)
      ((fun s : Fin n × Fin (d + 1) => y s.1) ∘ ⇑σ) = N from h])
  -- switching for each pair `(x, y)` of type `(A, D)`
  have hpair : ∀ x ∈ XA, ∀ y ∈ YD,
      c * ((#{σ : Cfg n (d + 1) | cnt σ x y = N} : ℕ) : ℝ) * TN ≤
        ∑ σ : Cfg n (d + 1), if IsSimpleCfg σ then cfgWeight B σ x y else 0 := by
    intro x hx y hy
    have hy' := (hYDm y).1 hy
    have hsw' := hsw y (fun σ => cfgWeight B σ x y) (fun σ => cfgWeight_nonneg' hB σ x y)
      (fun σ a b hab => cfgWeight_swap σ x y hab) (fun v => by
        rw [hy' (y v)]
        simp only [D]; push_cast; exact hcls (y v))
    refine le_trans ?_ hsw'
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hc
    calc ((#{σ : Cfg n (d + 1) | cnt σ x y = N} : ℕ) : ℝ) * TN
        = ∑ σ ∈ (univ : Finset (Cfg n (d + 1))).filter (fun σ => cnt σ x y = N),
            cfgWeight B σ x y := by
          rw [Finset.sum_congr rfl fun σ hσ => hweight σ x y (Finset.mem_filter.1 hσ).2,
            Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ σ : Cfg n (d + 1), cfgWeight B σ x y :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun σ _ _ => cfgWeight_nonneg' hB σ x y)
  -- sum over spin assignments
  set S := ∑ σ : Cfg n (d + 1), if IsSimpleCfg σ then cfgZ q B σ else 0 with hSdef
  have hw0 : ∀ (σ : Cfg n (d + 1)) (x y : Fin n → Fin q),
      0 ≤ (if IsSimpleCfg σ then cfgWeight B σ x y else 0) := fun σ x y => by
    split_ifs
    · exact cfgWeight_nonneg' hB σ x y
    · exact le_rfl
  have hS1 : S = ∑ x : Fin n → Fin q, ∑ y : Fin n → Fin q,
      ∑ σ : Cfg n (d + 1), if IsSimpleCfg σ then cfgWeight B σ x y else 0 := by
    have e : ∀ σ : Cfg n (d + 1), (if IsSimpleCfg σ then cfgZ q B σ else 0) =
        ∑ x : Fin n → Fin q, ∑ y : Fin n → Fin q,
          (if IsSimpleCfg σ then cfgWeight B σ x y else 0) := by
      intro σ
      by_cases hs : IsSimpleCfg σ
      · simp only [hs, if_true, cfgZ]
      · simp only [hs, if_false, Finset.sum_const_zero]
    rw [hSdef, Finset.sum_congr rfl fun σ _ => e σ, Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
  have hS2 : ∑ x ∈ XA, ∑ y ∈ YD, c * ((#{σ : Cfg n (d + 1) | cnt σ x y = N} : ℕ) : ℝ) * TN ≤
      S := by
    rw [hS1]
    calc ∑ x ∈ XA, ∑ y ∈ YD, c * ((#{σ : Cfg n (d + 1) | cnt σ x y = N} : ℕ) : ℝ) * TN
        ≤ ∑ x ∈ XA, ∑ y ∈ YD,
            ∑ σ : Cfg n (d + 1), (if IsSimpleCfg σ then cfgWeight B σ x y else 0) :=
          Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => hpair x hx y hy
      _ ≤ ∑ x ∈ XA, ∑ y : Fin n → Fin q,
            ∑ σ : Cfg n (d + 1), (if IsSimpleCfg σ then cfgWeight B σ x y else 0) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_univ _) (fun y _ _ => Finset.sum_nonneg fun σ _ => hw0 σ x y)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun x _ _ => Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun σ _ => hw0 σ x y)
  -- real forms of the exact counts
  have hreal1 : ∀ x ∈ XA, ∀ y ∈ YD,
      ((#{σ : Cfg n (d + 1) | cnt σ x y = N} : ℕ) : ℝ) * (∏ a, ∏ b, ((N a b).factorial : ℝ)) =
        (∏ a, (((d + 1) * A a).factorial : ℝ)) * ∏ b, (((d + 1) * D b).factorial : ℝ) := by
    intro x hx y hy
    exact_mod_cast hexact x hx y hy
  have hXA : (#XA : ℝ) * ∏ a, ((A a).factorial : ℝ) = n.factorial := by
    exact_mod_cast hXAc
  have hYD : (#YD : ℝ) * ∏ b, ((D b).factorial : ℝ) = n.factorial := by
    exact_mod_cast hYDc
  set PA := ∏ a, ((A a).factorial : ℝ)
  set PD := ∏ b, ((D b).factorial : ℝ)
  set PN' := ∏ a, ∏ b, ((N a b).factorial : ℝ)
  set KA' := ∏ a, (((d + 1) * A a).factorial : ℝ)
  set KD' := ∏ b, (((d + 1) * D b).factorial : ℝ)
  have hPA : 0 < PA := by positivity
  have hPD : 0 < PD := by positivity
  have hPN : 0 < PN' := by positivity
  have hsumPN : (∑ x ∈ XA, ∑ y ∈ YD,
      c * ((#{σ : Cfg n (d + 1) | cnt σ x y = N} : ℕ) : ℝ) * TN) * PN' =
      (#XA : ℝ) * #YD * (c * (KA' * KD') * TN) := by
    rw [Finset.sum_mul]
    calc ∑ x ∈ XA, (∑ y ∈ YD,
          c * ((#{σ : Cfg n (d + 1) | cnt σ x y = N} : ℕ) : ℝ) * TN) * PN'
        = ∑ x ∈ XA, ∑ _y ∈ YD, c * (KA' * KD') * TN := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun y hy => ?_
          have := hreal1 x hx y hy
          linear_combination c * TN * this
      _ = (#XA : ℝ) * #YD * (c * (KA' * KD') * TN) := by
          rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]; ring
  have hmain : (#XA : ℝ) * #YD * (c * (KA' * KD') * TN) ≤ S * PN' := by
    rw [← hsumPN]; exact mul_le_mul_of_nonneg_right hS2 hPN.le
  have hlow := type_lower T hT0 d n hn A D N hrow hcol hA hD hTsupp
  set E := (Real.exp 1 * (((n * (d + 1) : ℕ) : ℝ) + 1)) ^ (q + q + q * q + 1)
  have hE : 0 ≤ E := by positivity
  simp only [Fintype.card_fin] at hlow
  have key : (PA * PD * PN') * (c * ((n * (d + 1)).factorial : ℝ) *
      Real.exp (n * Phi T (Qt n d N) d)) ≤ (PA * PD * PN') * (E * S) := by
    calc (PA * PD * PN') * (c * ((n * (d + 1)).factorial : ℝ) *
          Real.exp (n * Phi T (Qt n d N) d))
        = c * ((PA * PD * PN' * ((n * (d + 1)).factorial : ℝ)) *
            Real.exp (n * Phi T (Qt n d N) d)) := by ring
      _ ≤ c * (E * ((n.factorial : ℝ) * n.factorial * KA' * KD' * TN)) :=
          mul_le_mul_of_nonneg_left hlow hc
      _ = E * (PA * PD) * ((#XA : ℝ) * #YD * (c * (KA' * KD') * TN)) := by
          rw [show (n.factorial : ℝ) * n.factorial = (#XA * PA) * (#YD * PD) by
            rw [hXA, hYD]]
          ring
      _ ≤ E * (PA * PD) * (S * PN') :=
          mul_le_mul_of_nonneg_left hmain (mul_nonneg hE (mul_nonneg hPA.le hPD.le))
      _ = (PA * PD * PN') * (E * S) := by ring
  exact le_of_mul_le_mul_left key (by positivity)

/-- **The simple first moment** (01 (4), first part). -/
theorem firstMoment_simple_proof {q d : ℕ} {B : ℝ} (h : ParamRange q d B) (η : ℝ)
    (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ((n * (d + 1)).factorial : ℝ) * Real.exp (n * (Mexp q d B - η)) ≤
      ∑ σ : Cfg n (d + 1), if IsSimpleCfg σ then cfgZ q B σ else 0 := by
  have : Nonempty (Fin q) := ⟨⟨0, by have := h.hq; omega⟩⟩
  set T := Kt q B
  have hT0 : ∀ i j, 0 ≤ T i j := Kt_nonneg h.hB0
  obtain ⟨α, β, hαβ⟩ := exists_isMaxPair T d
  have hcT : 0 < normT T d := normT_Kt_pos h.hq2 h.hd1
  set Qs := table T d (normT T d) α β
  have hQall : Allowed T Qs := hαβ.allowed_table hT0 hcT
  have hPhi : Phi T Qs d = Mexp q d B := hαβ.Phi_table hT0 h.hd1 hcT
  have hβ := (hαβ.Kt_pos h.hq h.hB0 h.hd1).2
  have hcol : ∀ j, colM Qs j = β j ^ (d + 1) := hαβ.colM_table hT0 h.hd1 hcT
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_min_image univ (fun j => β j ^ (d + 1)) univ_nonempty
  set ξ := β j₀ ^ (d + 1) / 2 with hξdef
  have hξ : 0 < ξ := by have := hβ j₀; positivity
  have hcolξ : ∀ j, 2 * ξ ≤ colM Qs j := fun j => by
    rw [hcol]; have := hj₀ j (mem_univ j); rw [hξdef]; linarith
  obtain ⟨c, hc0, N₀, hsw⟩ := simple_fraction_ge (χ := Fin q) (d + 1) (by omega) ξ hξ
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.1 (continuous_Phi T d).continuousAt
    (η / 2) (by positivity)
  choose P hPsum hPsupp hPclose using fun n => exists_round Qs hQall.nonneg hQall.sum_one n
  set M₀ : ℝ := (q : ℝ) * q + 1 with hM₀
  have hM₀0 : 0 < M₀ := by positivity
  have hclose : ∀ n i j, |(P n i j : ℝ) - n * Qs i j| ≤ M₀ := fun n i j => by
    have := hPclose n i j; simpa [hM₀] using this
  set kL := q + q + q * q + 1
  set C' := (Real.exp 1 * ((d : ℝ) + 2)) ^ kL
  have htend := tendsto_poly_exp C' kL (a := η / 2) (by positivity)
  have hev := htend.eventually (gt_mem_nhds hc0)
  filter_upwards [hev, eventually_ge_atTop N₀, eventually_ge_atTop 1,
    eventually_gt_atTop ⌈M₀ / δ⌉₊, eventually_ge_atTop ⌈(q * M₀) / ξ⌉₊]
    with n hpoly hnN₀ hn1 hnδ hnξ
  have hn : 0 < n := hn1
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  -- the rounded table is close to `Q_s`
  have hQt : Qt n d (fun i j => (d + 1) * P n i j) = fun i j => (P n i j : ℝ) / n := by
    funext i j
    have hd : (d : ℝ) + 1 ≠ 0 := by positivity
    simp only [Qt]
    push_cast
    field_simp
  have hdist : dist (Qt n d (fun i j => (d + 1) * P n i j)) Qs < δ := by
    rw [hQt]
    refine (dist_pi_lt_iff hδ).2 fun i => (dist_pi_lt_iff hδ).2 fun j => ?_
    rw [Real.dist_eq]
    have h1 : (P n i j : ℝ) / n - Qs i j = ((P n i j : ℝ) - n * Qs i j) / n := by
      field_simp
    rw [h1, abs_div, abs_of_pos hnr, div_lt_iff₀ hnr]
    have h2 : M₀ / δ < n := (Nat.lt_of_ceil_lt hnδ)
    rw [div_lt_iff₀ hδ] at h2
    linarith [hclose n i j]
  have hPhin : Mexp q d B - η / 2 < Phi T (Qt n d (fun i j => (d + 1) * P n i j)) d := by
    have := hcont hdist
    rw [Real.dist_eq, hPhi] at this
    linarith [(abs_lt.1 this).1]
  -- right classes are linear
  have hcls : ∀ j, ξ * n ≤ ∑ i, (P n i j : ℝ) := by
    intro j
    have h1 : ∑ i, ((n : ℝ) * Qs i j - M₀) ≤ ∑ i, (P n i j : ℝ) :=
      Finset.sum_le_sum fun i _ => by linarith [(abs_le.1 (hclose n i j)).1]
    have h2 : ∑ i, ((n : ℝ) * Qs i j - M₀) = n * colM Qs j - q * M₀ := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp [colM]
    have h3 : (q : ℝ) * M₀ / ξ ≤ n := Nat.ceil_le.1 hnξ
    rw [div_le_iff₀ hξ] at h3
    have h5 := mul_le_mul_of_nonneg_left (hcolξ j) hnr.le
    linarith
  have hsupp : ∀ i j, 0 < P n i j → 0 < Kt q B i j := fun i j hij =>
    hQall.supp i j (hPsupp n i j hij)
  have hmain := simple_sum_ge_table (d := d) h.hB0 n hn (P n) (hPsum n) hsupp ξ c hcls
    (fun y w hw hinv hc' => hsw n hnN₀ y w hw hinv hc') hc0.le
  -- polynomial factor
  set S := ∑ σ : Cfg n (d + 1), if IsSimpleCfg σ then cfgZ q B σ else 0
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun σ _ => by
    split_ifs
    · exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
        cfgWeight_nonneg' h.hB0 σ x y
    · exact le_rfl
  have hEle : (Real.exp 1 * (((n * (d + 1) : ℕ) : ℝ) + 1)) ^ kL ≤ C' * (n : ℝ) ^ kL := by
    rw [show C' * (n : ℝ) ^ kL = (Real.exp 1 * ((d : ℝ) + 2) * n) ^ kL by rw [mul_pow]]
    refine pow_le_pow_left₀ (by positivity) ?_ kL
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have h1 : (((n * (d + 1) : ℕ) : ℝ) + 1) ≤ ((d : ℝ) + 2) * n := by
      push_cast; nlinarith
    calc Real.exp 1 * (((n * (d + 1) : ℕ) : ℝ) + 1) ≤ Real.exp 1 * (((d : ℝ) + 2) * n) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos 1).le
      _ = Real.exp 1 * ((d : ℝ) + 2) * n := by ring
  set X := ((n * (d + 1)).factorial : ℝ) *
    Real.exp (n * Phi T (Qt n d (fun i j => (d + 1) * P n i j)) d)
  have hX : 0 ≤ X := by positivity
  have hcX : c * X ≤ C' * (n : ℝ) ^ kL * S := by
    calc c * X = c * ((n * (d + 1)).factorial : ℝ) *
          Real.exp (n * Phi T (Qt n d (fun i j => (d + 1) * P n i j)) d) := by ring
      _ ≤ (Real.exp 1 * (((n * (d + 1) : ℕ) : ℝ) + 1)) ^ kL * S := hmain
      _ ≤ C' * (n : ℝ) ^ kL * S := mul_le_mul_of_nonneg_right hEle hS0
  have hexpη : Real.exp (n * (Mexp q d B - η)) ≤
      Real.exp (n * Phi T (Qt n d (fun i j => (d + 1) * P n i j)) d) *
        Real.exp (-(η / 2 * n)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have h1 := mul_le_mul_of_nonneg_left hPhin.le hnr.le
    linarith
  have hpoly' : C' * (n : ℝ) ^ kL * Real.exp (-(η / 2 * n)) ≤ c := hpoly.le
  have hfin : c * (X * Real.exp (-(η / 2 * n))) ≤ c * S := by
    calc c * (X * Real.exp (-(η / 2 * n))) = (c * X) * Real.exp (-(η / 2 * n)) := by ring
      _ ≤ (C' * (n : ℝ) ^ kL * S) * Real.exp (-(η / 2 * n)) :=
          mul_le_mul_of_nonneg_right hcX (Real.exp_pos _).le
      _ = (C' * (n : ℝ) ^ kL * Real.exp (-(η / 2 * n))) * S := by ring
      _ ≤ c * S := mul_le_mul_of_nonneg_right hpoly' hS0
  have hXS : X * Real.exp (-(η / 2 * n)) ≤ S := le_of_mul_le_mul_left hfin hc0
  calc ((n * (d + 1)).factorial : ℝ) * Real.exp (n * (Mexp q d B - η))
      ≤ ((n * (d + 1)).factorial : ℝ) *
          (Real.exp (n * Phi T (Qt n d (fun i j => (d + 1) * P n i j)) d) *
            Real.exp (-(η / 2 * n))) := mul_le_mul_of_nonneg_left hexpη (by positivity)
    _ = X * Real.exp (-(η / 2 * n)) := by ring
    _ ≤ S := hXS

end

end Potts.Hardness.Ports.AsymMoments
