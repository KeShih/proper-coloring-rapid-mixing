import Proofs.BitTarget

/-!
Running times `poly * exp(O(H))`. A computation whose size measure
contains `⌈exp (c * H)⌉` gives the target `Forest.fieldTime`.
-/

set_option autoImplicit false
namespace Forest.BitLib
open Bit Function

variable {I : Type}

theorem ceil_exp_pow (c h : ℝ) (hc : 0 < c) (p : ℕ) :
    ⌈Real.exp (c * h)⌉₊ ^ p ≤ 2 ^ p * ⌈Real.exp (c * (p + 1) * h)⌉₊ := by
  have hE : (1 : ℕ) ≤ ⌈Real.exp (c * (p + 1) * h)⌉₊ := Nat.one_le_ceil_iff.2 (Real.exp_pos _)
  rcases le_or_gt 0 h with h0 | h0
  · have h1 : (⌈Real.exp (c * h)⌉₊ : ℝ) ≤ 2 * Real.exp (c * h) := by
      have h2 := (Nat.ceil_lt_add_one (Real.exp_pos (c * h)).le).le
      have h3 := Real.one_le_exp (mul_nonneg hc.le h0)
      linarith
    have h4 : (⌈Real.exp (c * h)⌉₊ : ℝ) ^ p ≤ 2 ^ p * Real.exp (c * (p + 1) * h) := by
      refine (pow_le_pow_left₀ (Nat.cast_nonneg _) h1 p).trans ?_
      rw [mul_pow, ← Real.exp_nat_mul]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      nlinarith [mul_nonneg hc.le h0]
    have h5 : (⌈Real.exp (c * h)⌉₊ : ℝ) ^ p ≤ 2 ^ p * ⌈Real.exp (c * (p + 1) * h)⌉₊ :=
      h4.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity))
    exact_mod_cast h5
  · have h1 : ⌈Real.exp (c * h)⌉₊ ≤ 1 := by
      rw [Nat.ceil_le, Nat.cast_one, Real.exp_le_one_iff]
      exact (mul_neg_of_pos_of_neg hc h0).le
    calc ⌈Real.exp (c * h)⌉₊ ^ p ≤ 1 ^ p := Nat.pow_le_pow_left h1 p
      _ = 1 * 1 := by simp
      _ ≤ _ := Nat.mul_le_mul (Nat.one_le_two_pow) hE

theorem atSize_exp (B : Budget) (c : ℝ) (hc : 0 < c) : ∃ B' : Budget, ∀ (s : ℕ) (h : ℝ),
    B.atSize (s + ⌈Real.exp (c * h)⌉₊) ≤
      B'.atSize s * ⌈Real.exp (c * (B.power + 1) * h)⌉₊ := by
  refine ⟨⟨(B.coeff + 1) * 4 ^ B.power, B.power⟩, fun s h => ?_⟩
  simp only [Budget.atSize]
  have h1 := ceil_exp_pow c h hc B.power
  have hE : (1 : ℕ) ≤ ⌈Real.exp (c * h)⌉₊ := Nat.one_le_ceil_iff.2 (Real.exp_pos _)
  generalize ⌈Real.exp (c * (B.power + 1) * h)⌉₊ = F at *
  generalize ⌈Real.exp (c * h)⌉₊ = E at *
  have h2 : s + E + 2 ≤ (s + 2) * (2 * E) := by nlinarith
  calc (B.coeff + 1) * (s + E + 2) ^ B.power
      ≤ (B.coeff + 1) * ((s + 2) * (2 * E)) ^ B.power :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 _)
    _ = (B.coeff + 1) * (s + 2) ^ B.power * 2 ^ B.power * E ^ B.power := by
        rw [mul_pow, mul_pow]; ring
    _ ≤ (B.coeff + 1) * (s + 2) ^ B.power * 2 ^ B.power * (2 ^ B.power * F) :=
        Nat.mul_le_mul_left _ h1
    _ = (B.coeff + 1) * 4 ^ B.power * (s + 2) ^ B.power * F := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, mul_pow]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _))

/-- Deterministic approximation in time `poly * exp(O(H))`. -/
theorem fieldTime_of_calc {P : Problem I} {ok : I → Prop} {H : I → ℝ} {y : I → ℚ → ℚ} {c : ℝ}
    (hc : 0 < c) (hy : ∀ i, ok i → ∀ ε, unitError ε → |y i ε - P.Z i| ≤ ε * P.Z i)
    (h : Calc (I := {p : I × ℚ // ok p.1 ∧ unitError p.2}) (fun _ => none)
      (fun p => (detInput (P.input p.1.1) p.1.2).length + ⌈1 / p.1.2⌉₊ +
        ⌈Real.exp (c * H p.1.1)⌉₊)
      (fun p => raw (detInput (P.input p.1.1) p.1.2)) (fun p => y p.1.1 p.1.2)) :
    fieldTime P ok H := by
  obtain ⟨M, B, h⟩ := h.program
  obtain ⟨B', hB'⟩ := atSize_exp B c hc
  exact ⟨M, B', c * (B.power + 1), by positivity, fun i hi ε hε =>
    ⟨y i ε, h ⟨(i, ε), hi, hε⟩ _ [] (hB' _ _), hy i hi ε hε⟩⟩

/-- Approximation within a factor `exp(±a)`. -/
theorem polyLogApprox_of_calc {P : Problem I} {ok : I → Prop} {a : I → ℝ} {y : I → ℚ}
    (hy : ∀ i, ok i → logApprox (y i) (P.Z i) (a i))
    (h : Calc (I := {i // ok i}) (fun _ => none) (fun i => (P.input i).length)
      (fun i => raw (P.input i)) (fun i => y i)) : polyLogApprox P ok a := by
  obtain ⟨M, B, h⟩ := h.program
  exact ⟨M, B, fun i hi => ⟨y i, h ⟨i, hi⟩ _ [] le_rfl, hy i hi⟩⟩

/-- Iteration of a polynomial-time step inside an arbitrary computation. The number of
rounds and the size of the states only have to be polynomial in `sz i`, which may contain
`⌈exp (c * H)⌉` or `⌈1/ε⌉`. -/
theorem Calc.iterate_pt {I α σ : Type*} [Code α] [Code σ] {orc : I → Option Oracle}
    {sz : I → ℕ} {u : I → α} {c : I → Word} {s₀ : I → σ} {f : α → σ → σ}
    (hc : Calc orc sz u c) (h0 : Calc orc sz u s₀) (hf : PT (fun p : α × σ => f p.1 p.2))
    (hsz : ∃ B : Budget, ∀ i k, k ≤ (c i).len →
      size ((f (u i))^[k] (s₀ i)) ≤ B.atSize (sz i)) :
    Calc orc sz u (fun i => (f (u i))^[(c i).len] (s₀ i)) := by
  obtain ⟨S, hS⟩ := hsz
  have hid := Calc.refl (orc := orc) hc.size_in
  let J := {p : I × ℕ // p.2 < (c p.1).len}
  have hin : PB (fun p : J => sz p.1.1) (fun p => size (u p.1.1,
      (f (u p.1.1))^[p.1.2] (s₀ p.1.1))) := by
    refine (((PB.const 2).mul (hc.size_in.comap fun p : J => p.1.1)).add
      ((PB.budget S).add (.const 1))).mono fun p => ?_
    have := hS p.1.1 p.1.2 p.2.le
    rw [size_pair]; omega
  have hin' := Calc.refl (orc := fun p : J => orc p.1.1) hin
  suffices h : Calc orc sz u (fun i => (u i, (f (u i))^[(c i).len] (s₀ i))) from h.snd
  refine Calc.iterate (s := fun i k => (u i, (f (u i))^[k] (s₀ i)))
    (n := fun i => (c i).len) hc (fun _ => rfl) (hid.pair h0) ?_
  refine (hin'.fst.pair (hf.calc hin')).congr fun p => ?_
  simp only [iterate_succ', comp_apply]

end Forest.BitLib
