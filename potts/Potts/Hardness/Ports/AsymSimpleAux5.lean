import Potts.Hardness.Ports.AsymSimpleAux4

/-! # Simplicity under the regular tilt, part 5: the upper type bound `typeSum_le`

The core type bound of 01 (3), upper half, for any finite alphabet `ι` and any nonnegative
table `T`: the `T`-weight of the triples `(σ, X, Y)` whose empirical table satisfies `P` is
at most `(nΔ)! · C n^k · e^{n c}` when `Φ_T ≤ c` on the allowed tables satisfying `P`.
-/

open Finset Filter Topology
open scoped Classical

namespace Potts.Hardness.Ports.AsymSimple

open Potts.Hardness Potts.Hardness.Ports

noncomputable section

variable {ι : Type*} [Fintype ι] {n d : ℕ}

/-- **Upper count bound for a realized type**: all triples with joint count `N`, summed over
the assignments. -/
theorem count_upper (hn : 0 < n) (N : ι → ι → ℕ) (X₀ Y₀ : Fin n → ι) (σ₀ : Cfg n (d + 1))
    (h₀ : ∀ a b, Ncnt σ₀ X₀ Y₀ a b = N a b) :
    ∑ X : Fin n → ι, ∑ Y : Fin n → ι,
      (#{σ : Cfg n (d + 1) | ∀ a b, Ncnt σ X Y a b = N a b} : ℝ) ≤
    ((n * (d + 1)).factorial : ℝ) * (∏ b, (Real.exp 1 * (colC N b + 1))) *
      Real.exp (entExp n d N) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hΔ : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  set k : ι → ℕ := fun a => #{v | X₀ v = a} with hk
  set l : ι → ℕ := fun b => #{w | Y₀ w = b} with hl
  have hRk : ∀ a, rowR N a = (k a : ℝ) * ((d : ℝ) + 1) := by
    intro a
    have h := Ncnt_row σ₀ X₀ Y₀ a
    simp only [h₀] at h
    unfold rowR
    rw [← Nat.cast_sum, h]; push_cast; rfl
  have hCl : ∀ b, colC N b = (l b : ℝ) * ((d : ℝ) + 1) := by
    intro b
    have h := Ncnt_col σ₀ X₀ Y₀ b
    simp only [h₀] at h
    unfold colC
    rw [← Nat.cast_sum, h]; push_cast; rfl
  set M : ℝ := (∏ b, ((l b * (d + 1)).factorial : ℝ)) *
    Real.exp (-∑ a, ∑ b, plog (N a b) (rowR N a)) with hM
  have hM0 : 0 ≤ M := by positivity
  -- step 1: each pair `(X, Y)` contributes at most `M`, and only with the right class sizes
  have hstep : ∀ X Y : Fin n → ι,
      (#{σ : Cfg n (d + 1) | ∀ a b, Ncnt σ X Y a b = N a b} : ℝ) ≤
        if (∀ a, #{v | X v = a} = k a) ∧ (∀ b, #{w | Y w = b} = l b) then M else 0 := by
    intro X Y
    rcases (univ.filter fun σ : Cfg n (d + 1) => ∀ a b, Ncnt σ X Y a b = N a b).eq_empty_or_nonempty
      with hE | ⟨σ₁, hσ₁⟩
    · rw [hE]; simp only [Finset.card_empty, CharP.cast_eq_zero]; split_ifs <;> simp [hM0]
    have hσ₁' := (Finset.mem_filter.1 hσ₁).2
    have hX : ∀ a, #{v | X v = a} = k a := by
      intro a
      have h1 := Ncnt_row σ₁ X Y a
      have h2 := Ncnt_row σ₀ X₀ Y₀ a
      simp only [hσ₁', h₀] at h1 h2
      exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos d) (h1.symm.trans h2)
    have hY : ∀ b, #{w | Y w = b} = l b := by
      intro b
      have h1 := Ncnt_col σ₁ X Y b
      have h2 := Ncnt_col σ₀ X₀ Y₀ b
      simp only [hσ₁', h₀] at h1 h2
      exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos d) (h1.symm.trans h2)
    rw [if_pos ⟨hX, hY⟩]
    have h := card_sigma_le (d := d) X Y N
    simp only [hY] at h
    exact h
  -- step 2: sum over the assignments
  have hrowsum : ∀ X : Fin n → ι, ∑ Y : Fin n → ι,
      (if (∀ a, #{v | X v = a} = k a) ∧ (∀ b, #{w | Y w = b} = l b) then M else 0) =
      if (∀ a, #{v | X v = a} = k a) then
        (#{Y : Fin n → ι | ∀ b, #{w | Y w = b} = l b} : ℝ) * M else 0 := by
    intro X
    by_cases hA : ∀ a, #{v | X v = a} = k a
    · simp only [ite_and, if_pos hA]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    · simp only [ite_and, if_neg hA, Finset.sum_const_zero]
  have hsum : ∑ X : Fin n → ι, ∑ Y : Fin n → ι,
      (if (∀ a, #{v | X v = a} = k a) ∧ (∀ b, #{w | Y w = b} = l b) then M else 0) =
      (#{X : Fin n → ι | ∀ a, #{v | X v = a} = k a} : ℝ) *
        ((#{Y : Fin n → ι | ∀ b, #{w | Y w = b} = l b} : ℝ) * M) := by
    rw [Finset.sum_congr rfl fun X _ => hrowsum X, Finset.sum_ite, Finset.sum_const_zero,
      add_zero, Finset.sum_const, nsmul_eq_mul]
  -- step 3: the multinomial bound on the right coset sizes
  have hsuml : ∑ b, l b * (d + 1) = n * (d + 1) := by
    rw [← Finset.sum_mul]
    congr 1
    have := sum_card_fiber (ι := ι) Y₀
    simpa [hl, Fintype.card_fin] using this
  have hmult := multinom_lower (fun b => l b * (d + 1))
  simp only [hsuml] at hmult
  push_cast at hmult
  have hX := card_X_le (ι := ι) (n := n) k
  have hY := card_X_le (ι := ι) (n := n) l
  have e1 : ∀ a, rowR N a / ((d : ℝ) + 1) = (k a : ℝ) := fun a => by
    rw [hRk]; field_simp
  have e2 : ∀ b, colC N b / ((d : ℝ) + 1) = (l b : ℝ) := fun b => by
    rw [hCl]; field_simp
  have hent : entExp n d N = -(∑ a, plog (k a) n) - ∑ b, plog (l b) n -
      ∑ a, ∑ b, plog (N a b) (rowR N a) +
      ∑ b, plog ((l b : ℝ) * ((d : ℝ) + 1)) ((n : ℝ) * ((d : ℝ) + 1)) := by
    unfold entExp
    simp only [e1, e2]
    simp only [hCl]
  calc ∑ X : Fin n → ι, ∑ Y : Fin n → ι,
        (#{σ : Cfg n (d + 1) | ∀ a b, Ncnt σ X Y a b = N a b} : ℝ)
      ≤ ∑ X : Fin n → ι, ∑ Y : Fin n → ι,
        (if (∀ a, #{v | X v = a} = k a) ∧ (∀ b, #{w | Y w = b} = l b) then M else 0) :=
        Finset.sum_le_sum fun X _ => Finset.sum_le_sum fun Y _ => hstep X Y
    _ = _ := hsum
    _ ≤ Real.exp (-∑ a, plog (k a) n) * (Real.exp (-∑ b, plog (l b) n) * M) := by
        gcongr
    _ ≤ Real.exp (-∑ a, plog (k a) n) * (Real.exp (-∑ b, plog (l b) n) *
          ((((n * (d + 1)).factorial : ℝ) * (∏ b, (Real.exp 1 * ((l b : ℝ) * ((d : ℝ) + 1) + 1))) *
            Real.exp (∑ b, plog ((l b : ℝ) * ((d : ℝ) + 1)) ((n : ℝ) * ((d : ℝ) + 1)))) *
          Real.exp (-∑ a, ∑ b, plog (N a b) (rowR N a)))) := by
        rw [hM]
        gcongr
    _ = ((n * (d + 1)).factorial : ℝ) * (∏ b, (Real.exp 1 * (colC N b + 1))) *
          Real.exp (entExp n d N) := by
        simp only [hCl]
        rw [hent]
        rw [show -(∑ a, plog (k a) n) - ∑ b, plog (l b) n - ∑ a, ∑ b, plog (N a b) (rowR N a) +
            ∑ b, plog ((l b : ℝ) * ((d : ℝ) + 1)) ((n : ℝ) * ((d : ℝ) + 1)) =
            (-∑ a, plog (k a) n) + ((-∑ b, plog (l b) n) +
              (∑ b, plog ((l b : ℝ) * ((d : ℝ) + 1)) ((n : ℝ) * ((d : ℝ) + 1)) +
                -∑ a, ∑ b, plog (N a b) (rowR N a))) by ring]
        rw [Real.exp_add, Real.exp_add, Real.exp_add]
        ring

/-- **Core type bound** (01 (3), upper half). -/
theorem typeSum_le (T : ι → ι → ℝ) (hT : ∀ i j, 0 ≤ T i j) (d : ℕ)
    (P : (ι → ι → ℝ) → Prop) (c : ℝ)
    (hc : ∀ Q, Allowed T Q → P Q → Phi T Q d ≤ c) :
    ∃ C : ℝ, ∃ k : ℕ, ∀ n : ℕ, 0 < n →
      ∑ σ : Cfg n (d + 1), ∑ X : Fin n → ι, ∑ Y : Fin n → ι,
        (if P (edgeTable σ X Y) then ∏ s, T (X s.1) (Y (σ s).1) else 0) ≤
      ((n * (d + 1)).factorial : ℝ) * (C * (n : ℝ) ^ k) * Real.exp (n * c) := by
  set K := Fintype.card ι * Fintype.card ι + Fintype.card ι with hKdef
  refine ⟨Real.exp 1 ^ Fintype.card ι * ((d : ℝ) + 2) ^ K, K, fun n hn => ?_⟩
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set L : ℕ := n * (d + 1) with hLdef
  set 𝒩 : Finset (ι → ι → ℕ) :=
    Fintype.piFinset fun _ : ι => Fintype.piFinset fun _ : ι => range (L + 1) with h𝒩
  set g : (ι → ι → ℕ) → ℝ := fun N =>
    if P (tTab n d N) then ∏ a, ∏ b, T a b ^ N a b else 0 with hg
  have hmem : ∀ (σ : Cfg n (d + 1)) (X Y : Fin n → ι), Ncnt σ X Y ∈ 𝒩 := by
    intro σ X Y
    simp only [h𝒩, Fintype.mem_piFinset, Finset.mem_range]
    intro a b
    exact Nat.lt_succ_of_le (Ncnt_le σ X Y a b)
  have hterm : ∀ (σ : Cfg n (d + 1)) (X Y : Fin n → ι),
      (if P (edgeTable σ X Y) then ∏ s, T (X s.1) (Y (σ s).1) else 0) = g (Ncnt σ X Y) := by
    intro σ X Y
    rw [hg, prod_T_eq]
    rfl
  -- regroup by the joint count
  have hregroup : ∑ σ : Cfg n (d + 1), ∑ X : Fin n → ι, ∑ Y : Fin n → ι,
      (if P (edgeTable σ X Y) then ∏ s, T (X s.1) (Y (σ s).1) else 0) =
      ∑ N ∈ 𝒩, g N * ∑ X : Fin n → ι, ∑ Y : Fin n → ι,
        (#{σ : Cfg n (d + 1) | ∀ a b, Ncnt σ X Y a b = N a b} : ℝ) := by
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun X _ => Finset.sum_comm).trans ?_
    have hXY : ∀ X Y : Fin n → ι, ∑ σ : Cfg n (d + 1), g (Ncnt σ X Y) =
        ∑ N ∈ 𝒩, g N * (#{σ : Cfg n (d + 1) | ∀ a b, Ncnt σ X Y a b = N a b} : ℝ) := by
      intro X Y
      rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := 𝒩) (g := fun σ => Ncnt σ X Y)
        (fun σ _ => hmem σ X Y)]
      refine Finset.sum_congr rfl fun N _ => ?_
      rw [Finset.sum_congr rfl fun σ hσ => by rw [(Finset.mem_filter.1 hσ).2],
        Finset.sum_const, nsmul_eq_mul, mul_comm]
      congr 2
      congr 1
      ext σ; simp [funext_iff]
    simp_rw [hXY]
    refine (Finset.sum_congr rfl fun X _ => Finset.sum_comm).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun N _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun X _ => ?_
    rw [Finset.mul_sum]
  rw [hregroup]
  -- bound each type
  have hbound : ∀ N ∈ 𝒩, g N * ∑ X : Fin n → ι, ∑ Y : Fin n → ι,
      (#{σ : Cfg n (d + 1) | ∀ a b, Ncnt σ X Y a b = N a b} : ℝ) ≤
      (L.factorial : ℝ) * (Real.exp 1 * ((L : ℝ) + 1)) ^ Fintype.card ι * Real.exp (n * c) := by
    intro N _
    have hR0 : 0 ≤ (L.factorial : ℝ) * (Real.exp 1 * ((L : ℝ) + 1)) ^ Fintype.card ι *
        Real.exp (n * c) := by positivity
    by_cases hreal : ∃ (X₀ Y₀ : Fin n → ι) (σ₀ : Cfg n (d + 1)), ∀ a b, Ncnt σ₀ X₀ Y₀ a b = N a b
    swap
    · push Not at hreal
      have h0 : ∀ X Y : Fin n → ι,
          (#{σ : Cfg n (d + 1) | ∀ a b, Ncnt σ X Y a b = N a b} : ℝ) = 0 := by
        intro X Y
        rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro σ _ h
        obtain ⟨a, b, hab⟩ := hreal X Y σ
        exact hab (h a b)
      simp [h0, hR0]
    obtain ⟨X₀, Y₀, σ₀, h₀⟩ := hreal
    by_cases hgN : g N = 0
    · rw [hgN, zero_mul]; exact hR0
    have hP : P (tTab n d N) := by
      by_contra hP; exact hgN (by rw [hg]; simp [hP])
    have hprod : ∏ a, ∏ b, T a b ^ N a b ≠ 0 := by
      intro h0; exact hgN (by rw [hg]; simp [hP, h0])
    have hsupp : ∀ a b, 0 < N a b → 0 < T a b := by
      intro a b hN
      rcases (hT a b).eq_or_lt with h | h
      · exfalso; apply hprod
        apply Finset.prod_eq_zero (mem_univ a)
        apply Finset.prod_eq_zero (mem_univ b)
        rw [← h]; exact zero_pow hN.ne'
      · exact h
    have hgval : g N = Real.exp (∑ a, ∑ b, (N a b : ℝ) * Real.log (T a b)) := by
      rw [hg]; simp only [hP, if_true]
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun a _ => ?_
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun b _ => ?_
      rcases Nat.eq_zero_or_pos (N a b) with h | h
      · simp [h]
      · rw [Real.exp_nat_mul, Real.exp_log (hsupp a b h)]
    have htot : ∑ a, ∑ b, N a b = L := by
      have := Ncnt_total σ₀ X₀ Y₀
      simp only [h₀] at this
      exact this
    have hallowed : Allowed T (tTab n d N) := by
      refine ⟨fun a b => by unfold tTab; positivity, ?_, fun a b h => hsupp a b ?_⟩
      · unfold tTab
        rw [show (∑ a, ∑ b, (N a b : ℝ) / ((n : ℝ) * ((d + 1 : ℕ) : ℝ))) =
            (∑ a, ∑ b, (N a b : ℝ)) / ((n : ℝ) * ((d + 1 : ℕ) : ℝ)) by simp_rw [Finset.sum_div]]
        rw [div_eq_one_iff_eq (by positivity)]
        have : (∑ a, ∑ b, (N a b : ℝ)) = (L : ℝ) := by rw [← htot]; push_cast; rfl
        rw [this, hLdef]; push_cast; ring
      · unfold tTab at h
        have : (0 : ℝ) < N a b := by
          by_contra h'
          push Not at h'
          have : (N a b : ℝ) = 0 := le_antisymm h' (Nat.cast_nonneg _)
          rw [this, zero_div] at h; exact lt_irrefl _ h
        exact_mod_cast this
    have hPhi := hc _ hallowed hP
    have hcount := count_upper hn N X₀ Y₀ σ₀ h₀
    have hcol : ∀ b, colC N b ≤ L := by
      intro b
      have h1 : colC N b ≤ ∑ a, rowR N a := by
        unfold colC rowR
        exact Finset.sum_le_sum fun a _ =>
          Finset.single_le_sum (f := fun b => (N a b : ℝ)) (fun _ _ => Nat.cast_nonneg _)
            (mem_univ b)
      have h2 : ∑ a, rowR N a = (L : ℝ) := by
        unfold rowR; rw [← htot]; push_cast; rfl
      linarith
    have hpoly : ∏ b, (Real.exp 1 * (colC N b + 1)) ≤
        (Real.exp 1 * ((L : ℝ) + 1)) ^ Fintype.card ι := by
      rw [← Finset.card_univ, ← Finset.prod_const]
      refine Finset.prod_le_prod (fun b _ => ?_) fun b _ => ?_
      · have : 0 ≤ colC N b := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
        positivity
      · have := hcol b
        gcongr
    have hident := entExp_eq (d := d) hn T N
    calc g N * ∑ X : Fin n → ι, ∑ Y : Fin n → ι,
          (#{σ : Cfg n (d + 1) | ∀ a b, Ncnt σ X Y a b = N a b} : ℝ)
        ≤ g N * (((n * (d + 1)).factorial : ℝ) * (∏ b, (Real.exp 1 * (colC N b + 1))) *
            Real.exp (entExp n d N)) :=
          mul_le_mul_of_nonneg_left hcount (by rw [hgval]; positivity)
      _ = (L.factorial : ℝ) * (∏ b, (Real.exp 1 * (colC N b + 1))) *
            Real.exp (n * Phi T (tTab n d N) d) := by
          rw [hgval, ← hident, Real.exp_add]; ring
      _ ≤ (L.factorial : ℝ) * (Real.exp 1 * ((L : ℝ) + 1)) ^ Fintype.card ι *
            Real.exp (n * c) := by
          gcongr
  calc ∑ N ∈ 𝒩, g N * ∑ X : Fin n → ι, ∑ Y : Fin n → ι,
        (#{σ : Cfg n (d + 1) | ∀ a b, Ncnt σ X Y a b = N a b} : ℝ)
      ≤ ∑ _N ∈ 𝒩, (L.factorial : ℝ) * (Real.exp 1 * ((L : ℝ) + 1)) ^ Fintype.card ι *
          Real.exp (n * c) := Finset.sum_le_sum hbound
    _ = (#𝒩 : ℝ) * ((L.factorial : ℝ) * (Real.exp 1 * ((L : ℝ) + 1)) ^ Fintype.card ι *
          Real.exp (n * c)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = ((L : ℝ) + 1) ^ (Fintype.card ι * Fintype.card ι) *
          ((L.factorial : ℝ) * (Real.exp 1 * ((L : ℝ) + 1)) ^ Fintype.card ι *
            Real.exp (n * c)) := by
        congr 1
        rw [h𝒩, Fintype.card_piFinset]
        simp only [Fintype.card_piFinset, Finset.card_range, Finset.prod_const,
          Finset.card_univ]
        push_cast
        rw [← pow_mul]
    _ ≤ ((n * (d + 1)).factorial : ℝ) *
          (Real.exp 1 ^ Fintype.card ι * ((d : ℝ) + 2) ^ K * (n : ℝ) ^ K) *
          Real.exp (n * c) := by
        have hL1 : (L : ℝ) + 1 ≤ ((d : ℝ) + 2) * n := by
          rw [hLdef]; push_cast
          have : (1 : ℝ) ≤ n := by exact_mod_cast hn
          nlinarith
        have hpow : ((L : ℝ) + 1) ^ (Fintype.card ι * Fintype.card ι) *
            ((L : ℝ) + 1) ^ Fintype.card ι ≤ ((d : ℝ) + 2) ^ K * (n : ℝ) ^ K := by
          rw [← pow_add, ← hKdef, ← mul_pow]
          exact pow_le_pow_left₀ (by positivity) hL1 K
        rw [mul_pow]
        have hE : 0 ≤ Real.exp 1 ^ Fintype.card ι * (L.factorial : ℝ) * Real.exp (n * c) := by
          positivity
        calc ((L : ℝ) + 1) ^ (Fintype.card ι * Fintype.card ι) *
              ((L.factorial : ℝ) * (Real.exp 1 ^ Fintype.card ι *
                ((L : ℝ) + 1) ^ Fintype.card ι) * Real.exp (n * c))
            = (((L : ℝ) + 1) ^ (Fintype.card ι * Fintype.card ι) *
                ((L : ℝ) + 1) ^ Fintype.card ι) *
              (Real.exp 1 ^ Fintype.card ι * (L.factorial : ℝ) * Real.exp (n * c)) := by ring
          _ ≤ (((d : ℝ) + 2) ^ K * (n : ℝ) ^ K) *
              (Real.exp 1 ^ Fintype.card ι * (L.factorial : ℝ) * Real.exp (n * c)) :=
            mul_le_mul_of_nonneg_right hpow hE
          _ = _ := by rw [hLdef]; ring

end

end Potts.Hardness.Ports.AsymSimple
