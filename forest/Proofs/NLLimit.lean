import Proofs.NLList

/-! Proposition 7.2 at zero spare and at zero factors, by weakening every edge a little. -/

set_option autoImplicit false
open scoped Classical Topology
open Finset

namespace Forest.NLT
noncomputable section

variable {n q : ℕ} (A : ListModel n q)

/-- Every edge deficit is multiplied by `1 - e`. -/
def soften (e : ℝ) : ListModel n q := { A with β := fun i j => A.β i j + e * (1 - A.β i j) }

variable {A}

theorem soften_data (hA : A.data) {e : ℝ} (h0 : 0 < e) (h1 : e ≤ 1) :
    (soften A e).data ∧ ∀ i j, A.G.Adj i j → 0 < (soften A e).β i j := by
  refine ⟨⟨hA.1, fun i j hij => ?_⟩, fun i j hij => ?_⟩
  · obtain ⟨hs, hb0, hb1⟩ := hA.2 i j hij
    refine ⟨?_, ?_, ?_⟩
    · change A.β i j + e * (1 - A.β i j) = A.β j i + e * (1 - A.β j i)
      rw [hs]
    · change 0 ≤ A.β i j + e * (1 - A.β i j)
      nlinarith
    · change A.β i j + e * (1 - A.β i j) ≤ 1
      nlinarith
  · obtain ⟨-, hb0, hb1⟩ := hA.2 i j hij
    change 0 < A.β i j + e * (1 - A.β i j)
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) hb0]

theorem soften_spare (e : ℝ) (i : Fin n) :
    (soften A e).spare i = A.spare i + e * A.effective i := by
  have : (soften A e).effective i = (1 - e) * A.effective i := by
    unfold ListModel.effective
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    change 1 - (A.β i j + e * (1 - A.β i j)) = _
    ring
  unfold ListModel.spare
  rw [this]
  change A.activity i - _ = _
  ring

theorem effective_nonneg (hA : A.data) (i : Fin n) : 0 ≤ A.effective i := by
  refine sum_nonneg fun j hj => ?_
  have := (hA.2 i j (by simpa [nbr] using hj)).2.2
  linarith

theorem activity_pos (hA : A.data) (i : Fin n) : 0 < A.activity i :=
  sum_pos (fun a ha => ((hA.1 i).2 a ha).1) (hA.1 i).1

/-- Local observations and one nonlinear summand, with arbitrary index sets. -/
theorem general_case {ι : Type} [Fintype ι] [DecidableEq ι] (hA : A.valid)
    (S : ι → Finset (Fin n)) (t : ι → ℝ) (u : ι → Weight n q)
    (hS : ∀ j, ∀ i ∈ S j, A.active i) (ht : ∀ j, 0 < t j)
    (cap : ∀ i, A.active i → ∑ j with i ∈ S j, t j ≤ A.spare i)
    (hu : ∀ j x y, (∀ i ∈ S j, x i = y i) → u j x = u j y)
    (J : Finset ι) (hJ : ∀ j ∈ J, (S j).card = 1) (W : Weight n q)
    (hW : ∀ x y, 0 < A.weight x → 0 < A.weight y → |W x - W y| ≤ ∑ j ∈ J, |u j x - u j y|) :
    var A.weight (fun x => W x + ∑ j ∈ univ \ J, u j x) ≤
      ∑ j, A.price (S j) / t j * var A.weight (u j) := by
  obtain ⟨hd, hZ, hsp⟩ := hA
  have hnn : ∀ x, 0 ≤ A.weight x := by
    intro x
    refine mul_nonneg (prod_nonneg fun i _ => ?_) (prod_nonneg fun p hp => ?_)
    · split_ifs with h
      · exact ((hd.1 i).2 _ h).1.le
      · exact le_rfl
    · split_ifs
      · exact (hd.2 _ _ (mem_filter.mp hp).2.2).2.1
      · exact zero_le_one
  have hex : ∃ x, 0 < A.weight x := by
    by_contra hc
    push Not at hc
    exact absurd hZ (not_lt.mpr (sum_nonpos fun x _ => hc x))
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq
    obtain ⟨x₀, -⟩ := hex
    have : IsEmpty (Fin n) := ⟨fun i => (x₀ i).elim0⟩
    simp only [var_subsingleton hZ, mul_zero, sum_const_zero, le_refl]
  obtain ⟨W', hW'1, hW'2⟩ := extend_lip J u (fun x => 0 < A.weight x) hex W hW
  rw [var_congr (g := fun x => W' x + ∑ j ∈ univ \ J, u j x) fun x hx => by
    rw [hW'1 x (lt_of_le_of_ne (hnn x) (Ne.symm hx))]]
  have hK : ∀ x, ContinuousAt (fun e => (soften A e).weight x) 0 := by
    intro x
    have hp : ∀ p ∈ edges A.G, ContinuousAt (fun e : ℝ =>
        if x p.1 = x p.2 then A.β p.1 p.2 + e * (1 - A.β p.1 p.2) else 1) 0 := by
      intro p _
      split_ifs <;> fun_prop
    exact (continuousAt_const (y := ∏ i, if x i ∈ A.palette i then A.h i (x i) else 0)).mul
      (tendsto_finsetProd _ hp)
  have h0 : (soften A 0).weight = A.weight := by
    funext x
    simp [ListModel.weight, soften]
  have hZ0 : mass (soften A 0).weight ≠ 0 := by rw [h0]; exact hZ.ne'
  have hc : ∀ f, Filter.Tendsto (fun e => var (soften A e).weight f) (𝓝[>] 0)
      (𝓝 (var A.weight f)) := by
    intro f
    have := (var_continuousAt hK hZ0 f).tendsto
    rw [h0] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hm : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < mass (soften A e).weight := by
    have : ContinuousAt (fun e => mass (soften A e).weight) 0 := tendsto_finsetSum _ fun x _ => hK x
    refine (this.eventually (lt_mem_nhds ?_)).filter_mono nhdsWithin_le_nhds
    change 0 < mass (soften A 0).weight
    rw [h0]; exact hZ
  refine le_of_tendsto_of_tendsto (hc _)
    (tendsto_finsetSum _ fun j _ => (hc (u j)).const_mul (A.price (S j) / t j)) ?_
  have hsmall : ∀ᶠ e in 𝓝[>] (0 : ℝ), e ∈ Set.Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT one_pos
  filter_upwards [hm, hsmall] with e he h01
  obtain ⟨hd', hβ'⟩ := soften_data hd h01.1 h01.2
  refine positive_case (A := soften A e) hd' hq he hβ' ?_ S t u hS ht ?_ hu J hJ W' hW'2
  · intro i hi
    rw [soften_spare]
    have h1 := hsp i hi
    have h2 := effective_nonneg hd i
    have h3 := activity_pos hd i
    have h4 : A.spare i = A.activity i - A.effective i := rfl
    rcases h1.eq_or_lt with h | h
    · have : A.effective i = A.activity i := by linarith
      rw [← h, this, zero_add]
      exact mul_pos h01.1 h3
    · have := mul_nonneg h01.1.le h2
      linarith
  · intro i hi
    rw [soften_spare]
    have := mul_nonneg h01.1.le (effective_nonneg hd i)
    linarith [cap i hi]

end
end Forest.NLT
