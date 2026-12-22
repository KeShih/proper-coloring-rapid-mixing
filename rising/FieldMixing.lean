import RareSites

/-!
# Worst-start single-site mixing, uniformly over all positive activities

The first interval refreshes the sites. Outside a set of small probability
the spectral estimate then needs only the relative threshold, never the
smallest entry of an input activity table.
-/

open Finset ColoringFiveQuarters Potts Potts.Loc

namespace Rising.Fields.Warm
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset ℕ}
  {β : Sym2 V → ℝ} {h : V → ℕ → ℝ} {b : ℝ} {q : ℕ}

private lemma decay {A ε : ℝ} (hA : 1 ≤ A) (hε : 0 < ε)
    {t : ℕ} (ht : A * Real.log (1 / ε) ≤ t) :
    (1 - 1 / A) ^ t ≤ ε := by
  have hA0 := one_pos.trans_le hA
  have hnon : 0 ≤ 1 - 1 / A := sub_nonneg.mpr ((div_le_one hA0).mpr hA)
  have hx : 1 - 1 / A ≤ Real.exp (-(1 / A)) := by
    linarith [Real.add_one_le_exp (-(1 / A))]
  refine (pow_le_pow_left₀ hnon hx t).trans ?_
  rw [← Real.exp_nat_mul, ← Real.le_log_iff_exp_le hε]
  rw [one_div, Real.log_inv] at ht
  rw [show (t : ℝ) * -(1 / A) = -(t : ℝ) / A by ring, div_le_iff₀ hA0]
  nlinarith

private lemma good_start {s ε D : ℝ} (hs : 0 < s) (hb : 0 < b) (hb1 : b ≤ 1)
    (hq : 0 < q) (hL : ∀ v, L v ⊆ range q)
    (hB : ∀ e ∈ G.edgeFinset, b ≤ β e ∧ β e ≤ 1)
    (hh : ∀ i, ∀ a ∈ L i, 0 < h i a ∧ h i a ≤ 1) (hε : 0 < ε)
    (hD : 1 ≤ D) (hP : ∀ f : (V → ℕ) → ℝ,
      cvar (Fintype.piFinset L) (weight G β h) f ∅ ≤
      D * ∑ i, cvar (Fintype.piFinset L) (weight G β h) f (univ.erase i))
    {t : ℕ} (ht : (Fintype.card V : ℝ) * D *
      Real.log (1 / (ε * Real.sqrt
        (b ^ G.edgeFinset.card * s ^ Fintype.card V / (q : ℝ) ^ Fintype.card V))) ≤ t)
    (x : V → ℕ) (hx : x ∈ Fintype.piFinset L) :
    distance L (weight G β h) t x ≤ ε / 2 + ∑ i, rare L h s i x := by
  classical
  have hp := weight_pos hb hB hh
  have hn : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hzero : 0 ≤ ∑ i, rare L h s i x := sum_nonneg fun i _ => rare_ge s i x
  by_cases hgood : ∀ i, ∀ a ∈ L i, s * h i a ≤ h i (x i)
  · let ρ := b ^ G.edgeFinset.card * s ^ Fintype.card V / (q : ℝ) ^ Fintype.card V
    have hρ : 0 < ρ := by unfold ρ; positivity
    have hlo := good_mass hs hb hb1 hq hL hB hh hx hgood
    let μ := normLaw (Fintype.piFinset L) (weight G β h)
    have hroot : 0 < Real.sqrt (μ x) := Real.sqrt_pos.mpr (hρ.trans_le hlo)
    have hdec := decay (one_le_mul_of_one_le_of_one_le hn hD)
      (mul_pos hε (Real.sqrt_pos.mpr hρ)) ht
    have hdec' := hdec.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlo) hε.le)
    refine (heat_tv_le hp hD hP hx t).trans (le_trans ?_ (le_add_of_nonneg_right hzero))
    rw [div_le_iff₀ hroot]
    unfold μ at *
    linarith
  · push Not at hgood
    obtain ⟨i,a,ha,hr⟩ := hgood
    have hi : rare L h s i x = 1 := by
      unfold rare
      exact if_pos ⟨a,ha,hr⟩
    have hlarge := single_le_sum (f := fun j => rare L h s j x) (fun j _ => rare_ge s j x)
      (mem_univ i)
    exact (distance_le_one hp hx t).trans (by linarith)

/-- Variance prefactor. The argument of `critD` is the number of original
edges plus the number of list entries. -/
def fieldD (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
    (q : ℕ) (b : ℝ) : ℝ :=
  critD (q+1) b (G.edgeFinset.card + ∑ i, (L i).card) * Real.exp 1

/-- Relative activity cutoff. -/
def threshold (n m q : ℕ) (b ε : ℝ) : ℝ := ε / (4 * n) * b ^ m / q

/-- The spectral part of the time, following the initial refresh interval. -/
def fieldTime (n m q : ℕ) (b ε D : ℝ) : ℝ :=
  n * D * Real.log (1 / (ε * Real.sqrt (b ^ m * threshold n m q b ε ^ n / (q : ℝ) ^ n)))

/-- Worst-start bound. At fixed q and b the two time requirements are
polynomial in the graph size and log(1/ε), uniformly over the site weights.
Any positive lower bound on the edge factors can be decreased to be below one. -/
theorem field_mixing (hq : 0 < q) (hL : ∀ v, L v ⊆ range q)
    (hne : ∀ v, (L v).Nonempty) (hb : 0 < b) (hb1 : b < 1)
    (hB : ∀ e ∈ G.edgeFinset, b ≤ β e ∧ β e ≤ 1)
    (hh : ∀ i, ∀ a ∈ L i, 0 < h i a ∧ h i a ≤ 1)
    (hs : ∀ i, ∑ e ∈ G.incidenceFinset i, (1 - β e) ≤ ∑ a ∈ L i, h i a)
    {ε : ℝ} (hε : 0 < ε) {u t : ℕ}
    (hu : (Fintype.card V : ℝ) * Real.log (4 * Fintype.card V / ε) ≤ u)
    (ht : fieldTime (Fintype.card V) G.edgeFinset.card q b ε (fieldD G L q b) ≤ t)
    {x : V → ℕ} (hx : x ∈ Fintype.piFinset L) :
    Potts.Loc.tvDist (Fintype.piFinset L) (heatPow L (weight G β h) (u+t) x)
      (normLaw (Fintype.piFinset L) (weight G β h)) ≤ ε := by
  let n : ℝ := Fintype.card V
  let m := G.edgeFinset.card
  let s := threshold (Fintype.card V) m q b ε
  let D := fieldD G L q b
  have hn : 1 ≤ n := by
    unfold n
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V)
  have hn0 := one_pos.trans_le hn
  have hs0 : 0 < s := by unfold s threshold; positivity
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le (one_le_critD (Nat.succ_pos q) hb _)
    (Real.one_le_exp one_pos.le)
  have hvar := field_variance G L β h hL hne hb hb1 hB hh hs
  have hp := weight_pos hb hB hh
  have hstart := good_start hs0 hb hb1.le hq hL hB hh hε hD hvar (t := t) ht
  have hη : 0 < ε / (4*n) := by positivity
  have hρ : 0 ≤ 1 - 1/n := sub_nonneg.mpr ((div_le_one hn0).mpr hn)
  have hu' : n * Real.log (1 / (ε / (4*n))) ≤ u := by
    rw [one_div,inv_div]
    exact hu
  have hdec := decay hn hη hu'
  have hr : (q : ℝ) * (s / b^m) = ε / (4*n) := by
    change (q : ℝ) * (ε / (4*n) * b ^ m / q / b ^ m) = _
    field_simp
  have hc := after_refresh hp (rare L h s) (hr.symm ▸ hη.le :
      0 ≤ (q : ℝ) * (s / b^m)) hρ (fun i y => rare_le s i y)
    (fun i y hy => rare_drift hs0.le hb hb1.le hL hB hh hy i) hstart u hx
  rw [Nat.add_comm]
  refine hc.trans ?_
  rw [hr]
  change ε / 2 + n * (ε / (4*n) + (1-1/n)^u) ≤ ε
  refine (add_le_add_right (mul_le_mul_of_nonneg_left
    (add_le_add_right hdec (ε / (4*n))) hn0.le) (ε / 2)).trans ?_
  apply le_of_eq
  field_simp
  ring

omit [Nonempty V] [DecidableEq V] in
/-- An explicit polynomial envelope for the variance constant. -/
theorem fieldD_bound (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
    (q : ℕ) (hb : 0 < b) (hb1 : b ≤ 1) :
    fieldD G L q b ≤
    (Real.exp (4 * (q : ℝ) / b) *
      (((G.edgeFinset.card + ∑ i, (L i).card : ℕ) : ℝ) + 1) ^ (4 * (q : ℝ) / b)) *
      Real.exp 1 := by
  unfold fieldD
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  simpa only [Nat.cast_succ,Nat.cast_add,Nat.cast_one,add_sub_cancel_right] using
    critD_le (Nat.succ_pos q) hb hb1 (G.edgeFinset.card + ∑ i, (L i).card)

#print axioms Rising.Fields.Warm.field_mixing
#print axioms Rising.Fields.Warm.fieldD_bound

end
end Rising.Fields.Warm

