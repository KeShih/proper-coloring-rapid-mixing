import SpareOne.Gap
import SpareOne.Connectivity

/-! # Mixing with one spare color per vertex -/

open Finset ColoringFiveQuarters Endpoint.Pinning Endpoint.Forest

namespace SpareOne

variable {K S : Type*} [Fintype K] [Fintype S]

private theorem span_of_kernel {ψ : K → S → ℝ}
    (hker : ∀ r : S → ℝ, coeff ψ r = 0 → ∃ c, ∀ i, r i = c)
    (g : S → ℝ) (hg : ∑ i, g i = 0) : ∃ x, total ψ x = g := by
  obtain ⟨y, x, he, hy⟩ := exists_boundary (fun i k => ψ k i)
    (fun _ => 1) g (fun _ => zero_le_one)
  have hx : total ψ x = y := funext fun i => by simpa [coeff, total] using (hy i).symm
  let r := fun i => y i - g i
  have hr : coeff ψ r = 0 := by
    funext k
    simp only [r, coeff, mul_sub, sum_sub_distrib, Pi.zero_apply]
    exact sub_eq_zero.mpr (congrFun he k)
  obtain ⟨c, hc⟩ := hker r hr
  have hr₁ : ∑ i, y i * r i = 0 := by rw [← hx, ← pairing, hr]; simp
  have hr₂ : ∑ i, g i * r i = 0 := by simp_rw [hc, ← sum_mul, hg, zero_mul]
  have hz : ∑ i, r i ^ 2 = 0 := by
    rw [← sub_self (0 : ℝ)] -- combine the two vanishing pairings
    conv_rhs => lhs; rw [← hr₁]
    conv_rhs => rhs; rw [← hr₂]
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by dsimp [r]; ring
  refine ⟨x, hx.trans (funext fun i => sub_eq_zero.mp ?_)⟩
  exact sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg
    (fun i _ => sq_nonneg (r i))).mp hz i (mem_univ i))

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The weighted tree Poincaré inequality with a single spare color,
including every feasible pinning. Adapted from Endpoint.Pinning's
two-spare argument with a new connectivity lemma. -/
theorem tree_bound (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
    (hL : ∀ i, G.degree i + 1 ≤ (L i).card) : TreeBound G L := by
  have hW := spare_walsh G L hL
  intro s σ hσ f
  let A := pinned G L s σ
  let w := fun d : Finset V => ∑ i ∈ d, spare G L s σ i
  have hp : (0 : ℝ) < A.card := by exact_mod_cast card_pos.mpr (pinned_nonempty hσ s)
  have hsp (i) : 0 < spare G L s σ i := lt_of_lt_of_le (by norm_num) (one_le_spare hL s σ i)
  obtain ⟨n, ψ, T, c, hc, hn, hP, curv⟩ := hW s σ hσ
  have hker (r : ↥A → ℝ) (hr : coeff ψ r = 0) : ∃ c, ∀ i, r i = c := by
    classical
    let R := fun x => if hx : x ∈ A then r ⟨x, hx⟩ else 0
    have hR : (fun x : ↥A => R x.val) = r := by funext x; simp [R, x.property]
    have hflip : ∀ e ∈ inversions G L s σ, R e.1 = R e.2 := by
      intro e he
      have h := hP R (changed s e.1 e.2)
      rw [hR, hr] at h
      simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        sum_const_zero, mul_zero] at h
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg
        (fun e _ => sq_nonneg (R e.1 - R e.2))).mp h e (mem_filter.mpr ⟨he, rfl⟩)))
    refine ⟨R σ, fun x => ?_⟩
    rw [← congrFun hR x]
    exact SpareOne.constant_on_pinned hL R hflip x.property
      (mem_filter.mpr ⟨hσ, fun _ _ => rfl⟩)
  have span := span_of_kernel hker
  have ha (k) : 0 < (w ∘ c) k := sum_pos (fun i _ => hsp i) (hn k)
  let F := fun t : ↥A => f t.val
  have hm : ∑ t : ↥A, (F t - finE A f) = 0 := by
    rw [sum_coe_sort A (fun t => f t - finE A f), sum_sub_distrib, sum_const, nsmul_eq_mul,
      finE, mul_div_cancel₀ _ hp.ne', sub_self]
  have hg := gap_of_curvature ha curv span F _ hm
  have he := charge_trees (inversions G L s σ) (fun e => changed s e.1 e.2) T c
    (fun k => (hc k).1) (coeff ψ F) w (fun _ => sum_nonneg (fun i _ => (hsp i).le))
    (fun e => f e.1 - f e.2) (hP f)
  have hv : finVar A f = (∑ t : ↥A, (F t - finE A f) ^ 2) / A.card := by
    rw [sum_coe_sort A (fun t => (f t - finE A f) ^ 2)]
    simp only [finVar, finNormSq, finInner, finE, sq]
  rw [hv, ← div_div]
  apply div_le_div_of_nonneg_right _ hp.le
  exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by
    simp only [Function.comp_apply] at hg
    linarith only [hg, he])

variable [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
  (q : ℕ)

/-- Every off-diagonal tree inversion has mass 1/(2nq). -/
theorem sampler_gap (hL : ∀ i, G.degree i + 1 ≤ (L i).card)
    (hs : ∀ i, L i ⊆ range q) (hq : 0 < q) :
    HasChainGap (Ω G L) (kernel G L q) (1 / (2 * (Fintype.card V : ℝ) * q)) :=
  kernel_gap G L q hL hs hq (tree_bound G L hL)

/-- An all-times total variation guarantee, uniform over proper starts. -/
theorem sampler_mixing (hL : ∀ i, G.degree i + 1 ≤ (L i).card)
    (hs : ∀ i, L i ⊆ range q) (hq : 0 < q)
    {η : ℝ} (hη : 0 < η) {σ : V → ℕ} (hσ : σ ∈ Ω G L) {t : ℕ}
    (ht : 2 * (Fintype.card V : ℝ) * q *
       ((Fintype.card V : ℝ) * Real.log q + Real.log (1 / η)) ≤ t) :
    tvDist (Ω G L) (fun y => markovPow (Ω G L) (kernel G L q) t σ y) ≤ η := by
  refine mixing_of_chain_gap_list (by positivity) hη
    (kernel_isRevPSD G L q hs hq) (sampler_gap G L q hL hs hq) hσ ?_
  rw [one_div_one_div]
  apply le_trans _ ht
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add
  · have h : ∑ i : V, Real.log ((L i).card : ℝ) ≤ ∑ _i : V, Real.log (q : ℝ) := by
      refine sum_le_sum fun i _ => Real.log_le_log ?_ ?_
      · exact Nat.cast_pos.mpr (by have := hL i; omega)
      · exact Nat.cast_le.mpr ((card_le_card (hs i)).trans_eq (card_range q))
    rw [sum_const, card_univ, nsmul_eq_mul] at h
    have hp : 0 ≤ (Fintype.card V : ℝ) * Real.log q :=
      mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hq))
    linarith
  · exact Real.log_le_log (by positivity)
      (one_div_le_one_div_of_le hη (by linarith))

end SpareOne
