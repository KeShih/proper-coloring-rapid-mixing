import Endpoint.External.JointSupportContract
import ColoringFiveQuarters.StarOperators

/-! # Comparison with the original law

For a symmetric stochastic kernel `K` and a stationary step `(X, X')`,
`‖ν K - ν‖₁ ≤ 2 √(E (f(X) - f(X'))²)` (`symm_comparison`, using `E f² = 1`).

* At a singleton the squared difference averages to `2 D_s(f)`
  (`heat_energy`), and killing adds `ν(A_s < θ_s)` (`killedHeat_error`).
* At an island update subtract the common conditional mean given the island's
  exterior at both endpoints; detailed balance (`islandPart_symm`) and the
  rate bound (`islandPart_row`) give `E(f(X) - f(X'))² ≤ 4 D_isl`
  (`update_energy`).
* Substochastic kernels contract `‖·‖₁`, so the one-step errors at `ν` add:
  `‖m_T - ν‖₁ ≤ T (Σ_s (2√(2D_s) + ν(A_s < a_s q)) + 4 √D_isl)` (`rounds_error`).
-/

open Finset ColoringFiveQuarters

namespace Endpoint.External.JointSupport

noncomputable section

variable {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W} [DecidableRel G.Adj]
  {q : ℕ}

omit [DecidableEq W] in
/-- The available colours at `s` depend only on the colours off `s`. -/
private theorem avail_off {s : W} {x y : W → ℕ} (h : ∀ v, v ≠ s → y v = x v) :
    avail G (unifList q) y s = avail G (unifList q) x s := by
  unfold avail
  refine Finset.filter_congr fun c _ => ?_
  constructor <;> intro hc u hu
  · rw [← h u (G.ne_of_adj hu).symm]; exact hc u hu
  · rw [h u (G.ne_of_adj hu).symm]; exact hc u hu

/-- Sums against the heat bath are averages over the available colours. -/
private theorem heat_sum (s : W) (x : St G q) (g : (W → ℕ) → ℝ) :
    ∑ y, heat G q s x y * g y.1 =
      ∑ c ∈ avail G (unifList q) x.1 s, pInv G (unifList q) x.1 s * g (recolor x.1 s c) := by
  unfold heat
  have e : ∀ z : St G q, (if ∀ v, v ≠ s → z.1 v = x.1 v then 1 / (palette G q x.1 s : ℝ)
      else 0) * g z.1 =
      if ∀ v, v ≠ s → z.1 v = x.1 v then pInv G (unifList q) x.1 s * g z.1 else 0 := by
    intro z
    split_ifs
    · rfl
    · exact zero_mul _
  simp_rw [e]
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun c hc => (⟨recolor x.1 s c, recolor_mem_Ω x.2 hc⟩ : St G q))
    ?_ ?_ ?_ ?_
  · intro c hc
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun v hv => ?_⟩
    simp [recolor, Function.update, hv]
  · intro c1 h1 c2 h2 heq
    have := congrArg (fun y : St G q => y.1 s) heq
    simpa [recolor] using this
  · intro y hy
    rw [Finset.mem_filter] at hy
    refine ⟨y.1 s, ?_, ?_⟩
    · rw [← avail_off hy.2]
      exact self_mem_avail y.2 s
    · apply Subtype.ext
      funext v
      by_cases hv : v = s
      · subst hv; simp [recolor]
      · simp [recolor, Function.update, hv, hy.2 v hv]
  · intro c hc
    rfl

/-- At a singleton the mean squared difference of a heat-bath step is `2 D_s(f)`. -/
theorem heat_energy (f : (W → ℕ) → ℝ) (s : W) :
    (∑ x : St G q, ∑ y, heat G q s x y * (f x.1 - f y.1) ^ 2) / (Ω G (unifList q)).card =
      2 * siteEnergy G q f s := by
  unfold siteEnergy
  rw [← sum_pair_diff_eq_two_Qv_normSq]
  unfold finE
  congr 1
  rw [← Finset.sum_coe_sort (Ω G (unifList q))]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact heat_sum s x (fun y => (f x.1 - f y) ^ 2)

/-- The comparison of `symm_comparison`, at `ν`. -/
private theorem nu_comparison {K : St G q → St G q → ℝ} (hK0 : ∀ x y, 0 ≤ K x y)
    (hrow : ∀ x, ∑ y, K x y = 1) (hsymm : ∀ x y, K x y = K y x)
    {f : (W → ℕ) → ℝ} (hf : finNormSq (Ω G (unifList q)) f = 1) :
    tvNorm (fun y => push (nu G q f) K y - nu G q f y) ≤
      2 * Real.sqrt ((∑ x : St G q, ∑ y, K x y * (f x.1 - f y.1) ^ 2) /
        (Ω G (unifList q)).card) := by
  have hcard : (Fintype.card (St G q) : ℝ) = ((Ω G (unifList q)).card : ℝ) := by
    rw [Fintype.card_coe]
  have hf' : (∑ x : St G q, f x.1 ^ 2) / (Fintype.card (St G q) : ℝ) = 1 := by
    rw [hcard, ← hf]
    unfold finNormSq finInner finE
    congr 1
    rw [Finset.sum_coe_sort (Ω G (unifList q)) (fun x => f x ^ 2)]
    exact Finset.sum_congr rfl fun x _ => sq (f x)
  have h := symm_comparison hK0 hrow hsymm (fun x : St G q => f x.1) hf'
  rw [hcard] at h
  exact h

/-- The heat bath moves `ν` by at most `2 √(2 D_s(f))`. -/
theorem heat_error {f : (W → ℕ) → ℝ} (hf : finNormSq (Ω G (unifList q)) f = 1) (s : W) :
    tvNorm (fun y => push (nu G q f) (heat G q s) y - nu G q f y) ≤
      2 * Real.sqrt (2 * siteEnergy G q f s) := by
  refine (nu_comparison (heat_nonneg s) (heat_row s) (heat_symm s) hf).trans (le_of_eq ?_)
  rw [heat_energy]

/-- Killing adds at most `ν(A_s < θ)`. -/
theorem killedHeat_error {f : (W → ℕ) → ℝ} (hf : finNormSq (Ω G (unifList q)) f = 1)
    (θ : W → ℝ) (s : W) :
    tvNorm (fun y => push (nu G q f) (killedHeat G q (θ s) s) y - nu G q f y) ≤
      2 * Real.sqrt (2 * siteEnergy G q f s) + failMass G q f θ s := by
  have h := killed_comparison (heat G q s) (heat_nonneg s) (heat_row s)
    (fun x : St G q => θ s ≤ (palette G q x.1 s : ℝ)) (nu G q f) (nu_nonneg f)
  have hk : killedHeat G q (θ s) s =
      fun x y => if θ s ≤ (palette G q x.1 s : ℝ) then heat G q s x y else 0 := rfl
  rw [hk]
  refine h.trans (add_le_add (heat_error hf s) (le_of_eq ?_))
  unfold failMass
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext x
  simp [not_le]

/-- The error of a killed sweep over all singletons, once, in any floors. -/
theorem sweep_error (D : Data G q) {f : (W → ℕ) → ℝ} (hf : finNormSq (Ω G (unifList q)) f = 1)
    (θ : W → ℝ) :
    tvNorm (fun y => push (nu G q f) (sweep G q θ (order D)) y - nu G q f y) ≤
      ∑ s ∈ D.F.S, (2 * Real.sqrt (2 * siteEnergy G q f s) + failMass G q f θ s) := by
  unfold sweep
  refine (tv_chain_le _ ?_ _).trans ?_
  · intro K hK
    rw [List.mem_map] at hK
    obtain ⟨s, _, rfl⟩ := hK
    exact killedHeat_subMarkov _ _
  rw [List.map_map]
  unfold order
  rw [← Finset.sum_map_toList]
  exact List.sum_le_sum fun s _ => killedHeat_error hf θ s

private theorem Z0_nonneg' (D : Data G q) : 0 ≤ Z0 D := by
  unfold Z0
  have hs := (sigma_spec D).1
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  exact mul_nonneg (Nat.cast_nonneg _) (by nlinarith)

private theorem islandPart_nonneg' (D : Data G q) (a b : ℕ) (i : Fin D.F.N) (x y : St G q) :
    0 ≤ islandPart D a b i x y := by
  unfold islandPart
  have hs := (sigma_spec D).1
  refine div_nonneg (add_nonneg ?_ ?_) (Z0_nonneg' D)
  · split_ifs
    · exact condLaw_nonneg _ _ _
    · exact le_rfl
  · exact mul_nonneg (mul_nonneg hs.le (by positivity)) (redrawB_nonneg D a b i x y)

/-- One island: the mean squared difference is at most four centered squares. -/
private theorem island_energy (D : Data G q) (a b : ℕ) (i : Fin D.F.N) (f : (W → ℕ) → ℝ) :
    ∑ x : St G q, ∑ y, islandPart D a b i x y * (f x.1 - f y.1) ^ 2 ≤
      4 * ∑ x : St G q, (f x.1 - Order.project G (unifList q) (D.F.Y i) f x.1) ^ 2 := by
  have hP0 : ∀ x y, 0 ≤ islandPart D a b i x y := islandPart_nonneg' D a b i
  have hrow : ∀ x, ∑ y, islandPart D a b i x y ≤ 1 := fun x => (islandPart_row D a b i x).2
  have hsymm : ∀ x y, islandPart D a b i x y = islandPart D a b i y x := islandPart_symm D a b i
  let h : St G q → ℝ := fun x => (f x.1 - Order.project G (unifList q) (D.F.Y i) f x.1) ^ 2
  have hh0 : ∀ x, 0 ≤ h x := fun x => sq_nonneg _
  have hpt : ∀ x y, islandPart D a b i x y * (f x.1 - f y.1) ^ 2 ≤
      2 * (islandPart D a b i x y * h x) + 2 * (islandPart D a b i x y * h y) := by
    intro x y
    by_cases hxy : islandPart D a b i x y = 0
    · rw [hxy]; simp
    · have hfr := islandPart_frozen D a b i hxy
      have hproj : Order.project G (unifList q) (D.F.Y i) f y.1 =
          Order.project G (unifList q) (D.F.Y i) f x.1 :=
        Order.project_eq G (unifList q) (D.F.Y i) f fun v hv => hfr v hv
      have key : (f x.1 - f y.1) ^ 2 ≤ 2 * h x + 2 * h y := by
        simp only [h, hproj]
        nlinarith [sq_nonneg ((f x.1 - Order.project G (unifList q) (D.F.Y i) f x.1) +
          (f y.1 - Order.project G (unifList q) (D.F.Y i) f x.1))]
      nlinarith [hP0 x y]
  have h1 : ∑ x, ∑ y, islandPart D a b i x y * h x ≤ ∑ x, h x := by
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← Finset.sum_mul]
    calc (∑ y, islandPart D a b i x y) * h x ≤ 1 * h x :=
          mul_le_mul_of_nonneg_right (hrow x) (hh0 x)
      _ = h x := one_mul _
  have h2 : ∑ x, ∑ y, islandPart D a b i x y * h y ≤ ∑ x, h x := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [← Finset.sum_mul]
    have he : ∑ x, islandPart D a b i x y = ∑ x, islandPart D a b i y x :=
      Finset.sum_congr rfl fun x _ => hsymm x y
    rw [he]
    calc (∑ x, islandPart D a b i y x) * h y ≤ 1 * h y :=
          mul_le_mul_of_nonneg_right (hrow y) (hh0 y)
      _ = h y := one_mul _
  calc ∑ x, ∑ y, islandPart D a b i x y * (f x.1 - f y.1) ^ 2
      ≤ ∑ x, ∑ y, (2 * (islandPart D a b i x y * h x) + 2 * (islandPart D a b i x y * h y)) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hpt x y
    _ = 2 * ∑ x, ∑ y, islandPart D a b i x y * h x +
          2 * ∑ x, ∑ y, islandPart D a b i x y * h y := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ 4 * ∑ x, h x := by linarith

/-- At an island update the mean squared difference is at most `4 D_isl`. -/
theorem update_energy (D : Data G q) (a b : ℕ) (f : (W → ℕ) → ℝ) :
    (∑ x : St G q, ∑ y, update D a b x y * (f x.1 - f y.1) ^ 2) / (Ω G (unifList q)).card ≤
      4 * islandEnergy D f := by
  have hsplit : ∀ x y : St G q, update D a b x y * (f x.1 - f y.1) ^ 2 =
      ∑ i, islandPart D a b i x y * (f x.1 - f y.1) ^ 2 := by
    intro x y
    unfold update
    rw [add_mul, Finset.sum_mul]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy]
  have hcomm : ∑ x : St G q, ∑ y, update D a b x y * (f x.1 - f y.1) ^ 2 =
      ∑ i, ∑ x : St G q, ∑ y, islandPart D a b i x y * (f x.1 - f y.1) ^ 2 := by
    simp_rw [hsplit]
    calc _ = ∑ x : St G q, ∑ i, ∑ y, islandPart D a b i x y * (f x.1 - f y.1) ^ 2 :=
          Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hcomm]
  calc (∑ i, ∑ x : St G q, ∑ y, islandPart D a b i x y * (f x.1 - f y.1) ^ 2) /
        ((Ω G (unifList q)).card : ℝ)
      ≤ (∑ i, 4 * ∑ x : St G q,
          (f x.1 - Order.project G (unifList q) (D.F.Y i) f x.1) ^ 2) /
          ((Ω G (unifList q)).card : ℝ) :=
        div_le_div_of_nonneg_right
          (Finset.sum_le_sum fun i _ => island_energy D a b i f) (Nat.cast_nonneg _)
    _ = 4 * islandEnergy D f := by
        unfold islandEnergy finE
        rw [← Finset.mul_sum, mul_div_assoc, Finset.sum_div]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        exact Finset.sum_coe_sort (Ω G (unifList q))
          (fun y => (f y - Order.project G (unifList q) (D.F.Y i) f y) ^ 2)

/-- The island update moves `ν` by at most `4 √D_isl`. -/
theorem update_error (D : Data G q) (a b : ℕ) {f : (W → ℕ) → ℝ}
    (hf : finNormSq (Ω G (unifList q)) f = 1) :
    tvNorm (fun y => push (nu G q f) (update D a b) y - nu G q f y) ≤
      4 * Real.sqrt (islandEnergy D f) := by
  refine (nu_comparison (update_nonneg D a b) (update_row D a b) (update_symm D a b) hf).trans ?_
  calc 2 * Real.sqrt ((∑ x : St G q, ∑ y, update D a b x y * (f x.1 - f y.1) ^ 2) /
        (Ω G (unifList q)).card)
      ≤ 2 * Real.sqrt (4 * islandEnergy D f) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (update_energy D a b f)) (by norm_num)
    _ = 4 * Real.sqrt (islandEnergy D f) := by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
        ring

private theorem update_subMarkov (D : Data G q) (a b : ℕ) : SubMarkov (update D a b) :=
  ⟨update_nonneg D a b, fun x => (update_row D a b x).le⟩

/-- One round moves `ν` by at most the sweep error plus `4 √D_isl`. -/
theorem round_error (D : Data G q) (a b : ℕ) {f : (W → ℕ) → ℝ}
    (hf : finNormSq (Ω G (unifList q)) f = 1) :
    tvNorm (fun y => push (nu G q f) (roundKernel D a b) y - nu G q f y) ≤
      sweepErr D f + 4 * Real.sqrt (islandEnergy D f) := by
  have hpush : push (nu G q f) (roundKernel D a b) =
      push (nu G q f) (chain [sweep G q (roundFloor D) (order D), update D a b]) := by
    simp only [roundKernel, chain, push_kcomp, push_kid]
  rw [hpush]
  refine (tv_chain_le _ ?_ _).trans ?_
  · intro K hK
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hK
    rcases hK with rfl | rfl
    · exact sweep_subMarkov _ _
    · exact update_subMarkov D a b
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  exact add_le_add (sweep_error D hf (roundFloor D)) (update_error D a b hf)

/-- `‖m_T - ν‖₁ ≤ T [Σ_s (2√(2D_s) + ν(A_s < a_s q)) + 4 √D_isl]`, for every `T`. -/
theorem rounds_error (D : Data G q) (a b : ℕ) {f : (W → ℕ) → ℝ}
    (hf : finNormSq (Ω G (unifList q)) f = 1) (T : ℕ) :
    tvNorm (fun y => mRound D a b f T y - nu G q f y) ≤
      T * (sweepErr D f + 4 * Real.sqrt (islandEnergy D f)) := by
  have hK : SubMarkov (roundKernel D a b) :=
    SubMarkov.kcomp' (sweep_subMarkov _ _) (update_subMarkov D a b)
  unfold mRound
  exact (tv_iterate_le hK (nu G q f) T).trans
    (mul_le_mul_of_nonneg_left (round_error D a b hf) (Nat.cast_nonneg T))

end

end Endpoint.External.JointSupport
