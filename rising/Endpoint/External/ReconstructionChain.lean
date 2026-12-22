import Endpoint.External.CompressionReverse

/-! # Record weights, `route:record`

The forward mass of the branches reaching a state is the starting mass pushed
through the kernels of the successive random choices. If every forward
kernel is dominated, up to a factor `c j`, by a reverse kernel with row sums at
most one, the forward mass at any state is at most `∏ c j` times the largest
starting mass (`forward_le`). The reverse kernels of the route comparison are:
restoring a recorded old colour after a singleton draw (factor `2 / (a q)`,
`draw_dominated`), the redraw kernel after a compression (factor `ω_i`,
`compress_dominated`, which is `route:reverse`), and deterministic inverses
(factor one, `fun_dominated`).
-/

open Finset ColoringFiveQuarters

namespace Endpoint.External.Reconstruction

section Chain

variable {σ : Type*} [Fintype σ]

/-- Forward mass after `k` steps from the starting mass `μ` with kernels `P j`. -/
noncomputable def forward (μ : σ → ℝ) (P : ℕ → σ → σ → ℝ) : ℕ → σ → ℝ
  | 0 => μ
  | k + 1 => fun t => ∑ s, forward μ P k s * P k s t

theorem forward_nonneg (μ : σ → ℝ) (P : ℕ → σ → σ → ℝ) (hμ : ∀ s, 0 ≤ μ s)
    (hP : ∀ j s t, 0 ≤ P j s t) (k : ℕ) (t : σ) : 0 ≤ forward μ P k t := by
  induction k generalizing t with
  | zero => exact hμ t
  | succ k ih =>
    simp only [forward]
    exact Finset.sum_nonneg fun s _ => mul_nonneg (ih s) (hP k s t)

/-- `route:record` in kernel form. -/
theorem forward_le (μ : σ → ℝ) (P Q : ℕ → σ → σ → ℝ) (c : ℕ → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hμ : ∀ s, μ s ≤ M) (_hμ0 : ∀ s, 0 ≤ μ s) (hP : ∀ j s t, 0 ≤ P j s t)
    (_hQ : ∀ j t s, 0 ≤ Q j t s) (hrow : ∀ j t, ∑ s, Q j t s ≤ 1)
    (hdom : ∀ j s t, P j s t ≤ c j * Q j t s) (hc : ∀ j, 0 ≤ c j) (k : ℕ) (t : σ) :
    forward μ P k t ≤ (∏ j ∈ range k, c j) * M := by
  induction k generalizing t with
  | zero => simpa [forward] using hμ t
  | succ k ih =>
    simp only [forward]
    have hB : 0 ≤ (∏ j ∈ range k, c j) * M :=
      mul_nonneg (Finset.prod_nonneg fun j _ => hc j) hM
    calc ∑ s, forward μ P k s * P k s t
        ≤ ∑ s, ((∏ j ∈ range k, c j) * M) * (c k * Q k t s) := by
          apply Finset.sum_le_sum
          intro s _
          calc forward μ P k s * P k s t
              ≤ ((∏ j ∈ range k, c j) * M) * P k s t :=
                mul_le_mul_of_nonneg_right (ih s) (hP k s t)
            _ ≤ ((∏ j ∈ range k, c j) * M) * (c k * Q k t s) :=
                mul_le_mul_of_nonneg_left (hdom k s t) hB
      _ = ((∏ j ∈ range k, c j) * M) * c k * ∑ s, Q k t s := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          ring
      _ ≤ ((∏ j ∈ range k, c j) * M) * c k * 1 :=
          mul_le_mul_of_nonneg_left (hrow k t) (mul_nonneg hB (hc k))
      _ = (∏ j ∈ range (k + 1), c j) * M := by
          rw [Finset.prod_range_succ]; ring

/-- The product of the factors: `u` singleton draws, the compressions with
factors `ω`, one donor vector with factor `V`, and deterministic steps. -/
theorem record_product (c : ℕ → ℝ) (k : ℕ) (draws comps : Finset ℕ) (vec : ℕ) {A V : ℝ}
    (ω : ℕ → ℝ) (hdc : Disjoint draws comps) (hv1 : vec ∉ draws) (hv2 : vec ∉ comps)
    (hvk : vec < k) (hsub1 : draws ⊆ range k) (hsub2 : comps ⊆ range k)
    (hd : ∀ j ∈ draws, c j = 2 / A) (hcmp : ∀ j ∈ comps, c j = ω j) (hvec : c vec = V)
    (hrest : ∀ j ∈ range k, j ∉ draws → j ∉ comps → j ≠ vec → c j = 1) :
    ∏ j ∈ range k, c j = (2 / A) ^ draws.card * (∏ j ∈ comps, ω j) * V := by
  set T := draws ∪ comps ∪ {vec} with hT
  have hTsub : T ⊆ range k := by
    intro j hj
    simp only [hT, mem_union, mem_singleton] at hj
    rcases hj with (hj | hj) | rfl
    · exact hsub1 hj
    · exact hsub2 hj
    · exact mem_range.mpr hvk
  have h1 : ∏ j ∈ range k, c j = ∏ j ∈ T, c j := by
    symm
    apply Finset.prod_subset hTsub
    intro j hj hjT
    simp only [hT, mem_union, mem_singleton, not_or] at hjT
    exact hrest j hj hjT.1.1 hjT.1.2 hjT.2
  have hdisj2 : Disjoint (draws ∪ comps) {vec} := by
    rw [Finset.disjoint_singleton_right, mem_union, not_or]
    exact ⟨hv1, hv2⟩
  rw [h1, hT, Finset.prod_union hdisj2, Finset.prod_union hdc, Finset.prod_singleton, hvec,
    Finset.prod_congr rfl hd, Finset.prod_const, Finset.prod_congr rfl hcmp]

end Chain

section Kernels

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- A uniform singleton draw at `v` among the admissible colours `choice s`. -/
noncomputable def drawKernel (choice : (W → ℕ) → Finset ℕ) (v : W) (s t : W → ℕ) : ℝ :=
  if t v ∈ choice s ∧ t = recolor s v (t v) then 1 / ((choice s).card : ℝ) else 0

/-- Restore the recorded old colour `o` at `v`. -/
noncomputable def restoreKernel (v : W) (o : ℕ) (t s : W → ℕ) : ℝ :=
  if s = recolor t v o then 1 else 0

/-- A deterministic step. -/
noncomputable def funKernel (F : (W → ℕ) → W → ℕ) (s t : W → ℕ) : ℝ :=
  if t = F s then 1 else 0

theorem drawKernel_nonneg (choice : (W → ℕ) → Finset ℕ) (v : W) (s t : W → ℕ) :
    0 ≤ drawKernel choice v s t := by
  unfold drawKernel
  exact ite_nonneg (by positivity) (le_refl 0)

/-- A singleton draw with at least `A / 2` choices is dominated by restoring
the recorded colour, with factor `2 / A`. -/
theorem draw_dominated {A : ℝ} (hA : 0 < A) (choice : (W → ℕ) → Finset ℕ)
    (hchoice : ∀ s, A / 2 ≤ (choice s).card) (v : W) {o : ℕ} {s t : W → ℕ} (hs : s v = o) :
    drawKernel choice v s t ≤ 2 / A * restoreKernel v o t s := by
  unfold drawKernel
  split_ifs with h
  · obtain ⟨-, ht⟩ := h
    have hres : restoreKernel v o t s = 1 := by
      unfold restoreKernel
      rw [if_pos]
      rw [ht]
      unfold recolor
      rw [Function.update_idem, ← hs, Function.update_eq_self]
    rw [hres, mul_one]
    have hpos : (0 : ℝ) < (choice s).card := lt_of_lt_of_le (by positivity) (hchoice s)
    rw [div_le_div_iff₀ hpos hA]
    linarith [hchoice s]
  · unfold restoreKernel
    split_ifs
    · positivity
    · rw [mul_zero]

theorem restore_row_sum (v : W) (o : ℕ) (t : W → ℕ) (S : Finset (W → ℕ)) :
    ∑ s ∈ S, restoreKernel v o t s ≤ 1 := by
  unfold restoreKernel
  rw [Finset.sum_ite_eq']
  split_ifs <;> norm_num

omit [DecidableEq W] in
/-- A deterministic step with a left inverse is dominated by the inverse step. -/
theorem fun_dominated (F F' : (W → ℕ) → W → ℕ) (hinv : ∀ s, F' (F s) = s) (s t : W → ℕ) :
    funKernel F s t ≤ 1 * funKernel F' t s := by
  unfold funKernel
  split_ifs with h1 h2
  · norm_num
  · exact absurd (by rw [h1, hinv]) h2
  · norm_num
  · norm_num

omit [DecidableEq W] in
theorem funKernel_row_sum (F : (W → ℕ) → W → ℕ) (t : W → ℕ) (S : Finset (W → ℕ)) :
    ∑ s ∈ S, funKernel F t s ≤ 1 := by
  unfold funKernel
  rw [Finset.sum_ite_eq']
  split_ifs <;> norm_num

universe u

private lemma islandFactor_nonneg {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (Y : Finset V) {K : ℝ} (hK : 0 ≤ K) (S : Finset V) :
    0 ≤ Compression.islandFactor G Y K S :=
  prod_nonneg fun _ _ => div_nonneg hK (by positivity)

/-- A compression on a dense island is dominated by the redraw kernel with
factor `ω` (`route:reverse`). -/
theorem compress_dominated {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {q : ℕ} (hq : 1000 ≤ q) (hdeg : ∀ v, G.degree v + 2 ≤ q)
    {Y : Finset V} (hY : DenseBlock G q Y) {a b : ℕ} (hab : a ≠ b) {A B A' B' : Finset V}
    (hA : A' ⊆ A) (hB : B' ⊆ B) (h127 : 127 ≤ A'.card + B'.card) {y y' : V → ℕ}
    (hy : y ∈ Compression.completions G (unifList q) Y a b y A B) :
    Compression.compress G (unifList q) Y a b A' B' y y' ≤
      (Compression.islandFactor G Y Compression.releaseC.{u} (A \ A') *
        Compression.islandFactor G Y Compression.releaseC.{u} (B \ B')) *
        Compression.redraw G (unifList q) Y a b A B y' y := by
  by_cases hy' : y' ∈ Compression.completions G (unifList q) Y a b y A' B'
  · rw [mul_comm]
    exact Compression.route_reverse_island hq hdeg hY hab hA hB h127 hy hy'
  · have h0 : Compression.compress G (unifList q) Y a b A' B' y y' = 0 := by
      unfold Compression.compress Compression.redraw
      rw [if_neg hy']
    rw [h0]
    have hK : (0 : ℝ) ≤ Compression.releaseC.{u} := le_of_lt Compression.releaseC_pos
    exact mul_nonneg (mul_nonneg (islandFactor_nonneg Y hK _) (islandFactor_nonneg Y hK _))
      (Compression.redraw_nonneg _ _ _ _ _ _ _ _)

end Kernels

end Endpoint.External.Reconstruction
