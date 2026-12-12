import Endpoint.External.CompressionTransfer

/-! # The compression kernel and its reverse, `route:reverse`

A compression of the island `Y` draws the colouring of `Y` uniformly among the
completions with the retained support `(A', B')` at the present exterior.
The reverse kernel `K_i(y', y)` redraws `Y` uniformly with the original
support `(A, B)` at the exterior of `y'` (zero row if impossible). Its rows
sum to at most one, and the forward probability `1 / N(R)` equals
`K(y', y) N(Z) / N(R) ≤ K(y', y) ω`.
-/

open Finset ColoringFiveQuarters

namespace Endpoint.External.Compression

universe u

variable {W : Type u} [Fintype W] [DecidableEq W] {G : SimpleGraph W} [DecidableRel G.Adj]
  {q : ℕ}

/-- The reverse kernel `K_i(y', y)`. -/
noncomputable def redraw (G : SimpleGraph W) [DecidableRel G.Adj] (L : W → Finset ℕ)
    (Y : Finset W) (a b : ℕ) (A B : Finset W) (y' y : W → ℕ) : ℝ :=
  if y ∈ completions G L Y a b y' A B then
    1 / ((completions G L Y a b y' A B).card : ℝ) else 0

/-- The forward compression kernel: draw uniformly with support `(A', B')` at
the exterior of `y`. -/
noncomputable def compress (G : SimpleGraph W) [DecidableRel G.Adj] (L : W → Finset ℕ)
    (Y : Finset W) (a b : ℕ) (A' B' : Finset W) (y y' : W → ℕ) : ℝ :=
  redraw G L Y a b A' B' y y'

theorem completions_congr (L : W → Finset ℕ) (Y : Finset W) (a b : ℕ) {y y' : W → ℕ}
    (h : ∀ v, v ∉ Y → y v = y' v) (A B : Finset W) :
    completions G L Y a b y A B = completions G L Y a b y' A B := by
  ext x
  simp only [completions, mem_filter]
  constructor
  · rintro ⟨hx, hext, hA, hB⟩
    exact ⟨hx, fun v hv => (hext v hv).trans (h v hv), hA, hB⟩
  · rintro ⟨hx, hext, hA, hB⟩
    exact ⟨hx, fun v hv => (hext v hv).trans (h v hv).symm, hA, hB⟩

theorem redraw_nonneg (L : W → Finset ℕ) (Y : Finset W) (a b : ℕ) (A B : Finset W)
    (y' y : W → ℕ) : 0 ≤ redraw G L Y a b A B y' y := by
  unfold redraw
  split_ifs
  · positivity
  · exact le_refl 0

/-- The reverse kernel has row sums at most one. -/
theorem redraw_row_sum (L : W → Finset ℕ) (Y : Finset W) (a b : ℕ) (A B : Finset W)
    (y' : W → ℕ) (S : Finset (W → ℕ)) : ∑ y ∈ S, redraw G L Y a b A B y' y ≤ 1 := by
  set C := completions G L Y a b y' A B with hC
  have hsum : ∑ y ∈ S, redraw G L Y a b A B y' y =
      ∑ y ∈ S.filter (fun y => y ∈ C), (1 / (C.card : ℝ)) := by
    rw [Finset.sum_filter]
    rfl
  rw [hsum, Finset.sum_const, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos C.card with h0 | hpos
  · simp [h0]
  · have hle : (S.filter (fun y => y ∈ C)).card ≤ C.card := by
      apply Finset.card_le_card
      intro x hx
      exact (Finset.mem_filter.mp hx).2
    have hpos' : (0 : ℝ) < C.card := by exact_mod_cast hpos
    rw [mul_one_div, div_le_one hpos']
    exact_mod_cast hle

/-- Equation `route:reverse`, given the retention inequality at the exterior. -/
theorem route_reverse (L : W → Finset ℕ) (Y : Finset W) (a b : ℕ) {A B A' B' : Finset W}
    {y y' : W → ℕ} {ω : ℝ}
    (hret : ((completions G L Y a b y A B).card : ℝ) ≤
      (completions G L Y a b y A' B').card * ω)
    (hy : y ∈ completions G L Y a b y A B) (hy' : y' ∈ completions G L Y a b y A' B') :
    compress G L Y a b A' B' y y' = redraw G L Y a b A B y' y *
        (completions G L Y a b y A B).card / (completions G L Y a b y A' B').card ∧
      compress G L Y a b A' B' y y' ≤ redraw G L Y a b A B y' y * ω := by
  have hext : ∀ v, v ∉ Y → y' v = y v := (Finset.mem_filter.mp hy').2.1
  have hcongr : completions G L Y a b y' A B = completions G L Y a b y A B :=
    completions_congr L Y a b hext A B
  have hred : redraw G L Y a b A B y' y = 1 / ((completions G L Y a b y A B).card : ℝ) := by
    unfold redraw
    rw [hcongr, if_pos hy]
  have hcomp : compress G L Y a b A' B' y y' =
      1 / ((completions G L Y a b y A' B').card : ℝ) := by
    unfold compress redraw
    rw [if_pos hy']
  have hN : (0 : ℝ) < (completions G L Y a b y A B).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨y, hy⟩
  have hN' : (0 : ℝ) < (completions G L Y a b y A' B').card := by
    exact_mod_cast Finset.card_pos.mpr ⟨y', hy'⟩
  rw [hcomp, hred]
  constructor
  · field_simp
  · rw [one_div_mul_eq_div, div_le_div_iff₀ hN' hN]
    linarith

/-- `route:reverse` on a dense island, with `ω` the release factor of the
deleted users. -/
theorem route_reverse_island (hq : 1000 ≤ q) (hdeg : ∀ v, G.degree v + 2 ≤ q) {Y : Finset W}
    (hY : DenseBlock G q Y) {a b : ℕ} (hab : a ≠ b) {A B A' B' : Finset W} (hA : A' ⊆ A)
    (hB : B' ⊆ B) (h127 : 127 ≤ A'.card + B'.card) {y y' : W → ℕ}
    (hy : y ∈ completions G (unifList q) Y a b y A B)
    (hy' : y' ∈ completions G (unifList q) Y a b y A' B') :
    compress G (unifList q) Y a b A' B' y y' ≤ redraw G (unifList q) Y a b A B y' y *
      (islandFactor G Y releaseC.{u} (A \ A') * islandFactor G Y releaseC.{u} (B \ B')) := by
  have hyΩ : y ∈ Ω G (unifList q) := (Finset.mem_filter.mp hy).1
  have hret := global_retain hq hdeg hY hyΩ hab hA hB h127
  rw [mul_assoc] at hret
  exact (route_reverse (unifList q) Y a b hret hy hy').2

/-- A compression only deletes users of the pair: every user after the move
was a user of the same name before. -/
theorem compress_deletes (L : W → Finset ℕ) (Y : Finset W) {a b : ℕ} {A' B' : Finset W}
    {y y' : W → ℕ} (hA : A' ⊆ Y.filter fun v => y v = a) (hB : B' ⊆ Y.filter fun v => y v = b)
    (hy' : y' ∈ completions G L Y a b y A' B') :
    ∀ w, (y' w = a ∨ y' w = b) → y' w = y w := by
  obtain ⟨-, hext, hA', hB'⟩ := Finset.mem_filter.mp hy'
  intro w hw
  by_cases hwY : w ∈ Y
  · rcases hw with hwa | hwb
    · have hmem : w ∈ A' := by
        rw [← hA']
        exact Finset.mem_filter.mpr ⟨hwY, hwa⟩
      have := (Finset.mem_filter.mp (hA hmem)).2
      rw [hwa, this]
    · have hmem : w ∈ B' := by
        rw [← hB']
        exact Finset.mem_filter.mpr ⟨hwY, hwb⟩
      have := (Finset.mem_filter.mp (hB hmem)).2
      rw [hwb, this]
  · exact hext w hwY

end Endpoint.External.Compression
