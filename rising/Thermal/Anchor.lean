import Thermal.Ratio
open Finset
noncomputable section
namespace Thermal

variable {α : Type} {T : Finset α} {μ : Mass α} {g : α → ℝ}
    {K N : ℝ}

lemma sum_cap {F : α → ℝ} (hc : (T.card : ℝ) ≤ N) (hK : 0 ≤ K)
    (h : ∀ x ∈ T, μ.w x * F x ≤ K) : Z μ T * E μ T F ≤ N * K := by
  rw [Z_mul_E]
  refine (sum_le_sum h).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc hK

lemma weight_le_Z {x : α} (hx : x ∈ T) : μ.w x ≤ Z μ T :=
  single_le_sum (fun i _ => (μ.pos i).le) hx

lemma anchor_bound (hg : ∀ x ∈ T, 0 ≤ g x) (hc : (T.card : ℝ) ≤ N) (hK : 0 ≤ K)
    (z : α) (hz : z ∈ T) (h : ∀ x ∈ T, μ.w x * hell (g x) (g z) ≤ K) :
    ∀ x ∈ T, μ.w x * hell (g x) (E μ T g) ≤ (2 + 2*N) * K := by
  have h₁ : Z μ T * hell (g z) (E μ T g) ≤ N*K := by
    refine (mul_le_mul_of_nonneg_left (hell_mean μ ⟨z,hz⟩ hg (hg z hz))
      (Z_nn μ T)).trans (sum_cap hc hK ?_)
    exact fun y hy => by rw [hell_swap]; exact h y hy
  intro x hx
  have h₂ := (mul_le_mul_of_nonneg_right (weight_le_Z (μ := μ) hx)
    (hell_nn (g z) (E μ T g))).trans h₁
  linarith only [mul_le_mul_of_nonneg_left (hell_triangle (g x) (g z) (E μ T g)) (μ.pos x).le,
    h x hx,h₂]

lemma cap_ratio {x : α} {r : ℝ} (hr : 0 ≤ r) (hx : x ∈ T) (hg : ∀ x ∈ T, 0 ≤ g x)
    (hc : (T.card : ℝ) ≤ N) (h : ∀ y ∈ T, r * μ.w y ≤ μ.w x) :
    g x * r ≤ N * E μ T g := by
  have hZ : r * Z μ T ≤ N * μ.w x := by
    unfold Z
    rw [mul_sum]
    refine (sum_le_sum h).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hc (μ.pos x).le
  apply le_of_mul_le_mul_left _ (μ.pos x)
  calc
    _ = r * (μ.w x * g x) := by ring
    _ ≤ r * (Z μ T * E μ T g) := mul_le_mul_of_nonneg_left (atom_le μ hg hx) hr
    _ = (r * Z μ T) * E μ T g := by ring
    _ ≤ (N * μ.w x) * E μ T g := mul_le_mul_of_nonneg_right hZ (E_nonneg μ _ hg)
    _ = _ := by ring

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {q Q m : ℕ} {s : Finset V} {x σ : V → ℕ} {i : V} {B b : ℝ} {f : (V → ℕ) → ℝ}

def pathCost (b : ℝ) (Q m : ℕ) := 9^m * 4 / b^(Q*m)

lemma pathCost_pos (hb : 0 < b) (Q m : ℕ) : 0 < pathCost b Q m := by
  unfold pathCost
  positivity

lemma anchors (hB : 0 < B) (h1 : B ≤ 1) (hb : 0 < b) (hb1 : b ≤ 1)
    (hΔ : G.maxDegree ≤ Q) (hc : G.maxDegree + 2 ≤ q ∨ b ≤ B)
    (hσ : σ ∈ space V q) (hs : s.card ≤ m) (hf : ∀ x ∈ pin q s σ, 0 ≤ f x) :
    ∃ z ∈ pin q s σ, ∀ x ∈ pin q s σ,
      (law G hB).w x * hell (f x) (f z) ≤ pathCost b Q m * energy (law G hB) q s σ f := by
  let ν := law G hB
  have he := energy_nn ν hf
  have hp : (9:ℝ)^s.card * (4 * energy ν q s σ f) ≤
      9^m * 4 * energy ν q s σ f := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hs) (by positivity)
  rcases hc with hq|hbB
  · obtain ⟨z,hz,hcl,-,-,-⟩ := clear hq hB h1 (own hσ s) 0 Subset.rfl
    refine ⟨z,hz,fun x hx => ?_⟩
    have h := cold_path hq hB h1 hf Subset.rfl hx hz hcl
      (fun j hj => ((mem_filter.mp hx).2 j hj).trans ((mem_filter.mp hz).2 j hj).symm)
      (ν.pos x).le le_rfl
    refine (h.trans hp).trans (mul_le_mul_of_nonneg_right ?_ he)
    exact le_div_self (by positivity) (by positivity) (pow_le_one₀ hb.le hb1)
  · refine ⟨σ,own hσ s,fun x hx => ?_⟩
    have hlo (y) (hy : y ∈ pin q s σ) : b^(Q*m) * ν.w x ≤ ν.w y :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.le hbB _) (ν.pos x).le).trans
        (weight_ratio hB h1 hΔ hs hx hy)
    have h := warm_path ν (mul_nonneg (pow_nonneg hb.le _) (ν.pos x).le) hlo hf Subset.rfl
      hx (own hσ s) (mem_filter.mp hx).2
    unfold pathCost
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hb _)]
    exact (le_of_eq (by ring : ν.w x * hell (f x) (f σ) * b^(Q*m) =
      b^(Q*m) * ν.w x * hell (f x) (f σ))).trans (h.trans hp)

lemma heavy_mean (ν : Mass (V → ℕ)) (hi : i ∈ s) (hx : x ∈ pin q s σ)
    (hf : ∀ x ∈ pin q s σ, 0 ≤ f x)
    (hB : 0 < B) (hy : ∃ y ∈ pin q {i} x, ν.w x ≤ B * ν.w y)
    (hh : Z ν (pin q s σ) * E ν (pin q s σ)
      (fun y => hell (f y) (E ν (pin q s σ) f)) ≤ K) :
    ν.w x * (hell (P ν q i f x) (E ν (pin q s σ) f) / B) ≤ K := by
  let z := E ν (pin q s σ) f
  let A := pin q {i} x
  have hA : A.Nonempty := pin_ne (mem_filter.mp hx).1 _
  have has : A ⊆ pin q s σ := by
    unfold A
    rw [← pin_fiber (singleton_subset_iff.mpr hi) hx]
    exact filter_subset _ _
  obtain ⟨y,hy,hxy⟩ := hy
  have hw : ν.w x / B ≤ Z ν A := by
    rw [div_le_iff₀ hB,mul_comm]
    exact hxy.trans (mul_le_mul_of_nonneg_left (weight_le_Z hy) hB.le)
  rw [← mul_div_assoc, mul_div_right_comm, hell_swap]
  refine (mul_le_mul_of_nonneg_right hw (hell_nn _ _)).trans ?_
  refine (mul_le_mul_of_nonneg_left (hell_mean ν hA (fiber_nonneg hi hf hx)
    (E_nonneg ν _ hf)) (Z_nn ν A)).trans ?_
  apply le_trans _ hh
  rw [Z_mul_E,Z_mul_E]
  change ∑ y ∈ A, ν.w y * hell z (f y) ≤ ∑ y ∈ pin q s σ, ν.w y * hell (f y) z
  simp_rw [hell_swap z]
  exact sum_le_sum_of_subset_of_nonneg has fun y _ _ => mul_nonneg (ν.pos y).le (hell_nn _ _)
end Thermal
