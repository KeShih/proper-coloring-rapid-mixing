import Potts.Jerrum.Average
import Potts.Jerrum.Gram

/-! # Random-site heat bath and Jerrum's Metropolis chain for positive weights

State space: the palette cube `[k]^V` (`cube V k`), with an arbitrary weight `π`
positive on it (the Potts weight is an instance, see `Potts.Jerrum.PottsMetropolis`).

* `hbKernel k π`: uniform vertex `v`, then resample `x_v` from the conditional law
  `π(x^{v→c}) / Z_v(x)`.
* `metKernel k π` (Jerrum §5): uniform vertex `v` and uniform color `c ∈ [k]`,
  accept `x^{v→c}` with probability `min(1, π(x^{v→c}) / π(x))`, otherwise stay.

Both are `π`-reversible with nonnegative spectrum. For the Metropolis chain,
`diag(π) P_v` is a nonnegative diagonal plus `k⁻¹ [min(π_i, π_j)]` on each fiber,
a Gram matrix (`Potts.Jerrum.blockMinGram_nonneg`). Off the diagonal,
`P_{Met,v} ≥ P_{HB,v} / (k max_c μ_v(c)) ≥ P_{HB,v} / k`; hence the Dirichlet forms
satisfy `E_Met ≥ E_HB / k`, `gap(P_Met) ≥ gap(P_HB) / k`, and worst-start TV mixing
follows from any heat-bath gap. Nothing here is uniform in the minimum of `π`.
-/

open Finset ColoringFiveQuarters

set_option linter.unusedSectionVars false

namespace Potts.Jerrum

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The palette cube `[k]^V` of all maps `V → {0, …, k-1}`. -/
def cube (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) : Finset (V → ℕ) :=
  Fintype.piFinset fun _ : V => range k

/-- Conditional partition function at `v` given the exterior of `x`. -/
def condZ (k : ℕ) (π : (V → ℕ) → ℝ) (v : V) (x : V → ℕ) : ℝ :=
  ∑ c ∈ range k, π (Function.update x v c)

/-- Heat-bath site kernel: resample `x_v` from its conditional law under `π`. -/
def hbSite (k : ℕ) (π : (V → ℕ) → ℝ) (v : V) (x y : V → ℕ) : ℝ :=
  ∑ c ∈ range k, if Function.update x v c = y then π y / condZ k π v x else 0

/-- Random-site heat-bath kernel `(1/n) Σ_v P_{HB,v}`. -/
def hbKernel (k : ℕ) (π : (V → ℕ) → ℝ) (x y : V → ℕ) : ℝ :=
  (∑ v : V, hbSite k π v x y) / (Fintype.card V : ℝ)

/-- Metropolis acceptance probability of the move `x → z`. -/
def acc (π : (V → ℕ) → ℝ) (x z : V → ℕ) : ℝ := min 1 (π z / π x)

/-- Metropolis site kernel: a uniform color `c ∈ [k]` is proposed and `x^{v→c}` is
accepted with probability `acc π x x^{v→c}`; otherwise the chain stays at `x`. -/
def metSite (k : ℕ) (π : (V → ℕ) → ℝ) (v : V) (x y : V → ℕ) : ℝ :=
  (∑ c ∈ range k, ((if Function.update x v c = y then acc π x (Function.update x v c) else 0) +
      (if x = y then 1 - acc π x (Function.update x v c) else 0))) / (k : ℝ)

/-- Jerrum's Metropolis chain `(1/n) Σ_v P_{Met,v}`. -/
def metKernel (k : ℕ) (π : (V → ℕ) → ℝ) (x y : V → ℕ) : ℝ :=
  (∑ v : V, metSite k π v x y) / (Fintype.card V : ℝ)

theorem hbKernel_eq_siteAvg (k : ℕ) (π : (V → ℕ) → ℝ) :
    hbKernel k π = siteAvg (fun v => hbSite k π v) := rfl

theorem metKernel_eq_siteAvg (k : ℕ) (π : (V → ℕ) → ℝ) :
    metKernel k π = siteAvg (fun v => metSite k π v) := rfl

section Fiber

variable {k : ℕ} {π : (V → ℕ) → ℝ}

theorem update_mem_cube {x : V → ℕ} (hx : x ∈ cube V k) (v : V) {c : ℕ} (hc : c ∈ range k) :
    Function.update x v c ∈ cube V k := by
  unfold cube at hx ⊢
  rw [Fintype.mem_piFinset] at hx ⊢
  intro w
  by_cases hw : w = v
  · subst hw; simpa using hc
  · simpa [hw] using hx w

theorem update_eq_iff' {x y : V → ℕ} {v : V} {c : ℕ} :
    Function.update x v c = y ↔ c = y v ∧ Function.update x v 0 = Function.update y v 0 := by
  rw [Function.update_eq_iff]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h w hw => ?_⟩
  · funext w
    by_cases hw : w = v
    · subst hw; simp
    · simp [hw, h w hw]
  · have := congrFun h w
    simpa [hw] using this

theorem update_update_zero (x : V → ℕ) (v : V) :
    Function.update (Function.update x v 0) v 0 = Function.update x v 0 := by
  simp

/-- Summing over proposed colors picks out the unique color leading to `y`. -/
theorem sum_update_eq {x y : V → ℕ} (hy : y ∈ cube V k) (v : V) (g : ℕ → ℝ) :
    ∑ c ∈ range k, (if Function.update x v c = y then g c else 0) =
      if Function.update x v 0 = Function.update y v 0 then g (y v) else 0 := by
  by_cases hR : Function.update x v 0 = Function.update y v 0
  · rw [if_pos hR, Finset.sum_eq_single (y v)]
    · rw [if_pos (update_eq_iff'.mpr ⟨rfl, hR⟩)]
    · intro c _ hc
      rw [if_neg fun h => hc (update_eq_iff'.mp h).1]
    · intro h
      exact absurd ((Fintype.mem_piFinset.mp hy) v) h
  · rw [if_neg hR]
    exact Finset.sum_eq_zero fun c _ => if_neg fun h => hR (update_eq_iff'.mp h).2

theorem condZ_congr {x y : V → ℕ} {v : V} (h : Function.update x v 0 = Function.update y v 0) :
    condZ k π v x = condZ k π v y := by
  unfold condZ
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Function.update_idem (0 : ℕ) c x, h, Function.update_idem]

theorem le_condZ (hπ : ∀ z ∈ cube V k, 0 < π z) {x : V → ℕ} (hx : x ∈ cube V k) (v : V)
    {c : ℕ} (hc : c ∈ range k) : π (Function.update x v c) ≤ condZ k π v x :=
  Finset.single_le_sum (f := fun c => π (Function.update x v c))
    (fun _ hc => (hπ _ (update_mem_cube hx v hc)).le) hc

theorem self_mem_range {x : V → ℕ} (hx : x ∈ cube V k) (v : V) : x v ∈ range k :=
  (Fintype.mem_piFinset.mp hx) v

theorem le_condZ_self (hπ : ∀ z ∈ cube V k, 0 < π z) {x : V → ℕ} (hx : x ∈ cube V k)
    (v : V) : π x ≤ condZ k π v x := by
  simpa using le_condZ hπ hx v (self_mem_range hx v)

theorem condZ_pos (hπ : ∀ z ∈ cube V k, 0 < π z) {x : V → ℕ} (hx : x ∈ cube V k) (v : V) :
    0 < condZ k π v x :=
  (hπ x hx).trans_le (le_condZ_self hπ hx v)

/-- Closed form of the heat-bath site kernel on the cube. -/
theorem hbSite_eq {x y : V → ℕ} (hy : y ∈ cube V k) (v : V) :
    hbSite k π v x y =
      if Function.update x v 0 = Function.update y v 0 then π y / condZ k π v x else 0 :=
  sum_update_eq hy v _

/-- Closed form of the Metropolis site kernel on the cube. -/
theorem metSite_eq {x y : V → ℕ} (hy : y ∈ cube V k) (v : V) :
    metSite k π v x y =
      (if Function.update x v 0 = Function.update y v 0 then acc π x y else 0) / k +
        (if x = y then (∑ c ∈ range k, (1 - acc π x (Function.update x v c))) / k else 0) := by
  unfold metSite
  rw [Finset.sum_add_distrib, add_div,
    sum_update_eq hy v (fun c => acc π x (Function.update x v c))]
  congr 1
  · by_cases hR : Function.update x v 0 = Function.update y v 0
    · rw [if_pos hR, if_pos hR, (update_eq_iff'.mpr ⟨rfl, hR⟩)]
    · rw [if_neg hR, if_neg hR]
  · by_cases hxy : x = y
    · simp [hxy]
    · simp [hxy]

theorem acc_le_one (x z : V → ℕ) : acc π x z ≤ 1 := min_le_left _ _

theorem acc_nonneg (hπ : ∀ z ∈ cube V k, 0 < π z) {x z : V → ℕ} (hx : x ∈ cube V k)
    (hz : z ∈ cube V k) : 0 ≤ acc π x z :=
  le_min zero_le_one (div_nonneg (hπ z hz).le (hπ x hx).le)

theorem mul_acc {x z : V → ℕ} (hx : 0 < π x) : π x * acc π x z = min (π x) (π z) := by
  unfold acc
  rw [mul_min_of_nonneg _ _ hx.le, mul_one, mul_div_cancel₀ _ hx.ne']

/-- **Symmetrized Metropolis site kernel.** On the cube,
`π(x) P_{Met,v}(x, y) = k⁻¹ min(π x, π y) 1[same fiber] + 1[x = y] π(x) D_v(x)`
with `D_v(x) = k⁻¹ Σ_c (1 - acc) ≥ 0` (`metSite_diag_nonneg`): a nonnegative
diagonal plus `k⁻¹` times a block min-matrix, a Gram matrix of the indicators of
`[0, π_i]` (`blockMinGram_nonneg`). -/
theorem mul_metSite_eq (hπ : ∀ z ∈ cube V k, 0 < π z) {x y : V → ℕ} (hx : x ∈ cube V k)
    (hy : y ∈ cube V k) (v : V) :
    π x * metSite k π v x y =
      (if Function.update x v 0 = Function.update y v 0 then min (π x) (π y) else 0) / k +
        (if x = y then
          π x * ((∑ c ∈ range k, (1 - acc π x (Function.update x v c))) / k) else 0) := by
  rw [metSite_eq hy, mul_add, mul_div_assoc']
  simp only [mul_ite, mul_zero, mul_acc (z := y) (hπ x hx)]

theorem metSite_diag_nonneg (x : V → ℕ) (v : V) :
    0 ≤ (∑ c ∈ range k, (1 - acc π x (Function.update x v c))) / k :=
  div_nonneg (Finset.sum_nonneg fun _ _ => sub_nonneg.mpr (acc_le_one _ _)) (Nat.cast_nonneg _)

end Fiber

section Site

variable {k : ℕ} {π : (V → ℕ) → ℝ}

theorem hbSite_isWRevPSD (hπ : ∀ z ∈ cube V k, 0 < π z) (v : V) :
    IsWRevPSD (cube V k) π (hbSite k π v) where
  nonneg x hx y hy := by
    rw [hbSite_eq hy]
    split_ifs
    · exact div_nonneg (hπ y hy).le (condZ_pos hπ hx v).le
    · exact le_rfl
  row_sum x hx := by
    unfold hbSite
    rw [Finset.sum_comm]
    have h : ∀ c ∈ range k, ∑ y ∈ cube V k,
        (if Function.update x v c = y then π y / condZ k π v x else 0) =
          π (Function.update x v c) / condZ k π v x := by
      intro c hc
      rw [Finset.sum_ite_eq, if_pos (update_mem_cube hx v hc)]
    rw [Finset.sum_congr rfl h, ← Finset.sum_div]
    exact div_self (condZ_pos hπ hx v).ne'
  rev x hx y hy := by
    rw [hbSite_eq hy, hbSite_eq hx]
    by_cases hR : Function.update x v 0 = Function.update y v 0
    · rw [if_pos hR, if_pos hR.symm, condZ_congr hR]
      ring
    · rw [if_neg hR, if_neg (Ne.symm hR)]
      ring
  psd f := by
    set r : (V → ℕ) → (V → ℕ) := fun x => Function.update x v 0
    have hterm : ∀ x ∈ cube V k, ∀ y ∈ cube V k, π x * f x * (hbSite k π v x y * f y) =
        if r x = r y then (1 / condZ k π v (r x)) * (π x * f x) * (π y * f y) else 0 := by
      intro x _ y hy
      rw [hbSite_eq hy]
      simp only [r]
      split_ifs with hR
      · rw [← condZ_congr (π := π) (update_update_zero x v).symm]
        ring
      · ring
    unfold markovApply
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => hterm x hx y hy]
    refine blockRankOne_nonneg _ r (fun z => 1 / condZ k π v z) (fun x hx => ?_) _
    simp only [r]
    rw [← condZ_congr (π := π) (update_update_zero x v).symm]
    exact (one_div_pos.mpr (condZ_pos hπ hx v)).le

theorem metSite_isWRevPSD (hπ : ∀ z ∈ cube V k, 0 < π z) (v : V) :
    IsWRevPSD (cube V k) π (metSite k π v) where
  nonneg x hx y hy := by
    unfold metSite
    refine div_nonneg (Finset.sum_nonneg fun c hc => add_nonneg ?_ ?_) (Nat.cast_nonneg _)
    · split_ifs
      · exact acc_nonneg hπ hx (update_mem_cube hx v hc)
      · exact le_rfl
    · split_ifs
      · exact sub_nonneg.mpr (acc_le_one _ _)
      · exact le_rfl
  row_sum x hx := by
    have hk : 0 < k := Finset.card_pos.mpr ⟨x v, self_mem_range hx v⟩ |>.trans_eq (card_range k)
    unfold metSite
    rw [← Finset.sum_div, Finset.sum_comm]
    have h : ∀ c ∈ range k, ∑ y ∈ cube V k,
        ((if Function.update x v c = y then acc π x (Function.update x v c) else 0) +
          (if x = y then 1 - acc π x (Function.update x v c) else 0)) = 1 := by
      intro c hc
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq,
        if_pos (update_mem_cube hx v hc), if_pos hx]
      ring
    rw [Finset.sum_congr rfl h, Finset.sum_const, card_range, nsmul_eq_mul, mul_one]
    exact div_self (Nat.cast_ne_zero.mpr hk.ne')
  rev x hx y hy := by
    rw [metSite_eq hy, metSite_eq hx]
    by_cases hxy : x = y
    · subst hxy; rfl
    · rw [if_neg hxy, if_neg (Ne.symm hxy)]
      by_cases hR : Function.update x v 0 = Function.update y v 0
      · rw [if_pos hR, if_pos hR.symm]
        have h1 := mul_acc (z := y) (hπ x hx)
        have h2 := mul_acc (z := x) (hπ y hy)
        rw [min_comm] at h2
        calc π x * (acc π x y / k + 0) = (π x * acc π x y) / k := by ring
          _ = (π y * acc π y x) / k := by rw [h1, h2]
          _ = π y * (acc π y x / k + 0) := by ring
      · rw [if_neg hR, if_neg (Ne.symm hR)]
        simp
  psd f := by
    set r : (V → ℕ) → (V → ℕ) := fun x => Function.update x v 0
    set D : (V → ℕ) → ℝ := fun x => (∑ c ∈ range k, (1 - acc π x (Function.update x v c))) / k
    have hterm : ∀ x ∈ cube V k, ∀ y ∈ cube V k, π x * f x * (metSite k π v x y * f y) =
        (if r x = r y then min (π x) (π y) * f x * f y else 0) / k +
          (if x = y then π x * D x * f x ^ 2 else 0) := by
      intro x hx y hy
      rw [metSite_eq hy]
      simp only [r, D]
      have h1 := mul_acc (z := y) (hπ x hx)
      split_ifs with hR hxy hxy
      · subst hxy
        rw [← h1]; ring
      · rw [← h1]; ring
      · subst hxy; exact absurd rfl hR
      · ring
    unfold markovApply
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => hterm x hx y hy]
    simp_rw [Finset.sum_add_distrib, ← Finset.sum_div]
    rw [Finset.sum_congr rfl fun x hx => Finset.sum_ite_eq (cube V k) x _]
    simp only [Finset.sum_ite_mem, Finset.inter_self]
    refine add_nonneg (div_nonneg ?_ (Nat.cast_nonneg _)) ?_
    · exact blockMinGram_nonneg _ r π (fun x hx => (hπ x hx).le) f
    · refine Finset.sum_nonneg fun x hx => ?_
      refine mul_nonneg (mul_nonneg (hπ x hx).le ?_) (sq_nonneg _)
      exact div_nonneg (Finset.sum_nonneg fun c _ => sub_nonneg.mpr (acc_le_one _ _))
        (Nat.cast_nonneg _)

/-- **Per-site domination.** If every conditional probability at `v` is at most `m`
(`π(x^{v→c}) ≤ m Z_v(x)`), the Metropolis off-diagonal entry
`k⁻¹ min(1, π_y/π_x)` dominates the heat-bath entry `π_y / Z_v` by `1/(k m)`. -/
theorem metSite_ge_hbSite_of_max (hπ : ∀ z ∈ cube V k, 0 < π z) {x y : V → ℕ}
    (hx : x ∈ cube V k) (hy : y ∈ cube V k) (hxy : x ≠ y) (v : V) {m : ℝ} (hm : 0 < m)
    (hmax : ∀ c ∈ range k, π (Function.update x v c) ≤ m * condZ k π v x) :
    hbSite k π v x y / (k * m) ≤ metSite k π v x y := by
  rw [hbSite_eq hy, metSite_eq hy, if_neg hxy, add_zero]
  by_cases hR : Function.update x v 0 = Function.update y v 0
  · rw [if_pos hR, if_pos hR]
    have hre : π y / condZ k π v x / (k * m) = π y / (condZ k π v x * m) / k := by
      rw [div_div, div_div]
      congr 1
      ring
    rw [hre]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have hZ := condZ_pos hπ hx v
    have hyfib : Function.update x v (y v) = y := update_eq_iff'.mpr ⟨rfl, hR⟩
    have hy' : π y ≤ m * condZ k π v x := hyfib ▸ hmax _ (self_mem_range hy v)
    have hx' : π x ≤ m * condZ k π v x := by simpa using hmax _ (self_mem_range hx v)
    have hpos : 0 < condZ k π v x * m := mul_pos hZ hm
    refine le_min ?_ ?_
    · rw [div_le_one hpos]; linarith
    · exact div_le_div_of_nonneg_left (hπ y hy).le (hπ x hx) (by linarith)
  · rw [if_neg hR, if_neg hR]
    simp

/-- Per-site domination with the universal factor `1/k` (`m = 1`). -/
theorem metSite_ge_hbSite (hπ : ∀ z ∈ cube V k, 0 < π z) {x y : V → ℕ}
    (hx : x ∈ cube V k) (hy : y ∈ cube V k) (hxy : x ≠ y) (v : V) :
    hbSite k π v x y / k ≤ metSite k π v x y := by
  have h := metSite_ge_hbSite_of_max hπ hx hy hxy v one_pos fun c hc => by
    rw [one_mul]; exact le_condZ hπ hx v hc
  rwa [mul_one] at h

end Site

section Chain

variable [Nonempty V] {k : ℕ} {π : (V → ℕ) → ℝ}

/-- The random-site heat bath is `π`-reversible with nonnegative spectrum. -/
theorem hb_isWRevPSD (hπ : ∀ z ∈ cube V k, 0 < π z) : IsWRevPSD (cube V k) π (hbKernel k π) :=
  isWRevPSD_siteAvg fun v => hbSite_isWRevPSD hπ v

/-- Jerrum's Metropolis chain is `π`-reversible with nonnegative spectrum
(no laziness added). -/
theorem met_isWRevPSD (hπ : ∀ z ∈ cube V k, 0 < π z) :
    IsWRevPSD (cube V k) π (metKernel k π) :=
  isWRevPSD_siteAvg fun v => metSite_isWRevPSD hπ v

theorem met_offDiag_ge (hπ : ∀ z ∈ cube V k, 0 < π z) {x y : V → ℕ} (hx : x ∈ cube V k)
    (hy : y ∈ cube V k) (hxy : x ≠ y) : 1 / (k : ℝ) * hbKernel k π x y ≤ metKernel k π x y := by
  unfold hbKernel metKernel
  rw [mul_div_assoc', Finset.mul_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun v _ => ?_) (Nat.cast_nonneg _)
  rw [one_div_mul_eq_div]
  exact metSite_ge_hbSite hπ hx hy hxy v

/-- **Dirichlet comparison**: `E_Met(f) ≥ E_HB(f) / k`. -/
theorem met_dirichlet_ge (hπ : ∀ z ∈ cube V k, 0 < π z) (f : (V → ℕ) → ℝ) :
    1 / (k : ℝ) * wDir (cube V k) π (hbKernel k π) f ≤ wDir (cube V k) π (metKernel k π) f :=
  wDir_compare (fun x hx => (hπ x hx).le) (met_isWRevPSD hπ) (hb_isWRevPSD hπ)
    (fun _ hx _ hy hxy => met_offDiag_ge hπ hx hy hxy) f

/-- **Gap comparison**: `gap(P_Met) ≥ gap(P_HB) / k`. -/
theorem met_gap (hπ : ∀ z ∈ cube V k, 0 < π z) {γ : ℝ}
    (hgap : HasWGap (cube V k) π (hbKernel k π) γ) :
    HasWGap (cube V k) π (metKernel k π) (γ / k) := by
  have h := hasWGap_of_compare (fun x hx => (hπ x hx).le) (met_isWRevPSD hπ) (hb_isWRevPSD hπ)
    (fun _ hx _ hy hxy => met_offDiag_ge hπ hx hy hxy) (by positivity) hgap
  rwa [one_div_mul_eq_div] at h

/-- **Worst-start TV** for Jerrum's Metropolis chain from a heat-bath gap `γ`:
`d_TV(t) ≤ ½ √(1/μ(x₀) - 1) exp(-γ t / k)`. -/
theorem met_tv_le (hπ : ∀ z ∈ cube V k, 0 < π z) {γ : ℝ}
    (hgap : HasWGap (cube V k) π (hbKernel k π) γ) {x₀ : V → ℕ} (hx₀ : x₀ ∈ cube V k)
    (t : ℕ) :
    wTV (cube V k) π (markovPow (cube V k) (metKernel k π) t x₀) ≤
      (1 / 2 : ℝ) * Real.sqrt ((∑ z ∈ cube V k, π z) / π x₀ - 1) * Real.exp (-(γ / k) * t) :=
  wTV_le_of_gap hπ (met_isWRevPSD hπ) (met_gap hπ hgap) hx₀ t

/-- **Mixing time** of Jerrum's Metropolis chain from a heat-bath gap `γ > 0`:
`d_TV(t) ≤ ε` once `t ≥ (k/γ) (½ log(1/μ_min) + log(1/(2ε)))`, for every start and
every lower bound `μ_min ≤ μ(x₀)`. -/
theorem met_tv_le_eps (hπ : ∀ z ∈ cube V k, 0 < π z) {γ : ℝ} (hγ : 0 < γ)
    (hgap : HasWGap (cube V k) π (hbKernel k π) γ) {x₀ : V → ℕ} (hx₀ : x₀ ∈ cube V k)
    {μmin : ℝ} (hμ0 : 0 < μmin) (hμ : μmin ≤ π x₀ / ∑ z ∈ cube V k, π z) {ε : ℝ} (hε : 0 < ε)
    {t : ℕ} (ht : (k / γ) * ((1 / 2 : ℝ) * Real.log (1 / μmin) + Real.log (1 / (2 * ε))) ≤ t) :
    wTV (cube V k) π (markovPow (cube V k) (metKernel k π) t x₀) ≤ ε := by
  have hk : 0 < k := Finset.card_pos.mpr ⟨x₀ (Classical.arbitrary V),
    self_mem_range hx₀ _⟩ |>.trans_eq (card_range k)
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  refine wTV_le_eps_of_gap hπ (met_isWRevPSD hπ) (met_gap hπ hgap) (div_pos hγ hkR) hx₀ hμ0 hμ
    hε ?_
  rwa [one_div_div]

end Chain

end

end Potts.Jerrum
