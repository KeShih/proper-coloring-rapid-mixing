import Potts.Sampling.Mixing

/-!
# Est: the full-refresh flag chain (Lemma `count:ideal`)

The archive (`Potts.Sampling.*`) analyses the *threshold* flag chain `kernel`, which refreshes
only the active trees with at most `k` sites, `k` drawn from `thr`. Lemma `count:ideal` of
`paper/v4/main.tex` uses the chain that refreshes **every** active tree. Here this chain is
`kfull`, the same `kernelWith` with the threshold law `tauFull` concentrated on the largest
threshold `nThr V = n + 1` (every tree has at most `n` sites), and we prove:

* `kfull_lazy`: it is lazy and reversible for `weight` on `supp`;
* `kfull_gap`: it has (at least) the spectral gap `a / (2 · 4^r)` of the threshold chain;
* `kfull_l1`: `ℓ¹` mixing from the all-blank state, with the bound of `ideal_l1`.

Route.
1. In one flag instance, for the pair `(a,b)`, the full refresh replaces `f x` by the
   uniform average of `f` over the orientation cube through `x`, i.e. by the Walsh
   coefficient `hat f x a b ∅` (`kf_refresh_full`). From `x` it moves to every point of the
   cube with probability `2^{-|trees|}`; the relation "lies on the cube through" is symmetric
   with equal cubes, so the instance kernel is symmetric (`kf_moveKernel_full_symm`).
2. On one cube, Parseval gives `Σ_cube f (f - avg f) = 2^k Σ_{S ≠ ∅} hat_S²` while
   `Σ_cube f · pairOp f = 2^k Σ_S hat_S² / mmin S`, and `mmin S ≥ 1` on nonempty modes
   (`kf_cube_le`). Summing over cubes (`sum_cube`), instances and pairs, the Dirichlet form of
   `kfull` dominates `Σ f · avgGen f / 4^r`, the Dirichlet form of the threshold chain
   (`kf_cmp`); `poincare_supp` then gives the gap exactly as in `kernel_gap`.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Est
open Finset ColoringFiveQuarters Potts Potts.Sampling

/-- Refresh every tree: the threshold is the largest value `nThr V`. -/
def tauFull (V : Type*) [Fintype V] : ℕ → ℝ := fun k => if k = nThr V then 1 else 0

/-- The full-refresh flag kernel. -/
def kfull {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : Sym2 V → ℝ) (lam : V → ℝ) (A : V → Finset ℕ) (p r : ℕ) : (V → ℕ) → (V → ℕ) → ℝ :=
  kernelWith A p r (edgeProb G β) (siteProb lam p) (tauFull V)

section Threshold

variable {V : Type*} [Fintype V]

theorem kf_sum_tauFull (X : ℕ → ℝ) :
    ∑ k ∈ Icc 1 (nThr V), tauFull V k * X k = X (nThr V) := by
  simp only [tauFull, ite_mul, one_mul, zero_mul]
  rw [sum_ite_eq', if_pos (mem_Icc.mpr ⟨Nat.succ_pos _, le_rfl⟩)]

theorem kf_tauFull_nonneg : ∀ k ∈ Icc 1 (nThr V), 0 ≤ tauFull V k := by
  intro k _
  unfold tauFull
  split_ifs <;> norm_num

theorem kf_sum_tauFull_one : ∑ k ∈ Icc 1 (nThr V), tauFull V k = 1 := by
  have h := kf_sum_tauFull (V := V) (fun _ => 1)
  simpa using h

end Threshold

variable {V : Type*} [Fintype V] [DecidableEq V]

section Instance

variable (H : SimpleGraph V) [DecidableRel H.Adj] (L : V → Finset ℕ)

omit [DecidableEq V] [DecidableRel H.Adj] in
/-- At the largest threshold every active tree is small. -/
theorem kf_small_full (x : V → ℕ) (a b : ℕ) :
    small H L x a b (nThr V) = trees H L x a b := by
  unfold small
  exact filter_true_of_mem fun D _ => (card_le_univ D).trans (Nat.le_succ _)

/-- The full refresh is the average over the orientation cube: the constant Walsh mode. -/
theorem kf_refresh_full (f : (V → ℕ) → ℝ) (x : V → ℕ) (a b : ℕ) :
    refresh H L f x a b (nThr V) = hat H L f x a b ∅ := by
  rw [refresh_eq, kf_small_full, sum_eq_single_of_mem ∅ (empty_mem_powerset _)]
  · rw [if_pos (disjoint_empty_left _)]
  · intro S hS hne
    rw [if_neg]
    intro hd
    obtain ⟨D, hD⟩ := nonempty_iff_ne_empty.mpr hne
    exact disjoint_left.mp hd hD (mem_powerset.mp hS hD)

/-- Cube sum of `f · pairOp f`: Parseval with the multipliers `1 / mmin`. -/
theorem kf_cube_pairOp (f : (V → ℕ) → ℝ) (x : V → ℕ) (a b : ℕ) :
    ∑ T ∈ (trees H L x a b).powerset,
        f (Potts.flip x a b T) * pairOp H L (fun _ => 1) f (Potts.flip x a b T) a b =
      2 ^ (trees H L x a b).card * ∑ S ∈ (trees H L x a b).powerset,
        hat H L f x a b S * hat H L f x a b S / mmin (fun _ => (1 : ℝ)) S := by
  have h1 : ∀ T ∈ (trees H L x a b).powerset,
      f (Potts.flip x a b T) * pairOp H L (fun _ => 1) f (Potts.flip x a b T) a b =
        ∑ S ∈ (trees H L x a b).powerset,
          hat H L f x a b S / mmin (fun _ => (1 : ℝ)) S * (chi S T * f (Potts.flip x a b T)) := by
    intro T hT
    rw [pairOp_flip (fun _ => (1 : ℝ)) f (mem_powerset.mp hT), mul_sum]
    refine sum_congr rfl fun S _ => ?_
    ring
  rw [sum_congr rfl h1, Finset.sum_comm, mul_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [← mul_sum, CubeCalc.sum_chi_flip]
  ring

/-- Cube sum of `f · (f - avg f)`: Parseval minus the constant mode. -/
theorem kf_cube_full (f : (V → ℕ) → ℝ) (x : V → ℕ) (a b : ℕ) :
    ∑ T ∈ (trees H L x a b).powerset,
        f (Potts.flip x a b T) * (f (Potts.flip x a b T) - hat H L f (Potts.flip x a b T) a b ∅) =
      2 ^ (trees H L x a b).card * (∑ S ∈ (trees H L x a b).powerset,
        hat H L f x a b S * hat H L f x a b S - hat H L f x a b ∅ * hat H L f x a b ∅) := by
  have h1 : ∀ T ∈ (trees H L x a b).powerset,
      f (Potts.flip x a b T) * (f (Potts.flip x a b T) - hat H L f (Potts.flip x a b T) a b ∅) =
        f (Potts.flip x a b T) * f (Potts.flip x a b T) -
          hat H L f x a b ∅ * (chi ∅ T * f (Potts.flip x a b T)) := by
    intro T hT
    rw [hat_flip f (mem_powerset.mp hT) (empty_subset _), CubeCalc.chi_empty_left]
    ring
  rw [sum_congr rfl h1, sum_sub_distrib,
    cube_parseval (H := H) (L := L) (x := x) (a := a) (b := b) f f, ← mul_sum,
    CubeCalc.sum_chi_flip]
  ring

variable {H L} in
/-- A nonempty mode of active trees has unit-mass minimum at least one. -/
theorem kf_mmin_ge_one {x : V → ℕ} {a b : ℕ} {S : Finset (Finset V)}
    (hS : S ⊆ trees H L x a b) (hne : S.Nonempty) : 1 ≤ mmin (fun _ => (1 : ℝ)) S := by
  unfold mmin
  rw [dif_pos hne]
  refine Finset.le_inf' hne _ fun D hD => ?_
  have h1 : 1 ≤ D.card := card_pos.mpr (mem_trees_spec (hS hD)).1
  simp only [mass, sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast h1

/-- On one cube, the full refresh has at least the Dirichlet form of the pair operator. -/
theorem kf_cube_le (f : (V → ℕ) → ℝ) (x : V → ℕ) (a b : ℕ) :
    ∑ T ∈ (trees H L x a b).powerset,
        f (Potts.flip x a b T) * pairOp H L (fun _ => 1) f (Potts.flip x a b T) a b ≤
      ∑ T ∈ (trees H L x a b).powerset,
        f (Potts.flip x a b T) * (f (Potts.flip x a b T) - hat H L f (Potts.flip x a b T) a b ∅) := by
  rw [kf_cube_pairOp, kf_cube_full]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hmem : (∅ : Finset (Finset V)) ∈ (trees H L x a b).powerset := empty_mem_powerset _
  have h0 : hat H L f x a b ∅ * hat H L f x a b ∅ /
      mmin (fun _ : V => (1 : ℝ)) (∅ : Finset (Finset V)) = 0 := by
    simp [mmin]
  calc ∑ S ∈ (trees H L x a b).powerset,
        hat H L f x a b S * hat H L f x a b S / mmin (fun _ => (1 : ℝ)) S
      = ∑ S ∈ (trees H L x a b).powerset.erase ∅,
        hat H L f x a b S * hat H L f x a b S / mmin (fun _ => (1 : ℝ)) S :=
        (sum_erase (f := fun S => hat H L f x a b S * hat H L f x a b S /
          mmin (fun _ : V => (1 : ℝ)) S) _ h0).symm
    _ ≤ ∑ S ∈ (trees H L x a b).powerset.erase ∅, hat H L f x a b S * hat H L f x a b S := by
        refine sum_le_sum fun S hS => ?_
        have hS' := mem_erase.mp hS
        exact div_le_self (mul_self_nonneg _)
          (kf_mmin_ge_one (mem_powerset.mp hS'.2) (nonempty_iff_ne_empty.mpr hS'.1))
    _ = ∑ S ∈ (trees H L x a b).powerset, hat H L f x a b S * hat H L f x a b S -
          hat H L f x a b ∅ * hat H L f x a b ∅ := sum_erase_eq_sub hmem

/-- Summed over the proper colorings of one instance, for one ordered pair. -/
theorem kf_inst_le (f : (V → ℕ) → ℝ) (a b : ℕ) :
    ∑ y ∈ Ω H L, f y * pairOp H L (fun _ => 1) f y a b ≤
      ∑ y ∈ Ω H L, f y * (f y - hat H L f y a b ∅) := by
  rcases eq_or_ne a b with rfl | hab
  · have h1 : ∀ y, pairOp H L (fun _ => 1) f y a a = 0 := fun y => by
      rw [← threshold_identity H L (N := Fintype.card V + 1) (Nat.lt_succ_self _)]
      simp [refresh_self]
    have h2 : ∀ y, hat H L f y a a ∅ = f y := fun y => by
      rw [← kf_refresh_full, refresh_self]
    simp [h1, h2]
  · rw [sum_cube hab (fun y => f y * pairOp H L (fun _ => 1) f y a b),
      sum_cube hab (fun y => f y * (f y - hat H L f y a b ∅))]
    exact sum_le_sum fun y _ =>
      div_le_div_of_nonneg_right (kf_cube_le H L f y a b) (by positivity)

/-- Summed over all ordered pairs below `2^r`. -/
theorem kf_inst_le_sum (f : (V → ℕ) → ℝ) (r : ℕ) :
    ∑ x ∈ Ω H L, f x * ∑ a : Fin (2 ^ r), ∑ b : Fin (2 ^ r),
        pairOp H L (fun _ => 1) f x a b ≤
      ∑ x ∈ Ω H L, f x * ∑ a : Fin (2 ^ r), ∑ b : Fin (2 ^ r), (f x - hat H L f x a b ∅) := by
  have e : ∀ g : (V → ℕ) → Fin (2 ^ r) → Fin (2 ^ r) → ℝ,
      ∑ x ∈ Ω H L, f x * ∑ a : Fin (2 ^ r), ∑ b : Fin (2 ^ r), g x a b =
        ∑ a : Fin (2 ^ r), ∑ b : Fin (2 ^ r), ∑ x ∈ Ω H L, f x * g x a b := by
    intro g
    simp only [mul_sum]
    rw [Finset.sum_comm (s := Ω H L)]
    refine sum_congr rfl fun a _ => ?_
    exact Finset.sum_comm
  rw [e (fun x a b => pairOp H L (fun _ => 1) f x a b),
    e (fun x a b => f x - hat H L f x a b ∅)]
  exact sum_le_sum fun a _ => sum_le_sum fun b _ => kf_inst_le H L f a b

/-! ### Symmetry of the full refresh -/

variable {H L} in
/-- Lying on the cube through a state is symmetric, with equal cubes. -/
theorem kf_reach_symm {x y : V → ℕ} {a b : ℕ}
    (h : ∃ T ⊆ trees H L x a b, Potts.flip x a b T = y) :
    (∃ T ⊆ trees H L y a b, Potts.flip y a b T = x) ∧ trees H L y a b = trees H L x a b := by
  obtain ⟨T, hT, rfl⟩ := h
  have htr := trees_flip hT
  refine ⟨⟨T, by rw [htr]; exact hT, ?_⟩, htr⟩
  rw [flip_flip hT hT, symmDiff_self, bot_eq_empty, flip_empty]

variable {H L} in
/-- The full refresh of an indicator, for a pair of distinct labels. -/
theorem kf_hat_delta {a b : ℕ} (hab : a ≠ b) (x y : V → ℕ) :
    hat H L (fun z => if z = y then (1 : ℝ) else 0) x a b ∅ =
      if ∃ T ⊆ trees H L x a b, Potts.flip x a b T = y then 1 / 2 ^ (trees H L x a b).card
      else 0 := by
  unfold hat
  simp only [CubeCalc.chi_empty_left, one_mul]
  split_ifs with h
  · obtain ⟨T₀, hT₀, h₀⟩ := h
    rw [sum_eq_single_of_mem T₀ (mem_powerset.mpr hT₀), if_pos h₀]
    intro T hT hne
    rw [if_neg]
    intro hT'
    exact hne (flip_injOn (H := H) (L := L) (x := x) hab (mem_coe.mpr hT)
      (mem_coe.mpr (mem_powerset.mpr hT₀)) (hT'.trans h₀.symm))
  · rw [sum_eq_zero, zero_div]
    intro T hT
    rw [if_neg]
    exact fun hT' => h ⟨T, mem_powerset.mp hT, hT'⟩

/-- The full refresh is symmetric on indicators. -/
theorem kf_hat_delta_symm (x y : V → ℕ) (a b : ℕ) :
    hat H L (fun z => if z = y then (1 : ℝ) else 0) x a b ∅ =
      hat H L (fun z => if z = x then (1 : ℝ) else 0) y a b ∅ := by
  rcases eq_or_ne a b with rfl | hab
  · by_cases hxy : x = y
    · subst hxy
      rfl
    · unfold hat
      simp [CubeCalc.flip_self, hxy, Ne.symm hxy]
  · rw [kf_hat_delta hab, kf_hat_delta hab]
    by_cases h : ∃ T ⊆ trees H L x a b, Potts.flip x a b T = y
    · obtain ⟨h', htr⟩ := kf_reach_symm h
      rw [if_pos h, if_pos h', htr]
    · have h' : ¬ ∃ T ⊆ trees H L y a b, Potts.flip y a b T = x :=
        fun h' => h (kf_reach_symm h').1
      rw [if_neg h, if_neg h']

end Instance

/-! ### The instance kernel of the full refresh -/

section Move

variable {A : V → Finset ℕ} {p r : ℕ}

/-- Entries of the instance kernel of the full refresh. -/
theorem kf_moveKernel_full (F : Finset (Sym2 V) × Finset V) (x y : V → ℕ) :
    moveKernel A p r (tauFull V) F x y = 1 / 2 * (if x = y then 1 else 0) +
      1 / 2 * ((∑ a : Fin (2 ^ r), ∑ b : Fin (2 ^ r),
        hat (hard F.1) (flagList A p F.2) (fun z => if z = y then (1 : ℝ) else 0) x a b ∅) /
          4 ^ r) := by
  unfold moveKernel
  simp only [kf_sum_tauFull, ← kf_refresh_full]
  rfl

/-- The instance kernel of the full refresh is symmetric. -/
theorem kf_moveKernel_full_symm (F : Finset (Sym2 V) × Finset V) (x y : V → ℕ) :
    moveKernel A p r (tauFull V) F x y = moveKernel A p r (tauFull V) F y x := by
  rw [kf_moveKernel_full, kf_moveKernel_full]
  have h1 : (if x = y then (1 : ℝ) else 0) = if y = x then 1 else 0 := by
    by_cases h : x = y
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (Ne.symm h)]
  rw [h1]
  simp only [kf_hat_delta_symm (hard F.1) (flagList A p F.2) x y]

/-- Integrating a test function against one row of the full instance kernel. -/
theorem kf_sum_moveKernel_full (F : Finset (Sym2 V) × Finset V) {x : V → ℕ}
    (hx : x ∈ states A p) (g : (V → ℕ) → ℝ) :
    ∑ y ∈ states A p, moveKernel A p r (tauFull V) F x y * g y =
      1 / 2 * g x + 1 / 2 * ((∑ a : Fin (2 ^ r), ∑ b : Fin (2 ^ r),
        hat (hard F.1) (flagList A p F.2) g x a b ∅) / 4 ^ r) := by
  rw [sum_moveKernel_mul A p r (tauFull V) F hx g]
  simp only [kf_sum_tauFull, ← kf_refresh_full]
  rfl

/-- Moves of an instance never leave its proper colorings. -/
theorem kf_moveKernel_eq_zero (τ : ℕ → ℝ) {F : Finset (Sym2 V) × Finset V} {x y : V → ℕ}
    (hx : x ∈ Potts.inst A p F) (hy : y ∉ Potts.inst A p F) :
    moveKernel A p r τ F x y = 0 := by
  have hxy : x ≠ y := fun h => hy (h ▸ hx)
  have hm : ∀ (a b k : ℕ) (c : V → Bool), move A p F x a b k c ≠ y := by
    intro a b k c h
    have hmem : move A p F x a b k c ∈ Potts.inst A p F :=
      flip_mem hx (chosen_subset _ _ x a b k c)
    exact hy (h ▸ hmem)
  unfold moveKernel
  simp [hxy, hm]

end Move

/-! ### The weighted kernel -/

section Chain

variable {G : SimpleGraph V} [DecidableRel G.Adj] {β : Sym2 V → ℝ} {lam : V → ℝ}
  {A : V → Finset ℕ} {p r : ℕ}

/-- The weighted kernel as a prior average over the instances containing the state. -/
theorem kf_weight_mul_kernelWith (hA : ∀ v, A v ⊆ range p) {x : V → ℕ}
    (hx : x ∈ states A p) (τ : ℕ → ℝ) (y : V → ℕ) :
    weight G β lam A p x * kernelWith A p r (edgeProb G β) (siteProb lam p) τ x y =
      ∑ F ∈ flags G, prior G β lam F *
        (if x ∈ Potts.inst A p F then moveKernel A p r τ F x y else 0) := by
  unfold kernelWith
  rw [mul_sum, weight_eq_potts G β lam A p hA]
  have h : ∀ F : Finset (Sym2 V) × Finset V, potts G β lam A p x *
      (flagLaw (edgeProb G β x) (siteProb lam p x) F * moveKernel A p r τ F x y) =
        if F ∈ flags G then prior G β lam F *
          (if x ∈ Potts.inst A p F then moveKernel A p r τ F x y else 0) else 0 := by
    intro F
    rw [← mul_assoc, potts_mul_flagLaw hA hx F]
    split_ifs <;> ring
  rw [Fintype.sum_congr _ _ h, sum_ite_mem, univ_inter]

theorem kf_weight_mul_kfull (hA : ∀ v, A v ⊆ range p) {x : V → ℕ}
    (hx : x ∈ states A p) (y : V → ℕ) :
    weight G β lam A p x * kfull G β lam A p r x y =
      ∑ F ∈ flags G, prior G β lam F *
        (if x ∈ Potts.inst A p F then moveKernel A p r (tauFull V) F x y else 0) :=
  kf_weight_mul_kernelWith hA hx (tauFull V) y

/-- From a supported state the kernel never reaches an unsupported state. -/
theorem kf_kernelWith_eq_zero (hA : ∀ v, A v ⊆ range p)
    (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1) (hlam : ∀ v, 0 ≤ lam v ∧ lam v ≤ 1)
    (τ : ℕ → ℝ) {x y : V → ℕ} (hx : x ∈ supp G β lam A p) (hy' : y ∉ supp G β lam A p) :
    kernelWith A p r (edgeProb G β) (siteProb lam p) τ x y = 0 := by
  have hxs : x ∈ states A p := supp_subset hx
  have hW : 0 < weight G β lam A p x := (mem_filter.mp hx).2
  have h := kf_weight_mul_kernelWith (G := G) (β := β) (lam := lam) (r := r) hA hxs τ y
  have h0 : ∑ F ∈ flags G, prior G β lam F *
      (if x ∈ Potts.inst A p F then moveKernel A p r τ F x y else 0) = 0 := by
    refine sum_eq_zero fun F hF => ?_
    by_cases hxF : x ∈ Potts.inst A p F
    · rcases (prior_nonneg G β lam hβ hlam F).lt_or_eq with hp | hp
      · have hyF : y ∉ Potts.inst A p F := fun hyF => hy' (mem_supp_of_inst hβ hlam hF hp hyF)
        rw [if_pos hxF, kf_moveKernel_eq_zero τ hxF hyF, mul_zero]
      · rw [← hp, zero_mul]
    · rw [if_neg hxF, mul_zero]
  rw [h0] at h
  exact (mul_eq_zero.mp h).resolve_left hW.ne'

theorem kf_kfull_eq_zero (hA : ∀ v, A v ⊆ range p)
    (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1) (hlam : ∀ v, 0 ≤ lam v ∧ lam v ≤ 1)
    {x y : V → ℕ} (hx : x ∈ supp G β lam A p) (hy' : y ∉ supp G β lam A p) :
    kfull G β lam A p r x y = 0 :=
  kf_kernelWith_eq_zero hA hβ hlam (tauFull V) hx hy'

/-- The weighted action of the full kernel. -/
theorem kf_weight_mul_apply (hA : ∀ v, A v ⊆ range p) {x : V → ℕ} (hx : x ∈ states A p)
    (g : (V → ℕ) → ℝ) :
    weight G β lam A p x * ∑ y ∈ states A p, kfull G β lam A p r x y * g y =
      ∑ F ∈ flags G, prior G β lam F * (if x ∈ Potts.inst A p F then
        1 / 2 * g x + 1 / 2 * ((∑ a : Fin (2 ^ r), ∑ b : Fin (2 ^ r),
          hat (hard F.1) (flagList A p F.2) g x a b ∅) / 4 ^ r) else 0) := by
  rw [mul_sum]
  have h1 : ∀ y ∈ states A p, weight G β lam A p x * (kfull G β lam A p r x y * g y) =
      ∑ F ∈ flags G, prior G β lam F *
        (if x ∈ Potts.inst A p F then moveKernel A p r (tauFull V) F x y * g y else 0) := by
    intro y _
    rw [← mul_assoc, kf_weight_mul_kfull hA hx, sum_mul]
    refine sum_congr rfl fun F _ => ?_
    split_ifs <;> ring
  rw [sum_congr rfl h1, Finset.sum_comm (s := states A p)]
  refine sum_congr rfl fun F _ => ?_
  rw [← mul_sum]
  congr 1
  split_ifs with hxF
  · exact kf_sum_moveKernel_full F hx g
  · exact sum_const_zero

/-- The Dirichlet form of the full kernel at a supported state. -/
theorem kf_dir_full (hA : ∀ v, A v ⊆ range p) (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hlam : ∀ v, 0 ≤ lam v ∧ lam v ≤ 1) (f : (V → ℕ) → ℝ) {x : V → ℕ}
    (hx : x ∈ supp G β lam A p) :
    weight G β lam A p x * f x *
        (f x - markovApply (supp G β lam A p) (kfull G β lam A p r) f x) =
      f x * (∑ F ∈ flags G, prior G β lam F * (if x ∈ Potts.inst A p F then
        ∑ a : Fin (2 ^ r), ∑ b : Fin (2 ^ r),
          (f x - hat (hard F.1) (flagList A p F.2) f x a b ∅) else 0)) / (2 * 4 ^ r) := by
  have hxs : x ∈ states A p := supp_subset hx
  have happ : markovApply (supp G β lam A p) (kfull G β lam A p r) f x =
      ∑ y ∈ states A p, kfull G β lam A p r x y * f y := by
    unfold markovApply
    refine sum_subset supp_subset fun y _ hy' => ?_
    rw [kf_kfull_eq_zero hA hβ hlam hx hy', zero_mul]
  have hW : weight G β lam A p x * f x =
      ∑ F ∈ flags G, prior G β lam F * (if x ∈ Potts.inst A p F then f x else 0) := by
    unfold weight
    rw [sum_mul]
    refine sum_congr rfl fun F _ => ?_
    split_ifs <;> ring
  have hM := kf_weight_mul_apply (G := G) (β := β) (lam := lam) (r := r) hA hxs f
  have h4 : (0 : ℝ) < 4 ^ r := by positivity
  have hS : ∀ F : Finset (Sym2 V) × Finset V,
      ∑ a : Fin (2 ^ r), ∑ b : Fin (2 ^ r), (f x - hat (hard F.1) (flagList A p F.2) f x a b ∅) =
        4 ^ r * f x - ∑ a : Fin (2 ^ r), ∑ b : Fin (2 ^ r),
          hat (hard F.1) (flagList A p F.2) f x a b ∅ := by
    intro F
    simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rw [show (4 : ℝ) ^ r = 2 ^ r * 2 ^ r by rw [← mul_pow]; norm_num]
    ring
  rw [happ]
  calc weight G β lam A p x * f x * (f x - ∑ y ∈ states A p, kfull G β lam A p r x y * f y) =
      f x * (weight G β lam A p x * f x -
        weight G β lam A p x * ∑ y ∈ states A p, kfull G β lam A p r x y * f y) := by ring
    _ = _ := by
      rw [hW, hM, ← sum_sub_distrib, mul_div_assoc, sum_div]
      congr 1
      refine sum_congr rfl fun F _ => ?_
      split_ifs
      · rw [hS F]
        field_simp
        ring
      · simp

/-- Exchanging the sums over supported states and over instances. -/
theorem kf_swap (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hlam : ∀ v, 0 ≤ lam v ∧ lam v ≤ 1) (f : (V → ℕ) → ℝ)
    (h : Finset (Sym2 V) × Finset V → (V → ℕ) → ℝ) :
    ∑ x ∈ supp G β lam A p, f x * ∑ F ∈ flags G, prior G β lam F *
        (if x ∈ Potts.inst A p F then h F x else 0) =
      ∑ F ∈ flags G, prior G β lam F * ∑ x ∈ Potts.inst A p F, f x * h F x := by
  simp only [mul_sum]
  rw [Finset.sum_comm (s := supp G β lam A p)]
  refine sum_congr rfl fun F hF => ?_
  rcases (prior_nonneg G β lam hβ hlam F).lt_or_eq with hp | hp
  · have hsub : Potts.inst A p F ⊆ supp G β lam A p :=
      fun y hy => mem_supp_of_inst hβ hlam hF hp hy
    rw [← sum_subset hsub]
    · refine sum_congr rfl fun x hx => ?_
      rw [if_pos hx]
      ring
    · intro x _ hx
      rw [if_neg hx]
      ring
  · simp [← hp]

/-- The full refresh has at least the Dirichlet form of the threshold chain. -/
theorem kf_cmp (hA : ∀ v, A v ⊆ range p) (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hlam : ∀ v, 0 ≤ lam v ∧ lam v ≤ 1) (hr : p + Fintype.card V ≤ 2 ^ r)
    (f : (V → ℕ) → ℝ) :
    ∑ x ∈ supp G β lam A p, f x * avgGen G β lam A p (fun _ => 1) f x / 4 ^ r ≤
      ∑ x ∈ supp G β lam A p, weight G β lam A p x * f x *
        (f x - markovApply (supp G β lam A p) (kfull G β lam A p r) f x) := by
  have hL : ∀ D : Finset V, palette (flagList A p D) ⊆ range (2 ^ r) := fun D =>
    (palette_flagList_subset hA D).trans (range_subset_range.mpr hr)
  have hl : ∀ x ∈ supp G β lam A p, f x * avgGen G β lam A p (fun _ => 1) f x / 4 ^ r =
      f x * (∑ F ∈ flags G, prior G β lam F * (if x ∈ Potts.inst A p F then
        ∑ a : Fin (2 ^ r), ∑ b : Fin (2 ^ r),
          pairOp (hard F.1) (flagList A p F.2) (fun _ => 1) f x a b else 0)) / (2 * 4 ^ r) := by
    intro x _
    unfold avgGen
    have h : ∀ F ∈ flags G, prior G β lam F * (if x ∈ Potts.inst A p F then
        gen (hard F.1) (flagList A p F.2) (fun _ => 1) f x else 0) =
          prior G β lam F * (if x ∈ Potts.inst A p F then
            ∑ a : Fin (2 ^ r), ∑ b : Fin (2 ^ r),
              pairOp (hard F.1) (flagList A p F.2) (fun _ => 1) f x a b else 0) / 2 := by
      intro F _
      rw [sum_pairOp_fin _ _ (hL F.2) f x]
      split_ifs <;> ring
    rw [sum_congr rfl h, ← sum_div]
    ring
  have hr' : ∀ x ∈ supp G β lam A p, weight G β lam A p x * f x *
      (f x - markovApply (supp G β lam A p) (kfull G β lam A p r) f x) =
        f x * (∑ F ∈ flags G, prior G β lam F * (if x ∈ Potts.inst A p F then
          ∑ a : Fin (2 ^ r), ∑ b : Fin (2 ^ r),
            (f x - hat (hard F.1) (flagList A p F.2) f x a b ∅) else 0)) / (2 * 4 ^ r) :=
    fun x hx => kf_dir_full hA hβ hlam f hx
  rw [sum_congr rfl hl, sum_congr rfl hr', ← sum_div, ← sum_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [kf_swap hβ hlam f, kf_swap hβ hlam f]
  refine sum_le_sum fun F _ => mul_le_mul_of_nonneg_left ?_ (prior_nonneg G β lam hβ hlam F)
  exact kf_inst_le_sum (hard F.1) (flagList A p F.2) f r

end Chain

/-! ### The three statements -/

-- `hr` is not needed for the full refresh; it is kept so that the binders match `kernel_lazy`.
set_option linter.unusedVariables false in
theorem kfull_lazy (G : SimpleGraph V) [DecidableRel G.Adj] (β : Sym2 V → ℝ) (lam : V → ℝ)
    (A : V → Finset ℕ) (p r : ℕ) (hA : ∀ v, A v ⊆ range p)
    (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hlam : ∀ v, 0 ≤ lam v ∧ lam v ≤ 1) (hr : p + Fintype.card V ≤ 2 ^ r) :
    Lazy (supp G β lam A p) (weight G β lam A p) (kfull G β lam A p r) := by
  have hst : Stoch (states A p) (kfull G β lam A p r) :=
    kernelWith_stoch A p r (edgeProb_mem hβ) (siteProb_mem p hlam) kf_tauFull_nonneg
      kf_sum_tauFull_one
  refine ⟨fun x hx => (mem_filter.mp hx).2, fun x hx y hy => (hst x (supp_subset hx)).1 y
    (supp_subset hy), fun x hx => ?_, fun x hx y hy => ?_, fun x _ => ?_⟩
  · rw [← (hst x (supp_subset hx)).2]
    refine sum_subset supp_subset fun y _ hy' => ?_
    exact kf_kfull_eq_zero hA hβ hlam hx hy'
  · rw [kf_weight_mul_kfull hA (supp_subset hx), kf_weight_mul_kfull hA (supp_subset hy)]
    refine sum_congr rfl fun F _ => ?_
    congr 1
    by_cases hxF : x ∈ Potts.inst A p F <;> by_cases hyF : y ∈ Potts.inst A p F
    · rw [if_pos hxF, if_pos hyF, kf_moveKernel_full_symm]
    · rw [if_pos hxF, if_neg hyF, kf_moveKernel_eq_zero _ hxF hyF]
    · rw [if_neg hxF, if_pos hyF, kf_moveKernel_eq_zero _ hyF hxF]
    · rw [if_neg hxF, if_neg hyF]
  · exact half_le_kernelWith A p r (edgeProb_mem hβ) (siteProb_mem p hlam) kf_tauFull_nonneg x

/-- Spectral gap of the full-refresh chain: at least that of the threshold chain. -/
theorem kfull_gap (G : SimpleGraph V) [DecidableRel G.Adj] (β : Sym2 V → ℝ) (lam : V → ℝ)
    (A : V → Finset ℕ) (p r : ℕ) (hA : ∀ v, A v ⊆ range p)
    (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hlam : ∀ v, 0 < lam v ∧ lam v ≤ 1) (hr : p + Fintype.card V ≤ 2 ^ r) {a : ℝ}
    (ha : 0 < a) (hs : ∀ i, Movable A lam i → a ≤ effSpare G β A i + lam i) :
    WGap (supp G β lam A p) (weight G β lam A p) (kfull G β lam A p r) (a / (2 * 4 ^ r)) := by
  have hlam' : ∀ v, 0 ≤ lam v ∧ lam v ≤ 1 := fun v => ⟨(hlam v).1.le, (hlam v).2⟩
  intro f
  have hP := poincare_supp hA hβ hlam ha hs f
  have hc := kf_cmp hA hβ hlam' hr f
  refine le_trans ?_ hc
  have h4 : (0 : ℝ) < 4 ^ r := by positivity
  rw [← sum_div, le_div_iff₀ h4]
  calc a / (2 * 4 ^ r) * (∑ x ∈ supp G β lam A p, weight G β lam A p x * f x ^ 2 -
        (∑ x ∈ supp G β lam A p, weight G β lam A p x * f x) ^ 2 /
          ∑ x ∈ supp G β lam A p, weight G β lam A p x) * 4 ^ r =
      a * (∑ x ∈ supp G β lam A p, weight G β lam A p x * f x ^ 2 -
        (∑ x ∈ supp G β lam A p, weight G β lam A p x * f x) ^ 2 /
          ∑ x ∈ supp G β lam A p, weight G β lam A p x) / 2 := by
        field_simp
    _ ≤ _ := by linarith

/-- `ℓ¹` mixing of the full-refresh chain from the all-blank state. -/
theorem kfull_l1 {G : SimpleGraph V} [DecidableRel G.Adj] {β : Sym2 V → ℝ} {lam : V → ℝ}
    {A : V → Finset ℕ} {p r : ℕ} (hA : ∀ v, A v ⊆ range p)
    (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hlam : ∀ v, 0 < lam v ∧ lam v ≤ 1) (hr : p + Fintype.card V ≤ 2 ^ r)
    {l₀ : ℝ} (hl₀ : 0 < l₀) (hl : ∀ v, l₀ ≤ lam v) {Q : ℕ} (hQ : ∀ v, (A v).card ≤ Q)
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hs : ∀ i, Movable A lam i → a ≤ effSpare G β A i + lam i)
    {η : ℝ} (hη : 0 < η) {t : ℕ}
    (ht : 2 * 4 ^ r / a * (Fintype.card V * Real.log ((Q + 1) / l₀) +
      2 * Real.log (1 / η)) ≤ t) :
    ∑ y ∈ supp G β lam A p, |markovPow (supp G β lam A p) (kfull G β lam A p r) t (blank p) y -
      weight G β lam A p y / ∑ z ∈ supp G β lam A p, weight G β lam A p z| ≤ 2 * η := by
  have hlam' : ∀ v, 0 ≤ lam v ∧ lam v ≤ 1 := fun v => ⟨(hlam v).1.le, (hlam v).2⟩
  have h4 : (1 : ℝ) ≤ 4 ^ r := one_le_pow₀ (by norm_num)
  have hγ : 0 < a / (2 * 4 ^ r) := by positivity
  have hγ1 : a / (2 * 4 ^ r) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  refine (kfull_lazy G β lam A p r hA hβ hlam' hr).l1_le
    (kfull_gap G β lam A p r hA hβ hlam hr ha hs) hγ hγ1 (blank_mem_supp hA hβ hlam) hη ?_
  have hlog := log_partition_div_blank_le hA hβ hlam hl₀ hl hQ (G := G) (β := β)
  set X := Real.log ((∑ y ∈ supp G β lam A p, weight G β lam A p y) /
    weight G β lam A p (blank p)) with hX
  have hexp : (X + 2 * Real.log (1 / η)) / (a / (2 * 4 ^ r)) =
      2 * 4 ^ r / a * (X + 2 * Real.log (1 / η)) := by
    field_simp
  rw [hexp]
  refine le_trans ?_ ht
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end Forest.Est
