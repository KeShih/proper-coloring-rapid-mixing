import Proofs.EstIdeal
import Proofs.EstMeans

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Est
open Forest Forest.Estimator Forest.Bit

/-!
# Est: the law of one batch (Lemma `count:partial`, "Estimating the product")

`oneBatchD` (the ideal mirror of `Setup.oneBatch`) multiplies an initial product `z₀` by the
sample means of `L` ratios, each averaged over `J` independent samples.  Here the batch is
abstracted as `batchD vs k J P Y z₀` (`oneBatchD_eq_batchD`), with arbitrary sample laws `P v j`
and ratio functions `Y v j`, and two facts of the proof of Lemma `count:partial` are proved:

* `batch_chebyshev`: with exact samples (`P v j` probability distributions) and ratios valued in
  `[1/2, 1]`, the estimate is unbiased and its relative error exceeds `a` with probability at most
  `(exp (4 V / J) - 1) / a²`, where `V` bounds the sum of the variances;
* `batch_hybrid`: replacing the sample laws `P v j` by `P' v j` changes the probability of any
  event by at most `J ∑_{v,j} ‖P v j - P' v j‖₁` (the hybrid argument, one sample at a time).

Expectations under an `FDist` are `FDist.E`, and `FDist.l1` is the `ℓ¹` distance of the weights;
`FDist.mass_le_add_l1` compares masses.  The per-stage variance bound
`Var Y ≤ (1 - E Y)(E Y - 1/2)` is `bl_var_le_of_mem_Icc`.
-/

/-! ### Expectations and `ℓ¹` distances. -/

namespace FDist

/-- Expectation of `φ` under the weights of `D`. -/
def E {α : Type} (D : FDist α) (φ : α → ℝ) : ℝ := ∑ a ∈ D.supp, D.w a * φ a

/-- The `ℓ¹` distance between the weights of `D` and `D'`. -/
def l1 {α : Type} (D D' : FDist α) : ℝ := ∑ a ∈ D.supp ∪ D'.supp, |D.w a - D'.w a|

end FDist

theorem bl_E_eq {α : Type} (D : FDist α) (φ : α → ℝ) {T : Finset α} (hT : D.supp ⊆ T) :
    D.E φ = ∑ a ∈ T, D.w a * φ a := by
  unfold FDist.E
  refine Finset.sum_subset hT fun a _ ha => ?_
  rw [D.zero_of_notMem a ha, zero_mul]

theorem bl_E_dirac {α : Type} (a : α) (φ : α → ℝ) : (FDist.dirac a).E φ = φ a := by
  unfold FDist.E
  change ∑ b ∈ ({a} : Finset α), (if b = a then (1:ℝ) else 0) * φ b = φ a
  rw [Finset.sum_singleton, if_pos rfl, one_mul]

theorem bl_E_bind {α β : Type} (D : FDist α) (f : α → FDist β) (φ : β → ℝ) :
    (D.bind f).E φ = ∑ a ∈ D.supp, D.w a * (f a).E φ := by
  have h : (D.bind f).E φ = ∑ b ∈ D.supp.biUnion (fun a => (f a).supp),
      (∑ a ∈ D.supp, D.w a * (f a).w b) * φ b := rfl
  rw [h]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [bl_E_eq (f a) φ (T := D.supp.biUnion (fun a => (f a).supp))
    (fun b hb => Finset.mem_biUnion.mpr ⟨a, ha, hb⟩), Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

theorem bl_E_bind_dirac {α β : Type} (D : FDist α) (g : α → β) (φ : β → ℝ) :
    (D.bind fun a => FDist.dirac (g a)).E φ = D.E (fun a => φ (g a)) := by
  rw [bl_E_bind]
  unfold FDist.E
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← FDist.E, bl_E_dirac]

theorem bl_E_const {α : Type} (D : FDist α) (c : ℝ) : D.E (fun _ => c) = c * D.total := by
  unfold FDist.E FDist.total
  rw [FDist.mass_true, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

theorem bl_E_add {α : Type} (D : FDist α) (φ ψ : α → ℝ) :
    D.E (fun a => φ a + ψ a) = D.E φ + D.E ψ := by
  unfold FDist.E
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by ring

theorem bl_E_smul {α : Type} (D : FDist α) (c : ℝ) (φ : α → ℝ) :
    D.E (fun a => c * φ a) = c * D.E φ := by
  unfold FDist.E
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

theorem bl_E_mul_const {α : Type} (D : FDist α) (φ : α → ℝ) (c : ℝ) :
    D.E (fun a => φ a * c) = D.E φ * c := by
  unfold FDist.E
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => by ring

theorem bl_E_div_const {α : Type} (D : FDist α) (φ : α → ℝ) (c : ℝ) :
    D.E (fun a => φ a / c) = D.E φ / c := by
  simp_rw [div_eq_mul_inv]
  exact bl_E_mul_const D φ c⁻¹

theorem bl_E_mono {α : Type} (D : FDist α) {φ ψ : α → ℝ} (h : ∀ a ∈ D.supp, φ a ≤ ψ a) :
    D.E φ ≤ D.E ψ :=
  Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (h a ha) (D.nonneg a)

theorem bl_E_nonneg {α : Type} (D : FDist α) {φ : α → ℝ} (h : ∀ a ∈ D.supp, 0 ≤ φ a) :
    0 ≤ D.E φ :=
  Finset.sum_nonneg fun a ha => mul_nonneg (D.nonneg a) (h a ha)

theorem bl_le_E {α : Type} (D : FDist α) (hD : D.total = 1) {φ : α → ℝ} (c : ℝ)
    (h : ∀ a ∈ D.supp, c ≤ φ a) : c ≤ D.E φ := by
  have h1 := bl_E_mono D (φ := fun _ => c) h
  rwa [bl_E_const, hD, mul_one] at h1

theorem bl_E_le {α : Type} (D : FDist α) (hD : D.total = 1) {φ : α → ℝ} (c : ℝ)
    (h : ∀ a ∈ D.supp, φ a ≤ c) : D.E φ ≤ c := by
  have h1 := bl_E_mono D (ψ := fun _ => c) h
  rwa [bl_E_const, hD, mul_one] at h1

/-- `E[(X - m)²] = E[X²] - 2 m E[X] + m²` for a probability distribution. -/
theorem bl_E_sq_sub {α : Type} (D : FDist α) (hD : D.total = 1) (X : α → ℝ) (m : ℝ) :
    D.E (fun a => (X a - m) ^ 2) = D.E (fun a => X a ^ 2) - 2 * m * D.E X + m ^ 2 := by
  have h : (fun a => (X a - m) ^ 2) = fun a => (X a ^ 2 + (-2 * m) * X a) + m ^ 2 := by
    funext a
    ring
  rw [h, bl_E_add, bl_E_add, bl_E_smul, bl_E_const, hD]
  ring

/-- Variances are nonnegative. -/
theorem bl_var_nonneg {α : Type} (D : FDist α) (hD : D.total = 1) (X : α → ℝ) :
    0 ≤ D.E (fun a => X a ^ 2) - D.E X ^ 2 := by
  have h1 := bl_E_sq_sub D hD X (D.E X)
  have h2 : 0 ≤ D.E (fun a => (X a - D.E X) ^ 2) := bl_E_nonneg D fun a _ => sq_nonneg _
  nlinarith [h1, h2]

/-- **The per-stage variance bound**: for values in `[1/2, 1]`, averaging
`(1 - Y)(Y - 1/2) ≥ 0` gives `Var Y ≤ (1 - E Y)(E Y - 1/2)`. -/
theorem bl_var_le_of_mem_Icc {α : Type} (D : FDist α) (hD : D.total = 1) (Y : α → ℝ)
    (hY : ∀ x ∈ D.supp, 1 / 2 ≤ Y x ∧ Y x ≤ 1) :
    D.E (fun x => Y x ^ 2) - D.E Y ^ 2 ≤ (1 - D.E Y) * (D.E Y - 1 / 2) := by
  have h1 : D.E (fun x => Y x ^ 2) ≤ D.E (fun x => 3 / 2 * Y x + (-1 / 2)) :=
    bl_E_mono D fun x hx => by nlinarith [hY x hx]
  have h2 : D.E (fun x => 3 / 2 * Y x + (-1 / 2)) = 3 / 2 * D.E Y + (-1 / 2) := by
    rw [bl_E_add D (fun x => 3 / 2 * Y x) (fun _ => -1 / 2), bl_E_smul, bl_E_const, hD, mul_one]
  nlinarith [h1, h2]

/-- **Chebyshev's inequality** for an `FDist`. -/
theorem bl_chebyshev {α : Type} (D : FDist α) (X : α → ℝ) (m ε : ℝ) (hε : 0 < ε) :
    D.mass (fun a => ε < |X a - m|) ≤ D.E (fun a => (X a - m) ^ 2) / ε ^ 2 := by
  have hε2 : 0 < ε ^ 2 := by positivity
  rw [← bl_E_div_const, D.mass_eq _ (subset_refl _)]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases h : ε < |X a - m|
  · rw [if_pos h]
    have h1 : 1 ≤ (X a - m) ^ 2 / ε ^ 2 := by
      rw [le_div_iff₀ hε2, one_mul, ← sq_abs (X a - m)]
      nlinarith [abs_nonneg (X a - m)]
    calc D.w a = D.w a * 1 := (mul_one _).symm
      _ ≤ D.w a * ((X a - m) ^ 2 / ε ^ 2) := mul_le_mul_of_nonneg_left h1 (D.nonneg a)
  · rw [if_neg h]
    exact mul_nonneg (D.nonneg a) (by positivity)

/-! ### `ℓ¹` distances. -/

theorem bl_l1_eq {α : Type} (D D' : FDist α) {T : Finset α} (hT : D.supp ∪ D'.supp ⊆ T) :
    D.l1 D' = ∑ a ∈ T, |D.w a - D'.w a| := by
  unfold FDist.l1
  refine Finset.sum_subset hT fun a _ ha => ?_
  rw [Finset.mem_union, not_or] at ha
  rw [D.zero_of_notMem a ha.1, D'.zero_of_notMem a ha.2, sub_self, abs_zero]

theorem bl_l1_nonneg {α : Type} (D D' : FDist α) : 0 ≤ D.l1 D' :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem bl_l1_self {α : Type} (D : FDist α) : D.l1 D = 0 := by
  unfold FDist.l1
  exact Finset.sum_eq_zero fun a _ => by rw [sub_self, abs_zero]

/-- Masses differ by at most the `ℓ¹` distance. -/
theorem FDist.mass_le_add_l1 {α : Type} (D D' : FDist α) (S : α → Prop) :
    D.mass S ≤ D'.mass S + D.l1 D' := by
  rw [D.mass_eq S (T := D.supp ∪ D'.supp) Finset.subset_union_left,
    D'.mass_eq S (T := D.supp ∪ D'.supp) Finset.subset_union_right, FDist.l1,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases hS : S a
  · rw [if_pos hS, if_pos hS]
    linarith [le_abs_self (D.w a - D'.w a)]
  · rw [if_neg hS, if_neg hS, zero_add]
    exact abs_nonneg _

theorem bl_l1_triangle {α : Type} (D D' D'' : FDist α) : D.l1 D'' ≤ D.l1 D' + D'.l1 D'' := by
  have h1 : D.supp ∪ D''.supp ⊆ D.supp ∪ D'.supp ∪ D''.supp := by
    intro a ha
    simp only [Finset.mem_union] at ha ⊢
    tauto
  have h2 : D.supp ∪ D'.supp ⊆ D.supp ∪ D'.supp ∪ D''.supp := Finset.subset_union_left
  have h3 : D'.supp ∪ D''.supp ⊆ D.supp ∪ D'.supp ∪ D''.supp := by
    intro a ha
    simp only [Finset.mem_union] at ha ⊢
    tauto
  rw [bl_l1_eq D D'' h1, bl_l1_eq D D' h2, bl_l1_eq D' D'' h3, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => abs_sub_le _ _ _

/-- The sum of `D`'s weights over a superset of its support is its total mass. -/
theorem bl_sum_w_eq_total {β : Type} (D : FDist β) {U : Finset β} (hU : D.supp ⊆ U) :
    ∑ b ∈ U, D.w b = D.total := by
  unfold FDist.total
  rw [FDist.mass_true]
  symm
  exact Finset.sum_subset hU fun b _ hb => D.zero_of_notMem b hb

/-- Running the same kernel after two laws does not increase their `ℓ¹` distance. -/
theorem bl_l1_bind_left {α β : Type} (D D' : FDist α) (f : α → FDist β)
    (hf : ∀ a, (f a).total ≤ 1) : (D.bind f).l1 (D'.bind f) ≤ D.l1 D' := by
  have hw : ∀ E : FDist α, E.supp ⊆ D.supp ∪ D'.supp → ∀ b,
      (E.bind f).w b = ∑ a ∈ D.supp ∪ D'.supp, E.w a * (f a).w b := by
    intro E hE b
    change ∑ a ∈ E.supp, E.w a * (f a).w b = _
    refine Finset.sum_subset hE fun a _ ha => ?_
    rw [E.zero_of_notMem a ha, zero_mul]
  have hU : (D.bind f).supp ∪ (D'.bind f).supp
      ⊆ (D.supp ∪ D'.supp).biUnion fun a => (f a).supp := by
    intro b hb
    rw [Finset.mem_union] at hb
    rcases hb with hb | hb
    · obtain ⟨a, ha, hab⟩ := Finset.mem_biUnion.mp hb
      exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_union_left _ ha, hab⟩
    · obtain ⟨a, ha, hab⟩ := Finset.mem_biUnion.mp hb
      exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_union_right _ ha, hab⟩
  rw [bl_l1_eq _ _ hU]
  calc ∑ b ∈ (D.supp ∪ D'.supp).biUnion (fun a => (f a).supp),
        |(D.bind f).w b - (D'.bind f).w b|
      = ∑ b ∈ (D.supp ∪ D'.supp).biUnion (fun a => (f a).supp),
          |∑ a ∈ D.supp ∪ D'.supp, (D.w a - D'.w a) * (f a).w b| := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [hw D Finset.subset_union_left, hw D' Finset.subset_union_right,
          ← Finset.sum_sub_distrib]
        congr 1
        exact Finset.sum_congr rfl fun a _ => by ring
    _ ≤ ∑ b ∈ (D.supp ∪ D'.supp).biUnion (fun a => (f a).supp),
          ∑ a ∈ D.supp ∪ D'.supp, |D.w a - D'.w a| * (f a).w b := by
        refine Finset.sum_le_sum fun b _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine le_of_eq (Finset.sum_congr rfl fun a _ => ?_)
        rw [abs_mul, abs_of_nonneg ((f a).nonneg b)]
    _ = ∑ a ∈ D.supp ∪ D'.supp, |D.w a - D'.w a|
          * ∑ b ∈ (D.supp ∪ D'.supp).biUnion (fun a => (f a).supp), (f a).w b := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]
    _ ≤ ∑ a ∈ D.supp ∪ D'.supp, |D.w a - D'.w a| := by
        refine Finset.sum_le_sum fun a ha => ?_
        rw [bl_sum_w_eq_total (f a) (fun b hb => Finset.mem_biUnion.mpr ⟨a, ha, hb⟩)]
        calc |D.w a - D'.w a| * (f a).total ≤ |D.w a - D'.w a| * 1 :=
              mul_le_mul_of_nonneg_left (hf a) (abs_nonneg _)
          _ = |D.w a - D'.w a| := mul_one _
    _ = D.l1 D' := (bl_l1_eq D D' (subset_refl _)).symm

/-- Running two kernels after the same law: the `ℓ¹` distance is at most the average distance of
the kernels. -/
theorem bl_l1_bind_right {α β : Type} (D : FDist α) (f f' : α → FDist β) :
    (D.bind f).l1 (D.bind f') ≤ ∑ a ∈ D.supp, D.w a * (f a).l1 (f' a) := by
  have hU : (D.bind f).supp ∪ (D.bind f').supp
      ⊆ D.supp.biUnion fun a => (f a).supp ∪ (f' a).supp := by
    intro b hb
    rw [Finset.mem_union] at hb
    rcases hb with hb | hb
    · obtain ⟨a, ha, hab⟩ := Finset.mem_biUnion.mp hb
      exact Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_union_left _ hab⟩
    · obtain ⟨a, ha, hab⟩ := Finset.mem_biUnion.mp hb
      exact Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_union_right _ hab⟩
  rw [bl_l1_eq _ _ hU]
  calc ∑ b ∈ D.supp.biUnion (fun a => (f a).supp ∪ (f' a).supp),
        |(D.bind f).w b - (D.bind f').w b|
      = ∑ b ∈ D.supp.biUnion (fun a => (f a).supp ∪ (f' a).supp),
          |∑ a ∈ D.supp, D.w a * ((f a).w b - (f' a).w b)| := by
        refine Finset.sum_congr rfl fun b _ => ?_
        change |∑ a ∈ D.supp, D.w a * (f a).w b - ∑ a ∈ D.supp, D.w a * (f' a).w b| = _
        rw [← Finset.sum_sub_distrib]
        congr 1
        exact Finset.sum_congr rfl fun a _ => by ring
    _ ≤ ∑ b ∈ D.supp.biUnion (fun a => (f a).supp ∪ (f' a).supp),
          ∑ a ∈ D.supp, D.w a * |(f a).w b - (f' a).w b| := by
        refine Finset.sum_le_sum fun b _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine le_of_eq (Finset.sum_congr rfl fun a _ => ?_)
        rw [abs_mul, abs_of_nonneg (D.nonneg a)]
    _ = ∑ a ∈ D.supp, D.w a * ∑ b ∈ D.supp.biUnion (fun a => (f a).supp ∪ (f' a).supp),
          |(f a).w b - (f' a).w b| := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]
    _ = ∑ a ∈ D.supp, D.w a * (f a).l1 (f' a) := by
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [bl_l1_eq (f a) (f' a)
          (Finset.subset_biUnion_of_mem (fun a => (f a).supp ∪ (f' a).supp) ha)]

/-- One hybrid step for a bind. -/
theorem bl_l1_bind {α β : Type} (D D' : FDist α) (f f' : α → FDist β)
    (hf : ∀ a, (f a).total ≤ 1) :
    (D.bind f).l1 (D'.bind f') ≤ D.l1 D' + ∑ a ∈ D'.supp, D'.w a * (f a).l1 (f' a) :=
  (bl_l1_triangle _ (D'.bind f) _).trans
    (add_le_add (bl_l1_bind_left D D' f hf) (bl_l1_bind_right D' f f'))

theorem bl_l1_map {α β : Type} (D D' : FDist α) (g : α → β) :
    (D.bind fun a => FDist.dirac (g a)).l1 (D'.bind fun a => FDist.dirac (g a)) ≤ D.l1 D' :=
  bl_l1_bind_left D D' _ fun _ => le_of_eq (FDist.total_dirac _)

/-- The hybrid argument for independent coordinates: the `ℓ¹` distance of two product laws is at
most the sum of the coordinatewise distances. -/
theorem bl_l1_mapM {σ β : Type} (xs : List σ) (F F' : σ → FDist β)
    (hF : ∀ x, (F x).total = 1) (hF' : ∀ x, (F' x).total = 1) :
    (FDist.mapM xs F).l1 (FDist.mapM xs F') ≤ (xs.map fun x => (F x).l1 (F' x)).sum := by
  induction xs with
  | nil =>
    rw [FDist.mapM.eq_1, FDist.mapM.eq_1, bl_l1_self, List.map_nil, List.sum_nil]
  | cons x xs ih =>
    rw [FDist.mapM.eq_2, FDist.mapM.eq_2, List.map_cons, List.sum_cons]
    refine (bl_l1_bind _ _ _ _ fun b => le_of_eq (id_total_bind_one (id_total_mapM xs F hF)
      fun _ _ => FDist.total_dirac _)).trans (add_le_add le_rfl ?_)
    exact bl_E_le (F' x) (hF' x) _ fun b _ => (bl_l1_map _ _ _).trans ih

/-! ### The generic batch. -/

/-- The sample mean of `J` independent draws of `Y` under `P`. -/
def meanD {α : Type} (J : ℕ) (P : FDist α) (Y : α → ℚ) : FDist ℚ :=
  (FDist.mapM (List.range J) fun _ => P.bind fun x => FDist.dirac (Y x)).bind
    fun ys => FDist.dirac (ys.sum / J)

/-- One batch: `z₀` times the product, over sites `v ∈ vs` and stages `j < k`, of the sample
means of `Y v j` under `P v j`, all independent. -/
def batchD {σ α : Type} (vs : List σ) (k J : ℕ) (P : σ → ℕ → FDist α) (Y : σ → ℕ → α → ℚ)
    (z₀ : ℚ) : FDist ℚ :=
  (FDist.mapM vs fun v =>
      (FDist.mapM (List.range k) (fun j => meanD J (P v j) (Y v j))).bind fun byStage =>
        FDist.dirac byStage.prod).bind
    fun bySite => FDist.dirac (z₀ * bySite.prod)

/-- `oneBatchD` is a generic batch. -/
theorem oneBatchD_eq_batchD (s : Estimator.Setup) :
    oneBatchD s = batchD (s.remainder.sort (· ≤ ·)) s.k s.J (sampleD s)
      (fun v j x => s.siteSum v (j+1) x / s.siteSum v j x)
      (∏ i ∈ s.remainder, ((s.g.L i).card + s.blankWeight : ℚ)) := rfl

theorem bl_total_meanD {α : Type} (J : ℕ) (P : FDist α) (hP : P.total = 1) (Y : α → ℚ) :
    (meanD J P Y).total = 1 :=
  id_total_bind_one (id_total_mapM _ _ fun _ =>
      id_total_bind_one hP fun _ _ => FDist.total_dirac _)
    fun _ _ => FDist.total_dirac _

theorem bl_total_batchD {σ α : Type} (vs : List σ) (k J : ℕ) (P : σ → ℕ → FDist α)
    (hP : ∀ v j, (P v j).total = 1) (Y : σ → ℕ → α → ℚ) (z₀ : ℚ) :
    (batchD vs k J P Y z₀).total = 1 :=
  id_total_bind_one (id_total_mapM _ _ fun v =>
      id_total_bind_one (id_total_mapM _ _ fun j => bl_total_meanD J (P v j) (hP v j) (Y v j))
        fun _ _ => FDist.total_dirac _)
    fun _ _ => FDist.total_dirac _

/-! ### Moments. -/

theorem bl_E_mapM_cons {σ β : Type} (x : σ) (xs : List σ) (F : σ → FDist β)
    (φ : List β → ℝ) :
    (FDist.mapM (x :: xs) F).E φ
      = (F x).E (fun b => (FDist.mapM xs F).E (fun bs => φ (b :: bs))) := by
  rw [FDist.mapM.eq_2, bl_E_bind]
  change _ = ∑ b ∈ (F x).supp, (F x).w b * _
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [bl_E_bind_dirac]

/-- **Independence**: a multiplicative function of the product of independent coordinates has
expectation the product of the expectations. -/
theorem bl_E_mapM_prod {σ : Type} (xs : List σ) (F : σ → FDist ℚ) (h : ℚ → ℝ) (h1 : h 1 = 1)
    (hmul : ∀ x y, h (x * y) = h x * h y) :
    (FDist.mapM xs F).E (fun bs => h bs.prod) = (xs.map fun x => (F x).E h).prod := by
  induction xs with
  | nil =>
    rw [FDist.mapM.eq_1, bl_E_dirac, List.prod_nil, h1, List.map_nil, List.prod_nil]
  | cons x xs ih =>
    rw [bl_E_mapM_cons, List.map_cons, List.prod_cons]
    simp_rw [List.prod_cons, hmul, bl_E_smul, ih]
    exact bl_E_mul_const _ _ _

/-- First moment of a sum of i.i.d. draws. -/
theorem bl_E_mapM_sum {σ : Type} (xs : List σ) (G : FDist ℚ) (hG : G.total = 1) :
    (FDist.mapM xs fun _ => G).E (fun ys => ((ys.sum : ℚ) : ℝ))
      = xs.length * G.E (fun y => (y : ℝ)) := by
  induction xs with
  | nil =>
    rw [FDist.mapM.eq_1, bl_E_dirac, List.sum_nil, List.length_nil]
    push_cast
    ring
  | cons x xs ih =>
    rw [bl_E_mapM_cons]
    simp_rw [List.sum_cons, Rat.cast_add, bl_E_add, ih, bl_E_const,
      id_total_mapM xs (fun _ => G) (fun _ => hG), mul_one]
    rw [hG, List.length_cons]
    push_cast
    ring

/-- Second moment of a sum of i.i.d. draws. -/
theorem bl_E_mapM_sum_sq {σ : Type} (xs : List σ) (G : FDist ℚ) (hG : G.total = 1) :
    (FDist.mapM xs fun _ => G).E (fun ys => ((ys.sum : ℚ) : ℝ) ^ 2)
      = xs.length * G.E (fun y => (y : ℝ) ^ 2)
        + xs.length * (xs.length - 1) * G.E (fun y => (y : ℝ)) ^ 2 := by
  induction xs with
  | nil =>
    rw [FDist.mapM.eq_1, bl_E_dirac, List.sum_nil, List.length_nil]
    push_cast
    ring
  | cons x xs ih =>
    rw [bl_E_mapM_cons]
    have hT := id_total_mapM xs (fun _ => G) (fun _ => hG)
    have hb : ∀ b : ℚ, (FDist.mapM xs fun _ => G).E (fun bs => (((b :: bs).sum : ℚ) : ℝ) ^ 2)
        = (b : ℝ) ^ 2 + 2 * (b : ℝ) * (xs.length * G.E (fun y => (y : ℝ)))
          + (xs.length * G.E (fun y => (y : ℝ) ^ 2)
            + xs.length * (xs.length - 1) * G.E (fun y => (y : ℝ)) ^ 2) := by
      intro b
      have e : (fun bs : List ℚ => (((b :: bs).sum : ℚ) : ℝ) ^ 2)
          = fun bs => ((b : ℝ) ^ 2 + (2 * (b : ℝ)) * ((bs.sum : ℚ) : ℝ))
            + ((bs.sum : ℚ) : ℝ) ^ 2 := by
        funext bs
        rw [List.sum_cons, Rat.cast_add]
        ring
      rw [e, bl_E_add, bl_E_add, bl_E_const, hT, mul_one, bl_E_smul, bl_E_mapM_sum xs G hG, ih]
    simp_rw [hb]
    have e2 : (fun b : ℚ => (b : ℝ) ^ 2 + 2 * (b : ℝ) * (xs.length * G.E (fun y => (y : ℝ)))
          + (xs.length * G.E (fun y => (y : ℝ) ^ 2)
            + xs.length * (xs.length - 1) * G.E (fun y => (y : ℝ)) ^ 2))
        = fun b : ℚ => ((b : ℝ) ^ 2 + (2 * (xs.length * G.E (fun y => (y : ℝ)))) * (b : ℝ))
          + (xs.length * G.E (fun y => (y : ℝ) ^ 2)
            + xs.length * (xs.length - 1) * G.E (fun y => (y : ℝ)) ^ 2) := by
      funext b
      ring
    rw [e2, bl_E_add, bl_E_add, bl_E_smul, bl_E_const, hG, List.length_cons]
    push_cast
    ring

theorem bl_E_meanD {α : Type} (J : ℕ) (hJ : 0 < J) (P : FDist α) (hP : P.total = 1)
    (Y : α → ℚ) :
    (meanD J P Y).E (fun z => (z : ℝ)) = P.E (fun x => (Y x : ℝ)) := by
  have hG : (P.bind fun x => FDist.dirac (Y x)).total = 1 :=
    id_total_bind_one hP fun _ _ => FDist.total_dirac _
  unfold meanD
  rw [bl_E_bind_dirac]
  have e : (fun ys : List ℚ => ((ys.sum / J : ℚ) : ℝ)) = fun ys => ((ys.sum : ℚ) : ℝ) / J := by
    funext ys
    push_cast
    ring
  rw [e, bl_E_div_const, bl_E_mapM_sum _ _ hG, bl_E_bind_dirac, List.length_range]
  have hJ' : (J : ℝ) ≠ 0 := by positivity
  field_simp

theorem bl_E_meanD_sq {α : Type} (J : ℕ) (hJ : 0 < J) (P : FDist α) (hP : P.total = 1)
    (Y : α → ℚ) :
    (meanD J P Y).E (fun z => (z : ℝ) ^ 2)
      = P.E (fun x => (Y x : ℝ)) ^ 2
        + (P.E (fun x => (Y x : ℝ) ^ 2) - P.E (fun x => (Y x : ℝ)) ^ 2) / J := by
  have hG : (P.bind fun x => FDist.dirac (Y x)).total = 1 :=
    id_total_bind_one hP fun _ _ => FDist.total_dirac _
  unfold meanD
  rw [bl_E_bind_dirac]
  have e : (fun ys : List ℚ => ((ys.sum / J : ℚ) : ℝ) ^ 2)
      = fun ys => ((ys.sum : ℚ) : ℝ) ^ 2 / (J : ℝ) ^ 2 := by
    funext ys
    push_cast
    ring
  rw [e, bl_E_div_const, bl_E_mapM_sum_sq _ _ hG, bl_E_bind_dirac, bl_E_bind_dirac,
    List.length_range]
  have hJ' : (J : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- Moments of the output of a batch, for a multiplicative test function. -/
theorem bl_E_batchD {σ α : Type} (vs : List σ) (k J : ℕ) (P : σ → ℕ → FDist α)
    (Y : σ → ℕ → α → ℚ) (z₀ : ℚ) (h : ℚ → ℝ) (h1 : h 1 = 1)
    (hmul : ∀ x y, h (x * y) = h x * h y) :
    (batchD vs k J P Y z₀).E h
      = h z₀ * (vs.map fun v => ((List.range k).map fun j =>
          (meanD J (P v j) (Y v j)).E h).prod).prod := by
  unfold batchD
  rw [bl_E_bind_dirac]
  simp_rw [hmul z₀, bl_E_smul]
  rw [bl_E_mapM_prod _ _ h h1 hmul]
  simp_rw [bl_E_bind_dirac, bl_E_mapM_prod _ _ h h1 hmul]

/-! ### Products over lists. -/

theorem bl_list_prod_nonneg {ι : Type} (l : List ι) (f : ι → ℝ) (h : ∀ i ∈ l, 0 ≤ f i) :
    0 ≤ (l.map f).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons]
    exact mul_nonneg (h i List.mem_cons_self) (ih fun j hj => h j (List.mem_cons_of_mem i hj))

theorem bl_list_prod_pos {ι : Type} (l : List ι) (f : ι → ℝ) (h : ∀ i ∈ l, 0 < f i) :
    0 < (l.map f).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons]
    exact mul_pos (h i List.mem_cons_self) (ih fun j hj => h j (List.mem_cons_of_mem i hj))

/-- If `0 ≤ q i ≤ μ i² exp (c d i)` then `∏ q ≤ (∏ μ)² exp (c ∑ d)`. -/
theorem bl_prod_le_sq_exp {ι : Type} (l : List ι) (q μ d : ι → ℝ) (c : ℝ)
    (h0 : ∀ i ∈ l, 0 ≤ q i) (h : ∀ i ∈ l, q i ≤ μ i ^ 2 * Real.exp (c * d i)) :
    (l.map q).prod ≤ (l.map μ).prod ^ 2 * Real.exp (c * (l.map d).sum) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    have hi := h i List.mem_cons_self
    have ih' := ih (fun j hj => h0 j (List.mem_cons_of_mem i hj))
      (fun j hj => h j (List.mem_cons_of_mem i hj))
    have hQ := bl_list_prod_nonneg l q fun j hj => h0 j (List.mem_cons_of_mem i hj)
    calc q i * (l.map q).prod
        ≤ (μ i ^ 2 * Real.exp (c * d i))
            * ((l.map μ).prod ^ 2 * Real.exp (c * (l.map d).sum)) :=
          mul_le_mul hi ih' hQ (by positivity)
      _ = (μ i * (l.map μ).prod) ^ 2 * Real.exp (c * (d i + (l.map d).sum)) := by
          rw [mul_add, Real.exp_add]
          ring

/-! ### Chebyshev for the batch with exact samples. -/

/-- One stage: with `E Y ≥ 1/2`, the second moment of the sample mean is at most
`μ² exp (4 Var Y / J)`. -/
theorem bl_meanD_sq_le {α : Type} (J : ℕ) (hJ : 0 < J) (P : FDist α) (hP : P.total = 1)
    (Y : α → ℚ) (hμ : 1 / 2 ≤ P.E (fun x => (Y x : ℝ))) :
    (meanD J P Y).E (fun z => (z : ℝ) ^ 2)
      ≤ P.E (fun x => (Y x : ℝ)) ^ 2 * Real.exp (4 / J
          * (P.E (fun x => (Y x : ℝ) ^ 2) - P.E (fun x => (Y x : ℝ)) ^ 2)) := by
  rw [bl_E_meanD_sq J hJ P hP Y]
  have hs := bl_var_nonneg P hP (fun x => (Y x : ℝ))
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  set μ := P.E (fun x => (Y x : ℝ))
  set s := P.E (fun x => (Y x : ℝ) ^ 2) - μ ^ 2
  have hsJ : 0 ≤ s / J := div_nonneg hs hJ'.le
  have h4 : 1 ≤ 4 * μ ^ 2 := by nlinarith
  have h1 : s / J ≤ μ ^ 2 * (4 / J * s) := by
    have e : μ ^ 2 * (4 / J * s) = (4 * μ ^ 2) * (s / J) := by ring
    rw [e]
    exact le_mul_of_one_le_left hsJ h4
  have h2 : 1 + 4 / J * s ≤ Real.exp (4 / J * s) := by
    linarith [Real.add_one_le_exp (4 / J * s)]
  have h3 : μ ^ 2 * (1 + 4 / J * s) ≤ μ ^ 2 * Real.exp (4 / J * s) :=
    mul_le_mul_of_nonneg_left h2 (sq_nonneg μ)
  nlinarith [h1, h3]

/-- **Chebyshev for one batch with exact samples.** The estimate is unbiased with mean
`m = z₀ ∏_{v,j} E[Y v j]`, and its relative error exceeds `a` with probability at most
`(exp (4 V / J) - 1) / a²`, where `V` bounds the sum of the stage variances. -/
theorem batch_chebyshev {σ α : Type} (vs : List σ) (k J : ℕ) (hJ : 0 < J)
    (P : σ → ℕ → FDist α) (hP : ∀ v j, (P v j).total = 1) (Y : σ → ℕ → α → ℚ)
    (hY : ∀ v j, ∀ x ∈ (P v j).supp, (1 / 2 : ℚ) ≤ Y v j x ∧ Y v j x ≤ 1)
    (V : ℝ)
    (hV : ((vs.map fun v => ((List.range k).map fun j =>
        (∑ x ∈ (P v j).supp, (P v j).w x * (Y v j x : ℝ) ^ 2)
          - (∑ x ∈ (P v j).supp, (P v j).w x * (Y v j x : ℝ)) ^ 2).sum).sum) ≤ V)
    (z₀ : ℚ) (hz₀ : 0 < z₀) (a : ℝ) (ha : 0 < a) :
    let m : ℝ := (z₀ : ℝ) * (vs.map fun v => ((List.range k).map fun j =>
        ∑ x ∈ (P v j).supp, (P v j).w x * (Y v j x : ℝ)).prod).prod
    (batchD vs k J P Y z₀).mass (fun z => a * m < |(z : ℝ) - m|)
      ≤ (Real.exp (4 * V / J) - 1) / a ^ 2 := by
  intro m
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  have hz : (0 : ℝ) < z₀ := by exact_mod_cast hz₀
  have hm : m = (z₀ : ℝ) * (vs.map fun v => ((List.range k).map fun j =>
      (P v j).E (fun x => (Y v j x : ℝ))).prod).prod := rfl
  have hV' : (vs.map fun v => ((List.range k).map fun j =>
      (P v j).E (fun x => (Y v j x : ℝ) ^ 2) - (P v j).E (fun x => (Y v j x : ℝ)) ^ 2).sum).sum
        ≤ V := hV
  have hμ : ∀ v j, 1 / 2 ≤ (P v j).E (fun x => (Y v j x : ℝ)) := fun v j =>
    bl_le_E _ (hP v j) _ fun x hx => by
      have h := (hY v j x hx).1
      have h' : ((1 / 2 : ℚ) : ℝ) ≤ (Y v j x : ℝ) := by exact_mod_cast h
      simpa using h'
  have hD := bl_total_batchD vs k J P hP Y z₀
  -- the mean
  have hE1 : (batchD vs k J P Y z₀).E (fun z => (z : ℝ)) = m := by
    rw [bl_E_batchD vs k J P Y z₀ (fun z => (z : ℝ)) Rat.cast_one
      (fun x y => Rat.cast_mul x y)]
    simp only [bl_E_meanD J hJ _ (hP _ _)]
    exact hm.symm
  have hM : 0 < (vs.map fun v => ((List.range k).map fun j =>
      (P v j).E (fun x => (Y v j x : ℝ))).prod).prod :=
    bl_list_prod_pos _ _ fun v _ => bl_list_prod_pos _ _ fun j _ => by linarith [hμ v j]
  have hm0 : 0 < m := by
    rw [hm]
    exact mul_pos hz hM
  -- the second moment
  have hE2 : (batchD vs k J P Y z₀).E (fun z => (z : ℝ) ^ 2)
      = (z₀ : ℝ) ^ 2 * (vs.map fun v => ((List.range k).map fun j =>
          (meanD J (P v j) (Y v j)).E (fun z => (z : ℝ) ^ 2)).prod).prod :=
    bl_E_batchD vs k J P Y z₀ (fun z => (z : ℝ) ^ 2) (by simp)
      (fun x y => by push_cast; ring)
  have hprod : (vs.map fun v => ((List.range k).map fun j =>
      (meanD J (P v j) (Y v j)).E (fun z => (z : ℝ) ^ 2)).prod).prod
        ≤ (vs.map fun v => ((List.range k).map fun j =>
            (P v j).E (fun x => (Y v j x : ℝ))).prod).prod ^ 2
          * Real.exp (4 / J * (vs.map fun v => ((List.range k).map fun j =>
            (P v j).E (fun x => (Y v j x : ℝ) ^ 2)
              - (P v j).E (fun x => (Y v j x : ℝ)) ^ 2).sum).sum) := by
    refine bl_prod_le_sq_exp vs _ _ _ _ (fun v _ => bl_list_prod_nonneg _ _ fun j _ =>
      bl_E_nonneg _ fun _ _ => sq_nonneg _) fun v _ => ?_
    exact bl_prod_le_sq_exp (List.range k) _ _ _ _
      (fun j _ => bl_E_nonneg _ fun _ _ => sq_nonneg _)
      fun j _ => bl_meanD_sq_le J hJ (P v j) (hP v j) (Y v j) (hμ v j)
  have hexp : Real.exp (4 / J * (vs.map fun v => ((List.range k).map fun j =>
      (P v j).E (fun x => (Y v j x : ℝ) ^ 2)
        - (P v j).E (fun x => (Y v j x : ℝ)) ^ 2).sum).sum) ≤ Real.exp (4 * V / J) := by
    rw [Real.exp_le_exp, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hJ']
    linarith
  have hEZ2 : (batchD vs k J P Y z₀).E (fun z => (z : ℝ) ^ 2) ≤ m ^ 2 * Real.exp (4 * V / J) := by
    rw [hE2, hm, mul_pow, mul_assoc]
    refine mul_le_mul_of_nonneg_left (hprod.trans ?_) (sq_nonneg _)
    exact mul_le_mul_of_nonneg_left hexp (sq_nonneg _)
  -- Chebyshev
  refine (bl_chebyshev _ (fun z : ℚ => (z : ℝ)) m (a * m) (mul_pos ha hm0)).trans ?_
  rw [bl_E_sq_sub _ hD, hE1, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hEZ2 (sq_nonneg a)]

/-! ### The hybrid bound. -/

theorem bl_l1_meanD {α : Type} (J : ℕ) (P P' : FDist α) (hP : P.total = 1)
    (hP' : P'.total = 1) (Y : α → ℚ) :
    (meanD J P Y).l1 (meanD J P' Y) ≤ J * P.l1 P' := by
  unfold meanD
  refine (bl_l1_map _ _ _).trans ((bl_l1_mapM _ (fun _ => P.bind fun x => FDist.dirac (Y x))
    (fun _ => P'.bind fun x => FDist.dirac (Y x))
    (fun _ => id_total_bind_one hP fun _ _ => FDist.total_dirac _)
    (fun _ => id_total_bind_one hP' fun _ _ => FDist.total_dirac _)).trans ?_)
  rw [List.map_const', List.sum_replicate, List.length_range, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left (bl_l1_map _ _ _) (Nat.cast_nonneg _)

theorem bl_l1_site {σ α : Type} (k J : ℕ) (P P' : σ → ℕ → FDist α)
    (hP : ∀ v j, (P v j).total = 1) (hP' : ∀ v j, (P' v j).total = 1)
    (Y : σ → ℕ → α → ℚ) (v : σ) :
    ((FDist.mapM (List.range k) fun j => meanD J (P v j) (Y v j)).bind fun byStage =>
        FDist.dirac byStage.prod).l1
      ((FDist.mapM (List.range k) fun j => meanD J (P' v j) (Y v j)).bind fun byStage =>
        FDist.dirac byStage.prod)
      ≤ J * ((List.range k).map fun j => (P v j).l1 (P' v j)).sum := by
  refine (bl_l1_map _ _ _).trans ((bl_l1_mapM _ _ _
    (fun j => bl_total_meanD J (P v j) (hP v j) (Y v j))
    (fun j => bl_total_meanD J (P' v j) (hP' v j) (Y v j))).trans ?_)
  rw [← List.sum_map_mul_left]
  exact List.sum_le_sum fun j _ => bl_l1_meanD J _ _ (hP v j) (hP' v j) (Y v j)

/-- **The hybrid bound.** Replacing every sample law `P v j` by `P' v j` changes the probability
of any event by at most `J ∑_{v,j} ‖P v j - P' v j‖₁`. -/
theorem batch_hybrid {σ α : Type} (vs : List σ) (k J : ℕ) (P P' : σ → ℕ → FDist α)
    (hP : ∀ v j, (P v j).total = 1) (hP' : ∀ v j, (P' v j).total = 1)
    (Y : σ → ℕ → α → ℚ) (z₀ : ℚ) (S : ℚ → Prop) :
    (batchD vs k J P Y z₀).mass S
      ≤ (batchD vs k J P' Y z₀).mass S
        + J * (vs.map fun v => ((List.range k).map fun j => (P v j).l1 (P' v j)).sum).sum := by
  refine (FDist.mass_le_add_l1 _ _ S).trans (add_le_add le_rfl ?_)
  unfold batchD
  refine (bl_l1_map _ _ _).trans ((bl_l1_mapM _ _ _
    (fun v => id_total_bind_one (id_total_mapM _ _ fun j =>
      bl_total_meanD J (P v j) (hP v j) (Y v j)) fun _ _ => FDist.total_dirac _)
    (fun v => id_total_bind_one (id_total_mapM _ _ fun j =>
      bl_total_meanD J (P' v j) (hP' v j) (Y v j)) fun _ _ => FDist.total_dirac _)).trans ?_)
  rw [← List.sum_map_mul_left]
  exact List.sum_le_sum fun v _ => bl_l1_site k J P P' hP hP' Y v

end Forest.Est
