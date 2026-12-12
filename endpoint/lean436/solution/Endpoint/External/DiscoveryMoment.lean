import Endpoint.External.DiscoveryBlocks
import Endpoint.ExploreWeights
import Endpoint.SupportBroad
import Endpoint.ReleaseMultiplicity

/-! # Island weights and their moments, `eq:weight` and `eq:moment`

For an island `Y` (a set of sites) and a labelled support `z = (A, B)`,
`islandWeight G q C Y z` is the weight `w_Y(z)` of `eq:weight`:
`2^{(|z| - 127)_+} ρ(A) ρ(B)` for disjoint independent `A, B ⊆ Y`, where
`ρ(∅) = 1` and `ρ(A) = (2/q) ∏_{v ∈ A \ {min A}} C/(D_v + 1)` with `D_v` the
internal nondegree in `Y` and `min A` a member of least `D` (the product does
not depend on how ties are broken). Other supports have weight zero. It
agrees with `Endpoint.Support.weight` on the induced graph (`islandWeight_eq`).

`eq:moment`: for `|Y| ≤ 2q` and every real `u`,
`Σ_z e^{u|z|} w_Y(z) ≤ B_u` and `Σ_{z ∋ v} e^{u|z|} w_Y(z) ≤ B_u / q` with the
explicit `B_u = momentB C u = (1 + 8 e^u e^{2 e^u C})² (1 + 2 e^u C)`,
independent of the island, the exterior and `q`. Proof: absorb `2^{(|z|-127)_+}`
into `a = 2e^u` per user; for a fixed class minimum `w` the other users are
candidates of `w` (`Endpoint.Release.candidates`), whose factors sum to at most
`C` (`candidate_sum`), so the class sum is `≤ 1 + |Y| (2a/q) e^{aC}`; a
specified hit is either the minimum or an extra user (`all_extras_hit`).
-/

open Finset

namespace Endpoint.External.Discovery

open Endpoint.External.Fine

variable {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]

/-- The nonneighbours of `v` inside `Y`, other than `v` (empty if `v ∉ Y`);
`D_v = |nonnb G Y v|` is the internal nondegree. -/
def nonnb (Y : Finset W) (v : W) : Finset W :=
  if v ∈ Y then (Y.erase v).filter fun w => ¬ G.Adj v w else ∅

/-- The class factor `ρ(A)`. -/
noncomputable def classW (q : ℕ) (C : ℝ) (Y A : Finset W) : ℝ :=
  if h : A.Nonempty then
    2 / (q : ℝ) * ∏ v ∈ A.erase (A.exists_min_image (fun v => (nonnb G Y v).card) h).choose,
      C / ((nonnb G Y v).card + 1)
  else 1

/-- The support weight `w_Y(z)` of `eq:weight`. -/
noncomputable def islandWeight (q : ℕ) (C : ℝ) (Y : Finset W) (z : Finset W × Finset W) : ℝ :=
  if z.1 ⊆ Y ∧ z.2 ⊆ Y ∧ Disjoint z.1 z.2 ∧ (∀ u ∈ z.1, ∀ v ∈ z.1, ¬ G.Adj u v) ∧
      (∀ u ∈ z.2, ∀ v ∈ z.2, ¬ G.Adj u v) then
    classW G q C Y z.1 * classW G q C Y z.2 * 2 ^ (z.1.card + z.2.card - 127)
  else 0

/-- The constant `B_u` of `eq:moment`. -/
noncomputable def momentB (C u : ℝ) : ℝ :=
  (1 + 8 * Real.exp u * Real.exp (2 * Real.exp u * C)) ^ 2 * (1 + 2 * Real.exp u * C)

variable {G}

theorem nonnb_symm {Y : Finset W} {v w : W} : w ∈ nonnb G Y v ↔ v ∈ nonnb G Y w := by
  have key : ∀ v w : W, w ∈ nonnb G Y v → v ∈ nonnb G Y w := by
    intro v w h
    unfold nonnb at h ⊢
    split_ifs at h with hv
    · obtain ⟨hw, hadj⟩ := mem_filter.mp h
      obtain ⟨hne, hwY⟩ := mem_erase.mp hw
      rw [if_pos hwY]
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨Ne.symm hne, hv⟩, fun h' => hadj h'.symm⟩
    · exact absurd h (Finset.notMem_empty w)
  exact ⟨key v w, key w v⟩

omit [Fintype W] in
private lemma classW_nonneg {q : ℕ} {C : ℝ} (hC : 0 ≤ C) (Y A : Finset W) :
    0 ≤ classW G q C Y A := by
  unfold classW
  split
  · exact mul_nonneg (by positivity) (prod_nonneg fun w _ => by positivity)
  · exact zero_le_one

theorem islandWeight_nonneg {q : ℕ} {C : ℝ} (hC : 0 ≤ C) (Y : Finset W)
    (z : Finset W × Finset W) : 0 ≤ islandWeight G q C Y z := by
  unfold islandWeight
  split
  · exact mul_nonneg (mul_nonneg (classW_nonneg hC Y _) (classW_nonneg hC Y _)) (by positivity)
  · exact le_rfl

/-- A support of positive weight is a pair of disjoint subsets of the island. -/
theorem islandWeight_support {q : ℕ} {C : ℝ} {Y : Finset W} {z : Finset W × Finset W}
    (h : islandWeight G q C Y z ≠ 0) : z.1 ⊆ Y ∧ z.2 ⊆ Y ∧ Disjoint z.1 z.2 := by
  unfold islandWeight at h
  split at h
  · rename_i hc
    exact ⟨hc.1, hc.2.1, hc.2.2.1⟩
  · exact absurd rfl h

theorem momentB_pos {C : ℝ} (hC : 0 ≤ C) (u : ℝ) : 1 ≤ momentB C u := by
  unfold momentB
  have h1 : 1 ≤ (1 + 8 * Real.exp u * Real.exp (2 * Real.exp u * C)) ^ 2 :=
    one_le_pow₀ (le_add_of_nonneg_right (by positivity))
  have h2 : 1 ≤ 1 + 2 * Real.exp u * C := le_add_of_nonneg_right (by positivity)
  exact one_le_mul_of_one_le_of_one_le h1 h2

theorem momentB_mono {C : ℝ} (hC : 0 ≤ C) {u u' : ℝ} (h : u ≤ u') :
    momentB C u ≤ momentB C u' := by
  unfold momentB
  have he : Real.exp u ≤ Real.exp u' := Real.exp_le_exp.mpr h
  gcongr

/-! ### The per-class sums at the level of `W` -/

variable (G) in
/-- Candidates of a class minimum `w`: nonneighbours in `Y` of nondegree at least `D_w`. -/
private def cand (Y : Finset W) (w : W) : Finset W :=
  (nonnb G Y w).filter fun v => (nonnb G Y w).card ≤ (nonnb G Y v).card

variable (G) in
private noncomputable def fct (Y : Finset W) (b : ℝ) (v : W) : ℝ :=
  b / ((nonnb G Y v).card + 1)

omit [Fintype W] in
private lemma fct_nonneg {Y : Finset W} {b : ℝ} (hb : 0 ≤ b) (v : W) : 0 ≤ fct G Y b v := by
  unfold fct; positivity

omit [Fintype W] in
private lemma card_mul_fct {Y : Finset W} {b : ℝ} (hb : 0 ≤ b) (v : W) :
    ((nonnb G Y v).card : ℝ) * fct G Y b v ≤ b := by
  unfold fct
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith

omit [Fintype W] in
private lemma cand_sum {Y : Finset W} {b : ℝ} (hb : 0 ≤ b) (w : W) :
    ∑ z ∈ cand G Y w, fct G Y b z ≤ b := by
  calc
    _ ≤ ∑ _z ∈ cand G Y w, fct G Y b w := by
      apply sum_le_sum
      intro z hz
      apply div_le_div_of_nonneg_left hb (by positivity)
      have : ((nonnb G Y w).card : ℝ) ≤ (nonnb G Y z).card := by
        exact_mod_cast (mem_filter.mp hz).2
      linarith
    _ = (cand G Y w).card * fct G Y b w := by simp
    _ ≤ (nonnb G Y w).card * fct G Y b w := by
      apply mul_le_mul_of_nonneg_right _ (fct_nonneg hb w)
      exact_mod_cast card_le_card (filter_subset _ _)
    _ ≤ _ := card_mul_fct hb w

omit [Fintype W] in
private lemma extras_sum {Y : Finset W} {b : ℝ} (hb : 0 ≤ b) {w : W} {S : Finset W}
    (hs : S ⊆ cand G Y w) :
    ∑ T ∈ S.powerset, ∏ z ∈ T, fct G Y b z ≤ Real.exp b := by
  rw [← prod_one_add]
  calc
    _ ≤ ∏ z ∈ S, Real.exp (fct G Y b z) := by
      apply prod_le_prod₀
      · exact fun z _ => add_nonneg zero_le_one (fct_nonneg hb z)
      · intro z _
        rw [add_comm]
        exact Real.add_one_le_exp _
    _ = _ := (Real.exp_sum S (fct G Y b)).symm
    _ ≤ _ := Real.exp_le_exp.mpr ((sum_le_sum_of_subset_of_nonneg hs
      (fun z _ _ => fct_nonneg hb z)).trans (cand_sum hb w))

omit [Fintype W] in
private lemma extras_hit {Y : Finset W} {b : ℝ} (hb : 0 ≤ b) (w v : W) :
    (∑ T ∈ (cand G Y w).powerset with v ∈ T, ∏ z ∈ T, fct G Y b z) ≤
      fct G Y b v * Real.exp b := by
  by_cases hv : v ∈ cand G Y w
  · have heq : ∑ T ∈ (cand G Y w).powerset with v ∈ T, ∏ z ∈ T, fct G Y b z =
        fct G Y b v * ∑ T ∈ ((cand G Y w).erase v).powerset, ∏ z ∈ T, fct G Y b z := by
      rw [mul_sum]
      symm
      apply sum_nbij (insert v)
      · intro T hT
        exact mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hv
          ((mem_powerset.mp hT).trans (erase_subset _ _))), mem_insert_self _ _⟩
      · intro T hT U hU he
        have h₁ : v ∉ T := fun h => notMem_erase _ _ ((mem_powerset.mp hT) h)
        have h₂ : v ∉ U := fun h => notMem_erase _ _ ((mem_powerset.mp hU) h)
        simpa [h₁, h₂] using congrArg (fun S : Finset W => S.erase v) he
      · intro T hT
        obtain ⟨ht, hv⟩ := mem_filter.mp hT
        refine ⟨T.erase v, mem_powerset.mpr ?_, insert_erase hv⟩
        exact erase_subset_erase _ (mem_powerset.mp ht)
      · intro T hT
        have ht : v ∉ T := fun h => notMem_erase _ _ ((mem_powerset.mp hT) h)
        exact (prod_insert ht).symm
    rw [heq]
    exact mul_le_mul_of_nonneg_left (extras_sum hb (erase_subset _ _)) (fct_nonneg hb _)
  · have he : ((cand G Y w).powerset.filter fun T => v ∈ T) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro T hT
      exact hv ((mem_powerset.mp (mem_filter.mp hT).1) (mem_filter.mp hT).2)
    rw [he, sum_empty]
    exact mul_nonneg (fct_nonneg hb _) (Real.exp_pos _).le

omit [Fintype W] in
private lemma nonnb_self {Y : Finset W} (v : W) : v ∉ nonnb G Y v := by
  unfold nonnb
  split
  · exact fun h => notMem_erase v Y (mem_filter.mp h).1
  · exact Finset.notMem_empty v

/-- A specified site is either the class minimum or an extra user of a minimum among its
nonneighbours. -/
private lemma all_extras_hit {Y : Finset W} {b : ℝ} (hb : 0 ≤ b) (v : W) :
    (∑ w ∈ Y, ∑ T ∈ (cand G Y w).powerset with v ∈ insert w T, ∏ z ∈ T, fct G Y b z) ≤
      (1 + b) * Real.exp b := by
  calc
    _ ≤ ∑ w ∈ Y, ((if w = v then Real.exp b else 0) +
        if w ∈ nonnb G Y v then fct G Y b v * Real.exp b else 0) := by
      apply sum_le_sum
      intro w _
      by_cases hw : w = v
      · subst w
        rw [if_pos rfl, if_neg (nonnb_self v), add_zero]
        simpa using (extras_sum hb (w := v) (Subset.refl (cand G Y v)))
      · rw [if_neg hw, zero_add]
        have hne : v ≠ w := Ne.symm hw
        by_cases hn : w ∈ nonnb G Y v
        · rw [if_pos hn]
          simpa only [mem_insert, hne, false_or] using (extras_hit hb w v)
        · rw [if_neg hn]
          have he : ((cand G Y w).powerset.filter fun T => v ∈ insert w T) = ∅ := by
            apply eq_empty_of_forall_notMem
            intro T hT
            obtain ⟨ht, hi⟩ := mem_filter.mp hT
            exact hn (nonnb_symm.mp (mem_filter.mp
              ((mem_powerset.mp ht) ((mem_insert.mp hi).resolve_left hne))).1)
          rw [he, sum_empty]
    _ ≤ Real.exp b + (nonnb G Y v).card * (fct G Y b v * Real.exp b) := by
      rw [sum_add_distrib]
      apply add_le_add
      · rw [sum_ite_eq']
        split
        · exact le_rfl
        · exact (Real.exp_pos _).le
      · rw [← sum_filter, sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _
          (mul_nonneg (fct_nonneg hb v) (Real.exp_pos _).le)
        exact_mod_cast card_le_card (fun x hx => (mem_filter.mp hx).2)
    _ ≤ _ := by
      rw [← mul_assoc, add_mul, one_mul]
      exact add_le_add_right (mul_le_mul_of_nonneg_right
        (card_mul_fct hb v) (Real.exp_pos _).le) _

omit [Fintype W] in
/-- Charging each class to its possible minima: `A ↦ A.erase w` is injective on classes
containing `w`. -/
private lemma swap_bound (Y : Finset W) (K : W → Finset W) (S : Finset (Finset W))
    (Φ : W → Finset W → ℝ) (hΦ : ∀ w T, 0 ≤ Φ w T) :
    ∑ A ∈ S, ∑ w ∈ Y, (if w ∈ A ∧ A.erase w ⊆ K w then Φ w (A.erase w) else 0) ≤
      ∑ w ∈ Y, ∑ T ∈ (K w).powerset, Φ w T := by
  rw [sum_comm]
  apply sum_le_sum
  intro w _
  rw [← sum_filter]
  have hinj : Set.InjOn (fun A : Finset W => A.erase w)
      ↑(S.filter fun A => w ∈ A ∧ A.erase w ⊆ K w) := by
    intro A hA B hB h
    have ha := (mem_filter.mp (mem_coe.mp hA)).2.1
    have hb := (mem_filter.mp (mem_coe.mp hB)).2.1
    rw [← insert_erase ha, ← insert_erase hb]
    exact congrArg (insert w) h
  rw [← sum_image (f := Φ w) hinj]
  apply sum_le_sum_of_subset_of_nonneg
  · intro T hT
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hT
    exact mem_powerset.mpr (mem_filter.mp hA).2.2
  · intros; exact hΦ _ _

omit [Fintype W] in
private lemma classW_spec {q : ℕ} {C : ℝ} {Y A : Finset W} (hA : A.Nonempty) :
    ∃ m ∈ A, (∀ v ∈ A, (nonnb G Y m).card ≤ (nonnb G Y v).card) ∧
      classW G q C Y A = 2 / (q : ℝ) * ∏ v ∈ A.erase m, C / ((nonnb G Y v).card + 1) := by
  obtain ⟨hm, hmin⟩ := (A.exists_min_image (fun v => (nonnb G Y v).card) hA).choose_spec
  exact ⟨_, hm, hmin, by unfold classW; rw [dif_pos hA]⟩

omit [Fintype W] in
/-- One independent class, charged to its chosen minimum `m`: the other users are candidates
of `m`, and `ρ(A) a^{|A|} = (2a/q) ∏_{A \ m} aC/(D_v+1)`. -/
private lemma class_le {q : ℕ} {C a : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C) {Y A : Finset W}
    (P : Finset W → Prop) [DecidablePred P]
    (hA : A.Nonempty) (hY : A ⊆ Y) (hi : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) :
    (if P A then classW G q C Y A * a ^ A.card else 0) ≤
      ∑ w ∈ Y, (if w ∈ A ∧ A.erase w ⊆ cand G Y w then
        (if P (insert w (A.erase w)) then
          2 * a / q * ∏ z ∈ A.erase w, fct G Y (a * C) z else 0) else 0) := by
  obtain ⟨m, hm, hmin, hcw⟩ := classW_spec (G := G) (q := q) (C := C) (Y := Y) hA
  have hsub : A.erase m ⊆ cand G Y m := by
    intro v hv
    obtain ⟨hne, hvA⟩ := mem_erase.mp hv
    refine mem_filter.mpr ⟨?_, hmin v hvA⟩
    unfold nonnb
    rw [if_pos (hY hm)]
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨hne, hY hvA⟩, hi m hm v hvA⟩
  have heq : classW G q C Y A * a ^ A.card =
      2 * a / q * ∏ z ∈ A.erase m, fct G Y (a * C) z := by
    obtain ⟨k, hk⟩ : ∃ k, A.card = k + 1 :=
      ⟨A.card - 1, (Nat.sub_add_cancel (card_pos.mpr hA)).symm⟩
    have hk' : (A.erase m).card = k := by rw [card_erase_of_mem hm, hk, Nat.add_sub_cancel]
    rw [hcw, hk]
    unfold fct
    simp_rw [mul_div_assoc a C]
    rw [prod_mul_distrib, prod_const, hk', pow_succ]
    ring
  have hnn : ∀ w ∈ Y, 0 ≤ (if w ∈ A ∧ A.erase w ⊆ cand G Y w then
      (if P (insert w (A.erase w)) then
        2 * a / q * ∏ z ∈ A.erase w, fct G Y (a * C) z else 0) else (0 : ℝ)) := by
    intro w _
    split_ifs
    · exact mul_nonneg (by positivity)
        (prod_nonneg fun z _ => fct_nonneg (mul_nonneg ha hC) z)
    · exact le_rfl
    · exact le_rfl
  refine le_trans (le_of_eq ?_) (single_le_sum hnn (hY hm))
  rw [if_pos (show m ∈ A ∧ A.erase m ⊆ cand G Y m from ⟨hm, hsub⟩), insert_erase hm, heq]

variable (G) in
/-- The class sum term `ρ(A) a^{|A|}` for an independent `A ⊆ Y`, zero otherwise. -/
private noncomputable def hcl (q : ℕ) (C a : ℝ) (Y A : Finset W) : ℝ :=
  if A ⊆ Y ∧ (∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) then classW G q C Y A * a ^ A.card else 0

private lemma hcl_nonneg {q : ℕ} {C a : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C) (Y A : Finset W) :
    0 ≤ hcl G q C a Y A := by
  unfold hcl
  split
  · exact mul_nonneg (classW_nonneg hC Y A) (pow_nonneg ha _)
  · exact le_rfl

/-- The class sum: `Σ_A ρ(A) a^{|A|} ≤ 1 + |Y| (2a/q) e^{aC}`. -/
private lemma class_total {q : ℕ} {C a : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C) (Y : Finset W) :
    ∑ A : Finset W, hcl G q C a Y A ≤ 1 + Y.card * (2 * a / q * Real.exp (a * C)) := by
  have hb : 0 ≤ a * C := mul_nonneg ha hC
  have hΦ : ∀ (w : W) (T : Finset W), 0 ≤ 2 * a / q * ∏ z ∈ T, fct G Y (a * C) z :=
    fun w T => mul_nonneg (by positivity) (prod_nonneg fun z _ => fct_nonneg hb z)
  calc ∑ A : Finset W, hcl G q C a Y A
      ≤ ∑ A : Finset W, ((if A = ∅ then 1 else 0) +
          ∑ w ∈ Y, (if w ∈ A ∧ A.erase w ⊆ cand G Y w then
            2 * a / q * ∏ z ∈ A.erase w, fct G Y (a * C) z else 0)) := by
        apply sum_le_sum
        intro A _
        have hnn : 0 ≤ ∑ w ∈ Y, (if w ∈ A ∧ A.erase w ⊆ cand G Y w then
            2 * a / q * ∏ z ∈ A.erase w, fct G Y (a * C) z else (0 : ℝ)) :=
          sum_nonneg fun w _ => by
            split_ifs <;> first
            | exact le_rfl
            | exact mul_nonneg (by positivity) (prod_nonneg fun z _ => fct_nonneg hb z)
        have h0 : (0 : ℝ) ≤ if A = ∅ then 1 else 0 := by split_ifs <;> norm_num
        unfold hcl
        by_cases hv : A ⊆ Y ∧ (∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
        · rw [if_pos hv]
          by_cases he : A = ∅
          · subst he
            simp [classW]
          · have h := class_le (G := G) (q := q) ha hC (fun _ => True)
              (nonempty_iff_ne_empty.mpr he) hv.1 hv.2
            simp only [if_true] at h
            linarith
        · rw [if_neg hv]
          linarith
    _ = 1 + ∑ A : Finset W, ∑ w ∈ Y, (if w ∈ A ∧ A.erase w ⊆ cand G Y w then
            2 * a / q * ∏ z ∈ A.erase w, fct G Y (a * C) z else 0) := by
        rw [sum_add_distrib, sum_ite_eq']
        simp
    _ ≤ 1 + ∑ w ∈ Y, ∑ T ∈ (cand G Y w).powerset, 2 * a / q * ∏ z ∈ T, fct G Y (a * C) z := by
        apply add_le_add_right
        exact swap_bound Y (cand G Y) univ (fun w T => 2 * a / q * ∏ z ∈ T, fct G Y (a * C) z) hΦ
    _ ≤ 1 + ∑ _w ∈ Y, 2 * a / q * Real.exp (a * C) := by
        apply add_le_add_right
        apply sum_le_sum
        intro w _
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (extras_sum hb (Subset.refl _)) (by positivity)
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- The class sum with a specified user `v`: at most `(2a/q)(1 + aC) e^{aC}`. -/
private lemma class_hit {q : ℕ} {C a : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C) (Y : Finset W) (v : W) :
    ∑ A : Finset W, (if v ∈ A then hcl G q C a Y A else 0) ≤
      2 * a / q * ((1 + a * C) * Real.exp (a * C)) := by
  have hb : 0 ≤ a * C := mul_nonneg ha hC
  have hΦ : ∀ (w : W) (T : Finset W), 0 ≤ (if v ∈ insert w T then
      2 * a / q * ∏ z ∈ T, fct G Y (a * C) z else 0) := by
    intro w T
    split_ifs
    · exact mul_nonneg (by positivity) (prod_nonneg fun z _ => fct_nonneg hb z)
    · exact le_rfl
  calc ∑ A : Finset W, (if v ∈ A then hcl G q C a Y A else 0)
      ≤ ∑ A : Finset W, ∑ w ∈ Y, (if w ∈ A ∧ A.erase w ⊆ cand G Y w then
          (if v ∈ insert w (A.erase w) then
            2 * a / q * ∏ z ∈ A.erase w, fct G Y (a * C) z else 0) else 0) := by
        apply sum_le_sum
        intro A _
        have hnn : 0 ≤ ∑ w ∈ Y, (if w ∈ A ∧ A.erase w ⊆ cand G Y w then
            (if v ∈ insert w (A.erase w) then
              2 * a / q * ∏ z ∈ A.erase w, fct G Y (a * C) z else 0) else (0 : ℝ)) :=
          sum_nonneg fun w _ => by
            split_ifs <;> first
            | exact le_rfl
            | exact mul_nonneg (by positivity) (prod_nonneg fun z _ => fct_nonneg hb z)
        unfold hcl
        by_cases hvA : v ∈ A
        · by_cases hv : A ⊆ Y ∧ (∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
          · rw [if_pos hv]
            exact class_le (G := G) (q := q) ha hC (fun B => v ∈ B) ⟨v, hvA⟩ hv.1 hv.2
          · rw [if_pos hvA, if_neg hv]
            exact hnn
        · rw [if_neg hvA]
          exact hnn
    _ ≤ ∑ w ∈ Y, ∑ T ∈ (cand G Y w).powerset, (if v ∈ insert w T then
          2 * a / q * ∏ z ∈ T, fct G Y (a * C) z else 0) :=
        swap_bound Y (cand G Y) univ (fun w T => if v ∈ insert w T then
          2 * a / q * ∏ z ∈ T, fct G Y (a * C) z else 0) hΦ
    _ = 2 * a / q * ∑ w ∈ Y, ∑ T ∈ (cand G Y w).powerset with v ∈ insert w T,
          ∏ z ∈ T, fct G Y (a * C) z := by
        rw [mul_sum]
        apply sum_congr rfl
        intro w _
        rw [sum_filter, mul_sum]
        apply sum_congr rfl
        intro T _
        split_ifs <;> simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (all_extras_hit hb v) (by positivity)

/-- Per support: the weight with `e^{u|z|}` is at most the product of the two class terms
at `a = 2e^u` (this absorbs `2^{(|z|-127)_+}`). -/
private lemma term_le {q : ℕ} {C : ℝ} (hC : 0 ≤ C) (Y : Finset W) (u : ℝ)
    (z : Finset W × Finset W) :
    islandWeight G q C Y z * Real.exp (u * (rows z).card) ≤
      hcl G q C (2 * Real.exp u) Y z.1 * hcl G q C (2 * Real.exp u) Y z.2 := by
  have ha : 0 ≤ 2 * Real.exp u := by positivity
  unfold islandWeight
  split_ifs with h
  · obtain ⟨h1, h2, hd, hi1, hi2⟩ := h
    have hr : (rows z).card = z.1.card + z.2.card := card_union_of_disjoint hd
    unfold hcl
    rw [if_pos ⟨h1, hi1⟩, if_pos ⟨h2, hi2⟩, hr, mul_comm u, Real.exp_nat_mul]
    have hc1 := classW_nonneg (G := G) (q := q) hC Y z.1
    have hc2 := classW_nonneg (G := G) (q := q) hC Y z.2
    have hp : (2 : ℝ) ^ (z.1.card + z.2.card - 127) ≤ 2 ^ (z.1.card + z.2.card) :=
      pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
    calc classW G q C Y z.1 * classW G q C Y z.2 * 2 ^ (z.1.card + z.2.card - 127) *
          Real.exp u ^ (z.1.card + z.2.card)
        ≤ classW G q C Y z.1 * classW G q C Y z.2 * 2 ^ (z.1.card + z.2.card) *
          Real.exp u ^ (z.1.card + z.2.card) := by gcongr
      _ = _ := by rw [mul_pow, mul_pow, pow_add, pow_add]; ring
  · rw [zero_mul]
    exact mul_nonneg (hcl_nonneg ha hC Y _) (hcl_nonneg ha hC Y _)

omit [Fintype W] [DecidableEq W] in
private lemma sum_prod_mul [Fintype W] (f g : Finset W → ℝ) :
    ∑ z : Finset W × Finset W, f z.1 * g z.2 = (∑ A, f A) * (∑ B, g B) := by
  rw [Fintype.sum_prod_type, sum_mul_sum]

omit [Fintype W] [DecidableEq W] in
/-- `|Y| (2a/q) e^{aC} ≤ 4a e^{aC}` at `a = 2e^u` when `|Y| ≤ 2q`. -/
private lemma island_card_le {q : ℕ} (hq : 0 < q) {C : ℝ} {Y : Finset W}
    (hY : Y.card ≤ 2 * q) (u : ℝ) :
    (Y.card : ℝ) * (2 * (2 * Real.exp u) / q * Real.exp (2 * Real.exp u * C)) ≤
      8 * Real.exp u * Real.exp (2 * Real.exp u * C) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hY' : (Y.card : ℝ) ≤ 2 * q := by exact_mod_cast hY
  calc (Y.card : ℝ) * (2 * (2 * Real.exp u) / q * Real.exp (2 * Real.exp u * C))
      ≤ (2 * q) * (2 * (2 * Real.exp u) / q * Real.exp (2 * Real.exp u * C)) := by gcongr
    _ = _ := by field_simp; ring

/-- `eq:moment`, unrestricted sum. -/
theorem moment_total {q : ℕ} (hq : 0 < q) {C : ℝ} (hC : 0 ≤ C) {Y : Finset W}
    (hY : Y.card ≤ 2 * q) (u : ℝ) :
    ∑ z : Finset W × Finset W, islandWeight G q C Y z * Real.exp (u * (rows z).card) ≤
      momentB C u := by
  have ha : 0 ≤ 2 * Real.exp u := by positivity
  have hS := class_total (G := G) (q := q) ha hC Y
  have hS0 : 0 ≤ ∑ A : Finset W, hcl G q C (2 * Real.exp u) Y A :=
    sum_nonneg fun A _ => hcl_nonneg ha hC Y A
  have hY' := island_card_le (C := C) hq hY u
  have h : ∑ A : Finset W, hcl G q C (2 * Real.exp u) Y A ≤
      1 + 8 * Real.exp u * Real.exp (2 * Real.exp u * C) := by linarith
  calc ∑ z : Finset W × Finset W, islandWeight G q C Y z * Real.exp (u * (rows z).card)
      ≤ ∑ z : Finset W × Finset W,
          hcl G q C (2 * Real.exp u) Y z.1 * hcl G q C (2 * Real.exp u) Y z.2 :=
        sum_le_sum fun z _ => term_le hC Y u z
    _ = (∑ A : Finset W, hcl G q C (2 * Real.exp u) Y A) *
          (∑ B : Finset W, hcl G q C (2 * Real.exp u) Y B) := sum_prod_mul _ _
    _ ≤ (1 + 8 * Real.exp u * Real.exp (2 * Real.exp u * C)) *
          (1 + 8 * Real.exp u * Real.exp (2 * Real.exp u * C)) :=
        mul_le_mul h h hS0 (by positivity)
    _ ≤ momentB C u := by
        unfold momentB
        rw [← sq]
        exact le_mul_of_one_le_right (sq_nonneg _) (le_add_of_nonneg_right (by positivity))

/-- `eq:moment`, with a specified hit `v`. -/
theorem moment_hit {q : ℕ} (hq : 0 < q) {C : ℝ} (hC : 0 ≤ C) {Y : Finset W}
    (hY : Y.card ≤ 2 * q) (u : ℝ) (v : W) :
    Endpoint.Explore.hit (islandWeight G q C Y) rows u v ≤ momentB C u / q := by
  have ha : 0 ≤ 2 * Real.exp u := by positivity
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hS := class_total (G := G) (q := q) ha hC Y
  have hH := class_hit (G := G) (q := q) ha hC Y v
  have hS0 : 0 ≤ ∑ A : Finset W, hcl G q C (2 * Real.exp u) Y A :=
    sum_nonneg fun A _ => hcl_nonneg ha hC Y A
  have hH0 : 0 ≤ ∑ A : Finset W, (if v ∈ A then hcl G q C (2 * Real.exp u) Y A else 0) :=
    sum_nonneg fun A _ => by
      split_ifs
      · exact hcl_nonneg ha hC Y A
      · exact le_rfl
  have hY' := island_card_le (C := C) hq hY u
  have h : ∑ A : Finset W, hcl G q C (2 * Real.exp u) Y A ≤
      1 + 8 * Real.exp u * Real.exp (2 * Real.exp u * C) := by linarith
  have e1 := sum_prod_mul (fun A => if v ∈ A then hcl G q C (2 * Real.exp u) Y A else 0)
    (fun B => hcl G q C (2 * Real.exp u) Y B)
  have e2 := sum_prod_mul (fun A => hcl G q C (2 * Real.exp u) Y A)
    (fun B => if v ∈ B then hcl G q C (2 * Real.exp u) Y B else 0)
  unfold Endpoint.Explore.hit
  rw [sum_filter]
  calc ∑ z : Finset W × Finset W, (if v ∈ rows z then
        islandWeight G q C Y z * Real.exp (u * (rows z).card) else 0)
      ≤ ∑ z : Finset W × Finset W,
          ((if v ∈ z.1 then hcl G q C (2 * Real.exp u) Y z.1 else 0) *
              hcl G q C (2 * Real.exp u) Y z.2 +
            hcl G q C (2 * Real.exp u) Y z.1 *
              (if v ∈ z.2 then hcl G q C (2 * Real.exp u) Y z.2 else 0)) := by
        apply sum_le_sum
        intro z _
        have ht := term_le (G := G) (q := q) hC Y u z
        have h1 := hcl_nonneg (G := G) (q := q) ha hC Y z.1
        have h2 := hcl_nonneg (G := G) (q := q) ha hC Y z.2
        by_cases hr : v ∈ rows z
        · rw [if_pos hr]
          by_cases hv1 : v ∈ z.1
          · rw [if_pos hv1]
            have : 0 ≤ hcl G q C (2 * Real.exp u) Y z.1 *
                (if v ∈ z.2 then hcl G q C (2 * Real.exp u) Y z.2 else 0) := by
              apply mul_nonneg h1
              split_ifs
              · exact h2
              · exact le_rfl
            linarith
          · have hv2 : v ∈ z.2 := (mem_union.mp hr).resolve_left hv1
            rw [if_neg hv1, if_pos hv2, zero_mul, zero_add]
            exact ht
        · have hv1 : v ∉ z.1 := fun h => hr (mem_union_left _ h)
          have hv2 : v ∉ z.2 := fun h => hr (mem_union_right _ h)
          rw [if_neg hr, if_neg hv1, if_neg hv2]
          simp
    _ = 2 * ((∑ A : Finset W, (if v ∈ A then hcl G q C (2 * Real.exp u) Y A else 0)) *
          (∑ B : Finset W, hcl G q C (2 * Real.exp u) Y B)) := by
        rw [sum_add_distrib, e1, e2]
        ring
    _ ≤ 2 * ((2 * (2 * Real.exp u) / q * ((1 + 2 * Real.exp u * C) *
            Real.exp (2 * Real.exp u * C))) *
          (1 + 8 * Real.exp u * Real.exp (2 * Real.exp u * C))) := by
        gcongr
    _ = 8 * Real.exp u * Real.exp (2 * Real.exp u * C) *
          (1 + 8 * Real.exp u * Real.exp (2 * Real.exp u * C)) *
          (1 + 2 * Real.exp u * C) / q := by ring
    _ ≤ (1 + 8 * Real.exp u * Real.exp (2 * Real.exp u * C)) ^ 2 *
          (1 + 2 * Real.exp u * C) / q := by
        have hX : 0 ≤ 8 * Real.exp u * Real.exp (2 * Real.exp u * C) := by positivity
        have hb : 0 ≤ 1 + 2 * Real.exp u * C := by positivity
        apply div_le_div_of_nonneg_right _ hq'.le
        apply mul_le_mul_of_nonneg_right _ hb
        nlinarith
    _ = momentB C u / q := by unfold momentB; ring

/-! ### Agreement with `Endpoint.Support.weight` on the induced graph -/

omit [Fintype W] in
/-- Nondegree in the induced graph is the internal nondegree. -/
private lemma card_nonneighbors_inside (Y : Finset W) (w : ↥(Y : Set W)) :
    (Endpoint.Support.nonneighbors (Endpoint.Order.inside G Y) w).card =
      (nonnb G Y w.1).card := by
  rw [← card_map (Function.Embedding.subtype _)]
  congr 1
  ext x
  have hw : w.1 ∈ Y := mem_coe.mp w.2
  simp only [Endpoint.Support.nonneighbors, mem_map, mem_filter, mem_univ, true_and,
    Function.Embedding.coe_subtype, nonnb, if_pos hw]
  constructor
  · rintro ⟨y, ⟨hne, hadj⟩, rfl⟩
    exact ⟨mem_erase.mpr ⟨fun h => hne (Subtype.ext h), mem_coe.mp y.2⟩, hadj⟩
  · rintro ⟨hx1, hadj⟩
    obtain ⟨hne, hxY⟩ := mem_erase.mp hx1
    exact ⟨⟨x, mem_coe.mpr hxY⟩, ⟨fun h => hne (congrArg Subtype.val h), hadj⟩, rfl⟩

omit [Fintype W] in
private lemma prod_erase_congr {s : Finset W} {f : W → ℝ} {a b : W} (ha : a ∈ s) (hb : b ∈ s)
    (h : f a = f b) : ∏ x ∈ s.erase a, f x = ∏ x ∈ s.erase b, f x := by
  by_cases hab : a = b
  · rw [hab]
  · rw [← mul_prod_erase (s.erase a) f (mem_erase.mpr ⟨Ne.symm hab, hb⟩),
      ← mul_prod_erase (s.erase b) f (mem_erase.mpr ⟨hab, ha⟩), erase_right_comm, h]

omit [Fintype W] in
/-- The class factor does not depend on how ties of the minimum are broken. -/
private lemma classWeight_inside (q : ℕ) (C : ℝ) {Y A : Finset W} (hA : A ⊆ Y) :
    Endpoint.Support.classWeight (Endpoint.Order.inside G Y) q C
        (A.subtype (· ∈ (Y : Set W))) = classW G q C Y A := by
  unfold Endpoint.Support.classWeight
  by_cases hne : A.Nonempty
  · have hne' : (A.subtype (· ∈ (Y : Set W))).Nonempty := by
      obtain ⟨x, hx⟩ := hne
      exact ⟨⟨x, mem_coe.mpr (hA hx)⟩, mem_subtype.mpr hx⟩
    rw [dif_pos hne']
    obtain ⟨m, hm, hmin, hcw⟩ := classW_spec (G := G) (q := q) (C := C) (Y := Y) hne
    rw [hcw]
    obtain ⟨hm', hmin'⟩ := Endpoint.Support.anchor_spec (Endpoint.Order.inside G Y)
      (A.subtype (· ∈ (Y : Set W))) hne'
    have hprice : ∀ w : ↥(Y : Set W), Endpoint.Support.price (Endpoint.Order.inside G Y) C w =
        C / ((nonnb G Y w.1).card + 1) := by
      intro w
      unfold Endpoint.Support.price
      rw [card_nonneighbors_inside]
    simp_rw [hprice]
    congr 1
    have hmap := prod_map ((A.subtype (· ∈ (Y : Set W))).erase
        (Endpoint.Support.anchor (Endpoint.Order.inside G Y) (A.subtype (· ∈ (Y : Set W))) hne'))
      (Function.Embedding.subtype _) (fun x => C / ((nonnb G Y x).card + 1 : ℝ))
    simp only [Function.Embedding.coe_subtype] at hmap
    rw [← hmap, map_erase, subtype_map, filter_true_of_mem (fun x hx => mem_coe.mpr (hA hx))]
    simp only [Function.Embedding.coe_subtype]
    have hm'A := mem_subtype.mp hm'
    apply prod_erase_congr hm'A hm
    have h1 := hmin' ⟨m, mem_coe.mpr (hA hm)⟩ (mem_subtype.mpr hm)
    rw [card_nonneighbors_inside, card_nonneighbors_inside] at h1
    have h2 := hmin _ hm'A
    have he : (nonnb G Y (Endpoint.Support.anchor (Endpoint.Order.inside G Y)
        (A.subtype (· ∈ (Y : Set W))) hne').1).card = (nonnb G Y m).card := le_antisymm h1 h2
    rw [he]
  · have hne' : ¬ (A.subtype (· ∈ (Y : Set W))).Nonempty := by
      rintro ⟨x, hx⟩
      exact hne ⟨x.1, mem_subtype.mp hx⟩
    rw [dif_neg hne']
    unfold classW
    rw [dif_neg hne]

/-- The weight agrees with `Endpoint.Support.weight` on the induced graph of the island. -/
theorem islandWeight_eq (q : ℕ) (C : ℝ) (Y : Finset W) (z : Finset W × Finset W)
    (hz : z.1 ⊆ Y ∧ z.2 ⊆ Y) :
    islandWeight G q C Y z =
      Endpoint.Support.weight (Endpoint.Order.inside G Y) q C
        (z.1.subtype (· ∈ (Y : Set W))) (z.2.subtype (· ∈ (Y : Set W))) := by
  obtain ⟨h1, h2⟩ := hz
  have hcard : ∀ {A : Finset W}, A ⊆ Y → (A.subtype (· ∈ (Y : Set W))).card = A.card := by
    intro A hA
    rw [card_subtype, filter_true_of_mem (fun x hx => mem_coe.mpr (hA hx))]
  have hindep : ∀ {A : Finset W}, A ⊆ Y →
      (ColoringFiveQuarters.IsIndep (Endpoint.Order.inside G Y) (A.subtype (· ∈ (Y : Set W))) ↔
        ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) := by
    intro A hA
    constructor
    · intro h x hx y hy
      exact h ⟨x, mem_coe.mpr (hA hx)⟩ (mem_subtype.mpr hx) ⟨y, mem_coe.mpr (hA hy)⟩
        (mem_subtype.mpr hy)
    · intro h x hx y hy
      exact h x.1 (mem_subtype.mp hx) y.1 (mem_subtype.mp hy)
  have hdisj : Disjoint (z.1.subtype (· ∈ (Y : Set W))) (z.2.subtype (· ∈ (Y : Set W))) ↔
      Disjoint z.1 z.2 := by
    rw [disjoint_left, disjoint_left]
    constructor
    · intro h x hx1 hx2
      exact h (a := ⟨x, mem_coe.mpr (h1 hx1)⟩) (mem_subtype.mpr hx1) (mem_subtype.mpr hx2)
    · intro h x hx1 hx2
      exact h (mem_subtype.mp hx1) (mem_subtype.mp hx2)
  unfold islandWeight Endpoint.Support.weight
  by_cases hc : Disjoint z.1 z.2 ∧ (∀ x ∈ z.1, ∀ y ∈ z.1, ¬ G.Adj x y) ∧
      (∀ x ∈ z.2, ∀ y ∈ z.2, ¬ G.Adj x y)
  · rw [if_pos ⟨h1, h2, hc.1, hc.2.1, hc.2.2⟩,
      if_pos ⟨hdisj.mpr hc.1, (hindep h1).mpr hc.2.1, (hindep h2).mpr hc.2.2⟩,
      classWeight_inside q C h1, classWeight_inside q C h2, hcard h1, hcard h2]
  · rw [if_neg (fun h => hc ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩),
      if_neg (fun h => hc ⟨hdisj.mp h.1, (hindep h1).mp h.2.1, (hindep h2).mp h.2.2⟩)]

end Endpoint.External.Discovery
